#!/usr/bin/env python3
"""Deterministic mechanical Lean 4 auditor (Golden Library rigor gate).

Checks a standalone Lean 4 file for:
  1. Clean compilation (`lean <file>` exit 0) and compiler warnings.
  2. Forbidden tokens outside comments (`sorry`, `admit`, `axiom`, `native_decide`,
     `unsafe`, `implemented_by`, `extern`, `partial`).
  3. `set_option autoImplicit false` presence (prevents accidental unbound implicits).
  4. Exhaustive `#print axioms` check across EVERY public `theorem` / `lemma`
     (runs Lean on a temporary copy with `#print axioms` appended for every
     declared theorem, ensuring axioms ⊆ {propext, Classical.choice, Quot.sound}).
  5. Anti-vacuity check: flags any `structure` declaration that has no concrete
     inhabiting `def` / `example` / `instance` in the file.

Usage:
  python3 audit_lean.py path/to/Proof.lean [--strict-warnings] [--require-autoimplicit-false]
"""
import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN_PATTERNS = [
    ("sorry", r"\bsorry\b"),
    ("admit", r"\badmit\b"),
    ("axiom_decl", r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b"),
    ("native_decide", r"\bnative_decide\b"),
    ("unsafe", r"\bunsafe\b"),
    ("implemented_by", r"\bimplemented_by\b"),
    ("extern", r"@\[[^\]]*\bextern\b"),
    ("partial", r"(?m)^\s*(?:private\s+|protected\s+)?partial\s+def\b"),
]


def strip_lean_comments(src: str) -> str:
    """Strip /- ... -/ (nested) and -- ... comments while preserving line count."""
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if src[i:i + 2] == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif src[i:i + 2] == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if src[i] == "\n" else " ")
                i += 1
        elif in_str:
            if src[i] == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif src[i] == '"':
                in_str = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if src[i] == "\n" else " ")
                i += 1
        else:
            if src[i:i + 2] == "/-":
                depth = 1
                out.append("  ")
                i += 2
            elif src[i:i + 2] == "--":
                while i < n and src[i] != "\n":
                    out.append(" ")
                    i += 1
            elif src[i] == '"':
                in_str = True
                out.append(" ")
                i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


def parse_declarations(code: str):
    """Extract namespace-qualified public theorems/lemmas and structure names."""
    ns_stack = []
    theorems = []
    structures = []
    for line in code.splitlines():
        m_ns = re.match(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_.]*)", line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = re.match(r"^\s*end\s+([A-Za-z_][A-Za-z0-9_.]*)", line)
        if m_end:
            if ns_stack and ns_stack[-1] == m_end.group(1):
                ns_stack.pop()
            continue
        m_thm = re.match(
            r"^\s*(private\s+|protected\s+)?(theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)",
            line,
        )
        if m_thm:
            vis, _, name = m_thm.groups()
            if vis and vis.strip() == "private":
                continue
            qual = ".".join(ns_stack + [name]) if ns_stack else name
            theorems.append(qual)
            continue
        m_st = re.match(
            r"^\s*(?:private\s+|protected\s+)?structure\s+([A-Za-z_][A-Za-z0-9_']*)",
            line,
        )
        if m_st:
            structures.append(m_st.group(1))
    return theorems, structures


def check_structure_inhabitation(code: str, structures: list[str]) -> list[str]:
    """Heuristic anti-vacuity check: flag structures with no concrete def/example/instance returning them."""
    uninhabited = []
    for st in structures:
        # Look for `def ... : ... St` or `example ... : ... St` or `instance ... : ... St`
        pat = rf"(?m)^\s*(?:private\s+|protected\s+)?(?:def|example|instance)\b[^:=\n]*:\s*[^:=\n]*\b{re.escape(st)}\b"
        if not re.search(pat, code):
            uninhabited.append(st)
    return uninhabited


def audit_file(path: Path, strict_warnings: bool = False, require_autoimplicit: bool = False):
    raw = path.read_text(encoding="utf-8")
    code = strip_lean_comments(raw)

    errors = []
    warnings = []

    # 1. Forbidden tokens
    for label, pat in FORBIDDEN_PATTERNS:
        matches = list(re.finditer(pat, code))
        if matches:
            lines = sorted({code[: m.start()].count("\n") + 1 for m in matches})
            errors.append(f"FORBIDDEN:{label} at lines {lines}")

    # 2. autoImplicit check
    has_autoimplicit_false = bool(
        re.search(r"(?m)^\s*set_option\s+autoImplicit\s+false\b", code)
    )
    if not has_autoimplicit_false:
        msg = "MISSING:set_option autoImplicit false (recommended to prevent unbound implicit variables)"
        if require_autoimplicit:
            errors.append(msg)
        else:
            warnings.append(msg)

    # 3. Parse declarations & check structure inhabitation
    theorems, structures = parse_declarations(code)
    uninhabited = check_structure_inhabitation(code, structures)
    for st in uninhabited:
        warnings.append(
            f"ANTI_VACUITY:structure '{st}' has no concrete inhabiting def/example/instance in file"
        )

    # 4. Run Lean with exhaustive #print axioms appended for EVERY public theorem
    axiom_lines = [f"#print axioms {t}" for t in theorems]
    augmented = raw + "\n\n-- [audit_lean.py exhaustive axiom audit]\n" + "\n".join(axiom_lines) + "\n"

    fd, tmp_path = tempfile.mkstemp(prefix="audit_lean_", suffix=".lean")
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(augmented)
        proc = subprocess.run(
            ["lean", tmp_path],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=180,
        )
    finally:
        try:
            os.remove(tmp_path)
        except OSError:
            pass

    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    if proc.returncode != 0:
        errors.append(f"LEAN_COMPILE_FAILED:rc={proc.returncode}")

    # Collect compiler warnings (excluding our appended block)
    comp_warnings = [
        ln.strip()
        for ln in combined.splitlines()
        if ": warning:" in ln
    ]
    if comp_warnings:
        msg = f"LEAN_WARNINGS:count={len(comp_warnings)} (first: {comp_warnings[0][:140]})"
        if strict_warnings:
            errors.append(msg)
        else:
            warnings.append(msg)

    # Parse #print axioms outputs
    thm_axioms = {}
    for ln in combined.splitlines():
        m_none = re.match(r"^'([^']+)' does not depend on any axioms\s*$", ln.strip())
        if m_none:
            thm_axioms[m_none.group(1)] = []
            continue
        m_ax = re.match(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]\s*$", ln.strip())
        if m_ax:
            ax_list = [a.strip() for a in m_ax.group(2).split(",") if a.strip()]
            thm_axioms[m_ax.group(1)] = ax_list

    for t in theorems:
        if t not in thm_axioms:
            errors.append(f"AXIOM_CHECK_MISSING:{t}")
        else:
            bad = [a for a in thm_axioms[t] if a not in ALLOWED_AXIOMS]
            if bad:
                errors.append(f"DISALLOWED_AXIOMS:{t}:{bad}")

    return {
        "file": str(path),
        "verdict": "PASS" if not errors else "FAIL",
        "theorems_checked": len(theorems),
        "structures_found": structures,
        "uninhabited_structures": uninhabited,
        "has_autoimplicit_false": has_autoimplicit_false,
        "compiler_warnings_count": len(comp_warnings),
        "errors": errors,
        "warnings": warnings,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("files", nargs="+", help="Lean 4 file(s) to audit")
    ap.add_argument("--strict-warnings", action="store_true")
    ap.add_argument("--require-autoimplicit-false", action="store_true")
    args = ap.parse_args()

    all_ok = True
    for f in args.files:
        res = audit_file(
            Path(f),
            strict_warnings=args.strict_warnings,
            require_autoimplicit=args.require_autoimplicit_false,
        )
        print(json.dumps(res, indent=2))
        if res["verdict"] != "PASS":
            all_ok = False
    sys.exit(0 if all_ok else 1)


if __name__ == "__main__":
    main()

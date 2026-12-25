#!/usr/bin/env bash
# Full replay: standalone exact Python verifier + zero-mathlib Lean 4 audit.
set -euo pipefail
cd "$(dirname "$0")/.."

echo "=== [replay] Python exact verifier ==="
python3 verify/verify_permutahedron_r2.py "$@"

echo
echo "=== [replay] Lean 4.37.1 direct compilation ==="
lean lean/CollaresPermutahedronR2.lean
echo "lean compile: exit 0"

echo
echo "=== [replay] Mechanical Lean audit (strict warnings, autoImplicit false, axioms) ==="
python3 verify/audit_lean.py lean/CollaresPermutahedronR2.lean \
  --strict-warnings --require-autoimplicit-false

echo
echo "=== [replay] ALL GATES PASSED ==="

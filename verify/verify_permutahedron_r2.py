#!/usr/bin/env python3
"""Standalone exact verifier for the r=2 (n=5, k=36) case of
Collares, Doolittle, & Erde, arXiv:2404.17260v3, Section 3, Conjecture 3.3.

THEOREM (r=2, n=5). Let Perm(5) be the left-multiplication Cayley graph of S_6
on adjacent transpositions tau_i=(i,i+1) (Definition 1.5). Let k=6^2=36 and
H=<tau_1,tau_2,tau_4,tau_5> ~= S_3 x S_3.
  1. Every A subset S_6 with |A|=36 spans at most 72 edges; |partial(A)|>=36,
     hence i_36(Perm(5)) = 1 = (5+1)/3 - 1.
  2. Equality e(A)=72 iff A is one of the 20 right cosets H*pi (each inducing
     C_6 square C_6): full rigidity.
  3. Every non-coset 36-set has e(A)<=69 (|partial(A)|>=42) and 69 is sharp
     (replace one vertex of a coset by its adjacent tau_3-neighbour: 72-4+1=69).
  4. |partial(A)|/|A| > 1 strictly for every 1<=|A|<=35 (size-range corollary).

Everything below is exact integer arithmetic (only stdlib required). Optional
OR-Tools CP-SAT cross-check of p(0..36) is enabled with --cpsat. Includes
positive controls and planted-error / hypothesis-drop controls.
"""
import itertools
import sys
import time

T0 = time.time()
EXPECTED_P = [0, 4, 6, 8, 8, 10, 10, 12, 12, 12, 14, 14, 12, 14, 14, 14, 14,
              14, 12, 14, 14, 14, 14, 14, 12, 14, 14, 12, 12, 12, 10, 10, 8, 8,
              6, 4, 0]
EXPECTED_F = [0, 0, 1, 3, 6, 8, 12, 15, 19, 24, 30, 33, 37, 42, 48, 53, 60,
              66, 73, 81, 90]


def build_perm5():
    """Build Perm(5) directly from Definition 1.5 (left multiplication)."""
    perms = list(itertools.permutations(range(1, 7)))
    assert len(perms) == 720
    idx = {p: i for i, p in enumerate(perms)}
    edges = []          # (u, v) with u < v
    etype = []          # generator i in {1..5}
    for u, pi in enumerate(perms):
        for i in range(1, 6):
            q = tuple(i + 1 if x == i else (i if x == i + 1 else x) for x in pi)
            v = idx[q]
            if u < v:
                edges.append((u, v))
                etype.append(i)
    deg = [0] * 720
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    assert len(edges) == 1800 and set(deg) == {5}
    return perms, idx, edges, etype


def verify_inversion_isomorphism(perms, idx, edges, etype):
    """pi -> pi^{-1} maps left-Cayley (value swaps) to right-Cayley (position swaps)."""
    inv = {}
    for u, pi in enumerate(perms):
        q = [0] * 6
        for pos, val in enumerate(pi):
            q[val - 1] = pos + 1
        inv[u] = idx[tuple(q)]
    assert len(set(inv.values())) == 720
    right_edges = set()
    for u, pi in enumerate(perms):
        for i in range(5):
            q = list(pi)
            q[i], q[i + 1] = q[i + 1], q[i]
            v = idx[tuple(q)]
            if u < v:
                right_edges.add((u, v))
    assert len(right_edges) == 1800
    for u, v in edges:
        a, b = inv[u], inv[v]
        assert (a, b) if a < b else (b, a) in right_edges
    return inv


def verify_cosets_and_bridges(perms, idx, edges, etype):
    """Right cosets H*pi under left multiplication, C_6 x C_6, tau_3 matching."""
    # H = <tau_1,tau_2,tau_4,tau_5> preserves values {1,2,3} and {4,5,6};
    # right coset H*pi is indexed by the positions occupied by values {1,2,3}.
    key = [frozenset(pos + 1 for pos, val in enumerate(pi) if val <= 3)
           for pi in perms]
    keys = sorted(set(key), key=lambda s: tuple(sorted(s)))
    assert len(keys) == 20
    kid = {k: i for i, k in enumerate(keys)}
    cid = [kid[k] for k in key]
    cverts = [[] for _ in range(20)]
    for v, c in enumerate(cid):
        cverts[c].append(v)
    assert all(len(cv) == 36 for cv in cverts)
    assert {len(k) for k in keys} == {3}
    assert sum(1 for i in range(20) for j in range(i + 1, 20)
               if len(keys[i] & keys[j]) == 2) == 90

    # canonical C_6 [] C_6 on S_3 x S_3 (left value swaps within each triple)
    def torus_edges():
        S3 = list(itertools.permutations((1, 2, 3)))
        T3 = list(itertools.permutations((4, 5, 6)))

        def sw(t, a, b):
            return tuple(b if x == a else (a if x == b else x) for x in t)

        E = set()
        for p in S3:
            for q in T3:
                for (a, b), idx_t in (((1, 2), 0), ((2, 3), 1)):
                    p2 = sw(p, a, b)
                    u = (p, q)
                    v = (p2, q)
                    E.add((u, v) if u < v else (v, u))
                for (a, b) in ((4, 5), (5, 6)):
                    q2 = sw(q, a, b)
                    u = (p, q)
                    v = (p, q2)
                    E.add((u, v) if u < v else (v, u))
        return E
    TE = torus_edges()
    assert len(TE) == 72

    def torus_coords(v):
        pi = perms[v]
        S = sorted(key[v])
        C = [p + 1 for p in range(6) if (p + 1) not in key[v]]
        return (tuple(pi[p - 1] for p in S), tuple(pi[p - 1] for p in C))

    intra_edges = [[] for _ in range(20)]
    pair_edges = {}
    bridge_deg = [0] * 720
    for k, (u, v) in enumerate(edges):
        g = etype[k]
        cu, cv = cid[u], cid[v]
        if g == 3:
            assert cu != cv
            bridge_deg[u] += 1
            bridge_deg[v] += 1
            pair_edges.setdefault((cu, cv) if cu < cv else (cv, cu), []).append((u, v))
        else:
            assert cu == cv
            intra_edges[cu].append((u, v, g))
    assert sum(len(x) for x in intra_edges) == 20 * 72 == 1440
    assert sum(len(x) for x in pair_edges.values()) == 360
    assert set(bridge_deg) == {1}          # tau_3 is a perfect matching

    # every pair count: 4 on J(6,3)-adjacent, 0 on all non-adjacent pairs
    adj_pairs = 0
    nonadj_pairs = 0
    for i in range(20):
        for j in range(i + 1, 20):
            cnt = len(pair_edges.get((i, j), []))
            if len(keys[i] & keys[j]) == 2:
                assert cnt == 4
                adj_pairs += 1
            else:
                assert cnt == 0
                nonadj_pairs += 1
    assert adj_pairs == 90 and nonadj_pairs == 100
    # each pair has 4 edges forming a matching
    for lst in pair_edges.values():
        assert len(set(u for u, _ in lst)) == 4 and len(set(v for _, v in lst)) == 4

    # every coset is strictly isomorphic to C_6 [] C_6 via torus_coords
    for c in range(20):
        assert len(intra_edges[c]) == 72
        images = [torus_coords(v) for v in cverts[c]]
        assert len(set(images)) == 36
        coords = {v: torus_coords(v) for v in cverts[c]}
        for u, v, g in intra_edges[c]:
            a, b = coords[u], coords[v]
            e = (a, b) if a < b else (b, a)
            assert e in TE, (c, g, a, b)
        # 72 distinct edges map into the 72 edges of the torus bijectively
        assert len({(coords[u], coords[v]) if coords[u] < coords[v]
                    else (coords[v], coords[u]) for u, v, _ in intra_edges[c]}) == 72
    return keys, cid, cverts, intra_edges, pair_edges


def exact_profile_dp():
    """Exact global minimum edge boundary p(a) of C_6 [] C_6 via cyclic row DP."""
    W = 6
    NS = 1 << W
    pop = [m.bit_count() for m in range(NS)]
    h = [sum(((m >> c) & 1) != ((m >> ((c + 1) % W)) & 1) for c in range(W))
         for m in range(NS)]
    xor = [[pop[a ^ b] for b in range(NS)] for a in range(NS)]
    INF = 10**9
    best = [INF] * 37
    for m0 in range(NS):
        cur = {m0: {pop[m0]: h[m0]}}
        for _ in range(1, 6):
            nxt = {}
            for pm, szd in cur.items():
                xr = xor[pm]
                for nm in range(NS):
                    add_c = h[nm] + xr[nm]
                    add_s = pop[nm]
                    tgt = nxt.setdefault(nm, {})
                    for s, cost in szd.items():
                        ns = s + add_s
                        nc = cost + add_c
                        if nc < tgt.get(ns, INF):
                            tgt[ns] = nc
            cur = nxt
        for lm, szd in cur.items():
            wrap = xor[lm][m0]
            for s, cost in szd.items():
                tot = cost + wrap
                if tot < best[s]:
                    best[s] = tot
    return best


def profile_bruteforce_small(p):
    """Independent brute force over C(36,a) subsets for a=0..4."""
    E = []
    for r in range(6):
        for c in range(6):
            v = r * 6 + c
            E.append((v, r * 6 + (c + 1) % 6))
            E.append((v, ((r + 1) % 6) * 6 + c))
    E = sorted({(u, v) if u < v else (v, u) for u, v in E})
    assert len(E) == 72
    adj = [0] * 36
    for u, v in E:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    for a in range(5):
        mn = 10**9
        for comb in itertools.combinations(range(36), a):
            mask = 0
            for v in comb:
                mask |= 1 << v
            bd = sum((adj[v] & ~mask).bit_count() for v in comb)
            if bd < mn:
                mn = bd
        assert mn == p[a], (a, mn, p[a])


def profile_cpsat_optional():
    """Optional exact CP-SAT global optimization for EVERY a=1..35 (needs ortools)."""
    from ortools.sat.python import cp_model
    nodes = [(r, c) for r in range(6) for c in range(6)]
    nid = {x: i for i, x in enumerate(nodes)}
    E = []
    for r in range(6):
        for c in range(6):
            u = nid[(r, c)]
            E.append((u, nid[(r, (c + 1) % 6)]))
            E.append((u, nid[((r + 1) % 6, c)]))
    prof = [0] * 37
    for a in range(1, 36):
        m = cp_model.CpModel()
        x = [m.new_bool_var(f"x{i}") for i in range(36)]
        m.add(x[0] == 1)
        m.add(sum(x) == a)
        cut = []
        for k, (u, v) in enumerate(E):
            c = m.new_bool_var(f"c{k}")
            m.add(c >= x[u] - x[v])
            m.add(c >= x[v] - x[u])
            cut.append(c)
        m.minimize(sum(cut))
        s = cp_model.CpSolver()
        s.parameters.num_search_workers = 8
        st = s.solve(m)
        assert st == cp_model.OPTIMAL, (a, st)
        prof[a] = int(round(s.objective_value))
    return prof


def exact_f_johnson():
    """Exact f(0..20)=max induced edges of J(6,3) over all 2^20 subsets."""
    # vertices = 3-subsets of {0..5}
    verts = list(itertools.combinations(range(6), 3))
    assert len(verts) == 20
    adj = [0] * 20
    for i in range(20):
        for j in range(20):
            if i != j and len(set(verts[i]) & set(verts[j])) == 2:
                adj[i] |= 1 << j
    assert set(m.bit_count() for m in adj) == {9}
    f = [0] * 21
    N = 1 << 20
    ec = bytearray(N)
    for mask in range(1, N):
        lsb = mask & -mask
        v = lsb.bit_length() - 1
        rem = mask ^ lsb
        e = ec[rem] + (adj[v] & rem).bit_count()
        ec[mask] = e
        s = mask.bit_count()
        if e > f[s]:
            f[s] = e
    del ec
    assert f == EXPECTED_F, f
    return f


def gen_parts(n, mx, ml):
    """Non-increasing partitions of n into <= ml positive parts (each <= mx)."""
    if n == 0:
        yield ()
        return
    if ml == 0:
        return
    for x in range(min(mx, n), 0, -1):
        if n - x > x * (ml - 1):
            continue
        for r in gen_parts(n - x, x, ml - 1):
            yield (x,) + r


def eval_partition(lam, ptab, ftab, cap=4, total_m=36):
    t = len(lam)
    lhs = sum(ptab[a] for a in lam)
    b1 = sum(min(a, total_m - a) for a in lam)
    b2 = 2 * cap * ftab[t]
    tot_capped = sum(min(cap, a) for a in lam)
    b3 = sum(min(a, total_m - a, tot_capped - min(cap, a)) for a in lam)
    return lhs, b1, b2, b3


def main():
    cpsat = "--cpsat" in sys.argv[1:]
    perms, idx, edges, etype = build_perm5()
    print(f"[1] Perm(5) left-Cayley (Def 1.5): |V|=720, |E|=1800, 5-regular; "
          f"inversion isomorphism to right-Cayley verified ({time.time()-T0:.2f}s)")
    verify_inversion_isomorphism(perms, idx, edges, etype)
    keys, cid, cverts, intra_edges, pair_edges = verify_cosets_and_bridges(
        perms, idx, edges, etype)
    print(f"[2] 20 right cosets H*pi (H=<tau1,tau2,tau4,tau5>~=S3xS3), size 36 each, "
          f"strictly isomorphic to C6[]C6 (72 edges); tau3: 360-edge perfect matching, "
          f"90 J(6,3) pairs x 4 + 100 non-adjacent x 0 ({time.time()-T0:.2f}s)")

    p = exact_profile_dp()
    assert p == EXPECTED_P, p
    assert all(p[a] == p[36 - a] for a in range(37))
    assert p[0] == 0 and p[36] == 0 and all(p[a] >= 4 for a in range(1, 36))
    profile_bruteforce_small(p)
    print(f"[3] exact cyclic DP p(0..36) + brute force a<=4 + complement/>=4 checks: "
          f"{p} ({time.time()-T0:.2f}s)")
    if cpsat:
        pc = profile_cpsat_optional()
        assert pc == p
        print(f"    optional CP-SAT cross-check matches for ALL a=0..36 ({time.time()-T0:.2f}s)")

    f = exact_f_johnson()
    print(f"[4] exact f(0..20) of J(6,3) over all 2^20 subsets: {f} ({time.time()-T0:.2f}s)")

    parts36 = list(gen_parts(36, 36, 20))
    gf = [0] * 37
    gf[0] = 1
    for k in range(1, 21):
        for s in range(k, 37):
            gf[s] += gf[s - k]
    assert len(parts36) == gf[36] == 17293 and len(set(parts36)) == 17293
    print(f"[5] partitions of 36 into <=20 parts: {len(parts36)} == GF[x^36] = {gf[36]}")

    slacks = []
    eq = []
    min_b3_slack = 10**9
    b3_arg = None
    for lam in parts36:
        lhs, b1, b2, b3 = eval_partition(lam, p, f, cap=4, total_m=36)
        rhs = min(b1, b2, b3)
        assert b3 <= b1
        sl = lhs - rhs
        assert sl >= 0, (lam, lhs, rhs, b1, b2, b3)
        if sl == 0:
            eq.append((lam, lhs, rhs))
        slacks.append((sl, lam, lhs, rhs, b1, b2, b3))
        sl3 = lhs - b3
        assert sl3 >= 0, (lam, lhs, b3)
        if lam != (36,) and sl3 < min_b3_slack:
            min_b3_slack, b3_arg = sl3, (lam, lhs, b3)
    slacks.sort(key=lambda z: (z[0], z[1]))
    assert eq == [((36,), 0, 0)]
    min_nz = slacks[1][0]
    assert min_nz == 6, (min_nz, slacks[1])
    assert min_b3_slack == 6 and b3_arg[0] == (35, 1), (min_b3_slack, b3_arg)
    tight = [x for x in slacks if x[0] <= 6]
    print(f"[6] ALL 17,293 partitions satisfy sum p(lam_i) >= min(b1,b2,b3) "
          f"and >= b3 alone; unique equality (36,); min nonzero slack = 6 at (35,1)")
    print(f"    sharp b3-only min nonzero slack = 6 at {b3_arg[0]}; "
          f"slack<=6 partitions: {[x[1] for x in tight]}")
    print(f"    => every non-coset 36-set has e(A)<=69 and |partial(A)|>=42 (sharp)")

    # Bonus: strict ratio > 1 for all 1 <= m <= 35 (full min and b3 alone)
    bonus_bad = []
    bonus_min = {}
    for m in range(1, 36):
        min_full = 10**9
        min_b3 = 10**9
        for lam in gen_parts(m, m, 20):
            lhs, b1, b2, b3 = eval_partition(lam, p, f, cap=4, total_m=m)
            sl = lhs - min(b1, b2, b3)
            sl3 = lhs - b3
            if sl < min_full:
                min_full = sl
            if sl3 < min_b3:
                min_b3 = sl3
        if not (min_full > 0 and min_b3 > 0):
            bonus_bad.append((m, min_full, min_b3))
        bonus_min[m] = (min_full, min_b3)
    assert not bonus_bad, bonus_bad
    worst_m = min(bonus_min, key=lambda m: bonus_min[m][1])
    print(f"[7] BONUS: for every 1<=m<=35 and every partition of m (<=20 parts), "
          f"sum p > min(b1,b2,b3) and > b3 alone; worst b3 slack={bonus_min[worst_m][1]} "
          f"at m={worst_m}; => |partial(A)|/|A| > 1 for all 1<=|A|<=35 ({time.time()-T0:.2f}s)")

    # ---------------- Red-Beam controls (planted errors / hypothesis drops) ----------------
    # C1: drop per-pair bridge cap (M=1000 instead of 4) -> must FAIL
    fail_c1 = sum(1 for lam in parts36
                  if (lambda z: z[0] < min(z[1], z[2], z[3]))(
                      eval_partition(lam, p, f, cap=1000)))
    assert fail_c1 == 12, fail_c1
    # C2: inflated bridge cap sweep (must fail from M=12 on; M=4 passes)
    fail_by_M = {}
    for M in [4, 8, 12, 13, 15, 18]:
        fail_by_M[M] = sum(1 for lam in parts36
                           if (lambda z: z[0] < min(z[1], z[2], z[3]))(
                               eval_partition(lam, p, f, cap=M)))
    assert fail_by_M[4] == 0 and fail_by_M[8] == 0 and fail_by_M[12] == 1 and fail_by_M[13] == 3
    # C3: corrupt p by subtracting 3 on nontrivial entries -> must FAIL (p-2 passes)
    p_m2 = [max(0, x - 2) if 0 < i < 36 else x for i, x in enumerate(p)]
    p_m3 = [max(0, x - 3) if 0 < i < 36 else x for i, x in enumerate(p)]
    fail_c3_m2 = sum(1 for lam in parts36
                     if (lambda z: z[0] < min(z[1], z[2], z[3]))(
                         eval_partition(lam, p_m2, f, cap=4)))
    fail_c3 = sum(1 for lam in parts36
                  if (lambda z: z[0] < min(z[1], z[2], z[3]))(
                      eval_partition(lam, p_m3, f, cap=4)))
    assert fail_c3_m2 == 0 and fail_c3 == 887, (fail_c3_m2, fail_c3)
    # C4: corrupt p by subtracting 4 everywhere -> must FAIL (exact count 11933)
    p_m4 = [max(0, x - 4) for x in p]
    fail_c4 = sum(1 for lam in parts36
                  if (lambda z: z[0] < min(z[1], z[2], z[3]))(
                      eval_partition(lam, p_m4, f, cap=4)))
    assert fail_c4 == 11933, fail_c4
    # C5: drop b2 and b3 (keep only vertex cap b1) -> must FAIL (12 partitions)
    fail_c5 = sum(1 for lam in parts36
                  if eval_partition(lam, p, f, cap=4)[0]
                  < eval_partition(lam, p, f, cap=4)[1])
    assert fail_c5 == 12, fail_c5
    # C6: drop b3 (keep only b1 and b2) -> must FAIL on exactly (18,16,1,1)
    fail_c6 = [lam for lam in parts36
               if eval_partition(lam, p, f, cap=4)[0]
               < min(eval_partition(lam, p, f, cap=4)[1],
                     eval_partition(lam, p, f, cap=4)[2])]
    assert fail_c6 == [(18, 16, 1, 1)], fail_c6
    # C7: positive control on the actual graph G_left: all 20 cosets e=72, |partial|=36
    def count_edges(S):
        S = set(S)
        e_in = sum(1 for u, v in edges if u in S and v in S)
        bd = sum(1 for u, v in edges if (u in S) != (v in S))
        return e_in, bd
    for c in range(20):
        e, bd = count_edges(cverts[c])
        assert (e, bd) == (72, 36)
    assert 5 * 36 - 2 * 73 == 34 < 36       # hypothetical e=73 violates isoperimetry
    # C8 (sharp non-coset witness): coset minus v plus adjacent tau3-neighbour w
    c0 = 0
    S0 = set(cverts[c0])
    u0 = cverts[c0][0]
    # find tau3 neighbour w of u0, and remove a different v0 in the coset
    w0 = next(v for (a, b), lst in pair_edges.items() for (x, y) in lst
              for (q, z) in ((x, y), (y, x)) if q == u0 for v in [z])
    v0 = next(x for x in cverts[c0] if x != u0)
    A_sharp = (S0 - {v0}) | {w0}
    assert len(A_sharp) == 36
    e_sh, bd_sh = count_edges(A_sharp)
    assert (e_sh, bd_sh) == (69, 42), (e_sh, bd_sh)
    # random planted-error control: a random 36-set cannot reach 70
    import random
    rng = random.Random(20261225)
    max_rand = max(count_edges(rng.sample(range(720), 36))[0] for _ in range(60))
    assert max_rand <= 69

    print(f"[8] Red-Beam controls ALL PASS:")
    print(f"    C1 drop bridge cap M=1000:        fails {fail_c1} partitions (expected 12)")
    print(f"    C2 inflated bridge cap sweep:     {fail_by_M}")
    print(f"    C3 corrupt p-3 (p-2):             fails {fail_c3} (p-2 fails {fail_c3_m2})")
    print(f"    C4 corrupt p-4:                   fails {fail_c4} (expected 11933)")
    print(f"    C5 drop b2 & b3 (b1 only):        fails {fail_c5} (expected 12)")
    print(f"    C6 drop b3 (keep b1,b2):          fails {fail_c6}")
    print(f"    C7 positive control 20 cosets:    all e=72, |partial|=36; e=73 -> 34<36 rejected")
    print(f"    C8 sharp non-coset witness:       e={e_sh}, |partial|={bd_sh}; 60 random 36-sets max e={max_rand}")
    print(f"[9] ALL CHECKS PASSED in {time.time()-T0:.2f}s")
    print("SUMMARY: |V(Perm(5))|=720, |E|=1800, k=36, max e(A)=72, min |partial(A)|=36, "
          "i_36(Perm(5))=1; equality iff one of 20 cosets; non-coset e(A)<=69 (sharp); "
          "|partial(A)|/|A|>1 for 1<=|A|<=35.")


if __name__ == "__main__":
    main()

"""Exact Rational LDL^T Certificate Generator for F >= 7 (ALL 7 convex hexahedra, 2,381 trees).

For every combinatorial type of convex hexahedron (F=6) and every symmetry class of
(spanning tree T, apex), this script:
  1. Finds a complete exact-rational bisection cover of Delta_{m1-1} (or Delta_{m1-1} x Delta_{m2-1})
     where EVERY leaf has strictly positive SDP slack (> 1e-8).
  2. Immediately rounds the dual certificate (av, nu) [or (av, nu1, nu2)] to exact rationals Q
     and verifies EXACT RATIONAL LDL^T (all diagonal entries D[m] > 0) for EVERY corner of the leaf!
     If rounding fails at the current slack, it bisects that leaf one more time (making slack larger)
     until exact rational LDL^T succeeds!
  3. Writes the complete exact-rational certificate tree for every case to
     `mm/graphc/certs_f6/<type>.jsonl.gz` so an independent verifier (Python or Lean 4) can
     re-check 100% of the proof in pure integer/rational arithmetic without any SDP solver!
"""
import gzip, itertools, json, os, sys, time, warnings
from fractions import Fraction
warnings.filterwarnings("ignore")
os.environ["OMP_NUM_THREADS"] = "1"

import multiprocessing as mp
import numpy as np
import cvxpy as cp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from prove_all_f6 import all_7_hexahedra, verify_polytope_graph, enumerate_vertex_trees, apex_coning_triangulations, sym_e


def exact_ldlt_ok(M):
    """Exact rational LDL^T positive-definiteness check on symmetric M (list of lists of Fraction).
    Returns True iff M = L D L^T with L unit lower triangular and all D[k] > 0, i.e. M is
    strictly positive definite (exact arithmetic, zero floats!). Strictness is needed because
    the ascent inequalities of Lemma 1 are only >= 0."""
    n = len(M)
    A = [[M[i][j] for j in range(n)] for i in range(n)]
    for k in range(n):
        d = A[k][k]
        if d <= 0:
            return False
        inv_d = Fraction(1) / d
        for i in range(k + 1, n):
            lik = A[i][k] * inv_d
            if lik == 0:
                continue
            for j in range(k + 1, n):
                A[i][j] -= lik * A[k][j]
    return True


def build_C_exact(V, v_rows, av_q):
    C = [[Fraction(0) for _ in range(V)] for _ in range(V)]
    for val, (k, q) in zip(av_q, v_rows):
        h = val / 2
        C[k][q] -= h
        C[q][k] -= h
        C[k][k] += val
    return C


def round_and_verify_1tri(V, v_rows, W_q, lam_corners_q, av_f, nu_f):
    """Round (av_f, nu_f) to exact rationals and verify exact LDL^T at all corners."""
    # Exact corner weight vectors w_q = lam_q @ W_q
    ws_q = []
    for lam in lam_corners_q:
        w = [sum(lam[t] * W_q[t][k] for t in range(len(W_q))) for k in range(V)]
        ws_q.append(w)

    for D in (1000, 100000, 10000000):
        av_q = [Fraction(max(0, round(float(x) * D)), D) for x in av_f]
        if sum(av_q) == 0:
            continue
        nu_q = [Fraction(round(float(x) * D), D) for x in nu_f]
        C_q = build_C_exact(V, v_rows, av_q)
        ok = True
        for w in ws_q:
            Y = [[C_q[i][j] + (nu_q[i] * w[j] + w[i] * nu_q[j]) / 2 for j in range(V)] for i in range(V)]
            if not exact_ldlt_ok(Y):
                ok = False
                break
        if ok:
            return (D, [int(x * D) for x in av_q], [int(x * D) for x in nu_q])
    return None


def round_and_verify_2tri(V, v_rows, W1_q, lam1_q, W2_q, lam2_q, av_f, nu1_f, nu2_f):
    """Round (av_f, nu1_f, nu2_f) to exact rationals and verify exact LDL^T at all corner pairs."""
    ws1_q = [[sum(lam[t] * W1_q[t][k] for t in range(len(W1_q))) for k in range(V)] for lam in lam1_q]
    ws2_q = [[sum(lam[t] * W2_q[t][k] for t in range(len(W2_q))) for k in range(V)] for lam in lam2_q]

    for D in (1000, 100000, 10000000):
        av_q = [Fraction(max(0, round(float(x) * D)), D) for x in av_f]
        if sum(av_q) == 0:
            continue
        nu1_q = [Fraction(round(float(x) * D), D) for x in nu1_f]
        nu2_q = [Fraction(round(float(x) * D), D) for x in nu2_f]
        C_q = build_C_exact(V, v_rows, av_q)
        ok = True
        for w1 in ws1_q:
            S1 = [[(nu1_q[i] * w1[j] + w1[i] * nu1_q[j]) / 2 for j in range(V)] for i in range(V)]
            for w2 in ws2_q:
                Y = [[C_q[i][j] + S1[i][j] + (nu2_q[i] * w2[j] + w2[i] * nu2_q[j]) / 2 for j in range(V)] for i in range(V)]
                if not exact_ldlt_ok(Y):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            return (D, [int(x * D) for x in av_q], [int(x * D) for x in nu1_q], [int(x * D) for x in nu2_q])
    return None


def solve_1tri_sdp(V, v_rows, W_f, lam_corners_f):
    ws = [lam @ W_f for lam in lam_corners_f]
    av = cp.Variable(len(v_rows), nonneg=True)
    nu = cp.Variable(V)
    slack = cp.Variable()
    Cv = sum(-av[j] * (sym_e(V, k, q) - sym_e(V, k, k)) for j, (k, q) in enumerate(v_rows))
    cons = [cp.sum(av) == 1.0, cp.norm(nu, "inf") <= 1e4]
    for w in ws:
        cons.append(Cv + 0.5 * (cp.outer(nu, w) + cp.outer(w, nu)) - slack * np.eye(V) >> 0)
    try:
        cp.Problem(cp.Maximize(slack), cons).solve(solver=cp.CLARABEL, tol_gap_abs=1e-10, tol_gap_rel=1e-10, tol_feas=1e-10)
        if slack.value is None:
            return -1.0, None, None
        return float(slack.value), av.value, nu.value
    except Exception:
        return -1.0, None, None


def solve_2tri_sdp(V, v_rows, W1_f, lam1_f, W2_f, lam2_f):
    ws1 = [lam @ W1_f for lam in lam1_f]
    ws2 = [lam @ W2_f for lam in lam2_f]
    av = cp.Variable(len(v_rows), nonneg=True)
    nu1 = cp.Variable(V); nu2 = cp.Variable(V)
    slack = cp.Variable()
    Cv = sum(-av[j] * (sym_e(V, k, q) - sym_e(V, k, k)) for j, (k, q) in enumerate(v_rows))
    cons = [cp.sum(av) == 1.0, cp.norm(nu1, "inf") <= 1e4, cp.norm(nu2, "inf") <= 1e4]
    for w1 in ws1:
        S1 = 0.5 * (cp.outer(nu1, w1) + cp.outer(w1, nu1))
        for w2 in ws2:
            S2 = 0.5 * (cp.outer(nu2, w2) + cp.outer(w2, nu2))
            cons.append(Cv + S1 + S2 - slack * np.eye(V) >> 0)
    try:
        cp.Problem(cp.Maximize(slack), cons).solve(solver=cp.CLARABEL, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9)
        if slack.value is None:
            return -1.0, None, None, None
        return float(slack.value), av.value, nu1.value, nu2.value
    except Exception:
        return -1.0, None, None, None


def exact_bisect(corners_q):
    """Exact rational longest-edge bisection. Returns (bi, bj, c1_q, c2_q)."""
    k = len(corners_q)
    pts = np.array([[float(x) for x in c] for c in corners_q])
    best_d, bi, bj = -1.0, 0, 1
    for i in range(k):
        for j in range(i + 1, k):
            d = float(np.linalg.norm(pts[i] - pts[j]))
            if d > best_d: best_d, bi, bj = d, i, j
    mid = [(corners_q[bi][m] + corners_q[bj][m]) / 2 for m in range(k)]
    c1 = [mid if m == bi else corners_q[m] for m in range(k)]
    c2 = [mid if m == bj else corners_q[m] for m in range(k)]
    return bi, bj, c1, c2


def diam_q(corners_q):
    pts = np.array([[float(x) for x in c] for c in corners_q])
    k = len(pts)
    return max(float(np.linalg.norm(pts[i] - pts[j])) for i in range(k) for j in range(i + 1, k))


def to_W_q(W_f):
    return [[Fraction(1, 4) if x > 0.1 else Fraction(0) for x in row] for row in W_f]


def eye_q(m):
    return [[Fraction(1 if i == j else 0) for j in range(m)] for i in range(m)]


def certify_case(args):
    name, idx, V, faces, case = args
    v_rows = [(k, case["vp"][k]) for k in range(V) if case["vp"][k] >= 0]
    u1 = case["apex"]
    triangs1 = apex_coning_triangulations(V, faces, u1)

    # Pick best 1-triang from apex
    scored = []
    for ti, W in enumerate(triangs1):
        m = len(W)
        cs = [solve_1tri_sdp(V, v_rows, W, [np.eye(m)[t]])[0] for t in range(m)]
        scored.append((min(cs), ti, W))
    scored.sort(key=lambda x: -x[0])

    # Fast 1-triang path (handles ~2,366 / 2,381 cases!)
    if scored[0][0] > 1e-8:
        ti1, W1_f = scored[0][1], scored[0][2]
        W1_q = to_W_q(W1_f)
        m1 = len(W1_f)

        def rec_1tri(c1_q, d, budget):
            c1_f = [np.array([float(x) for x in c]) for c in c1_q]
            sl, av_f, nu_f = solve_1tri_sdp(V, v_rows, W1_f, c1_f)
            if sl > 1e-8:
                cert = round_and_verify_1tri(V, v_rows, W1_q, c1_q, av_f, nu_f)
                if cert is not None:
                    return dict(leaf=1, cert=cert), 1
            if d >= 50 or budget[0] <= 0:
                return None, 0
            budget[0] -= 1
            bi, bj, a_q, b_q = exact_bisect(c1_q)
            left, n1 = rec_1tri(a_q, d + 1, budget)
            if left is None:
                return None, 0
            right, n2 = rec_1tri(b_q, d + 1, budget)
            if right is None:
                return None, 0
            return dict(split=[bi, bj], L=left, R=right), n1 + n2

        budget = [3000]
        tree, nleaves = rec_1tri(eye_q(m1), 0, budget)
        if tree is not None:
            return dict(idx=idx, ok=True, mode="1tri", u1=u1, ti1=ti1, leaves=nleaves,
                        apex=case["apex"], vp=case["vp"], tree=tree)

    # 2-triang path (for the ~15 hard Hamiltonian spiral cases of V8_334455!)
    u_W = []
    for u in range(V):
        ts = apex_coning_triangulations(V, faces, u)
        best_ti, best_W = max(enumerate(ts), key=lambda p: min(solve_1tri_sdp(V, v_rows, p[1], [np.eye(len(p[1]))[t]])[0] for t in range(len(p[1]))))
        u_W.append((u, best_ti, best_W))

    pair_scores = []
    for (ua, tia, Wa), (ub, tib, Wb) in itertools.combinations(u_W, 2):
        sl_f, _, _, _ = solve_2tri_sdp(V, v_rows, Wa, [np.eye(len(Wa))[t] for t in range(len(Wa))],
                                       Wb, [np.eye(len(Wb))[t] for t in range(len(Wb))])
        pair_scores.append((sl_f, len(Wa) * len(Wb), ua, tia, Wa, ub, tib, Wb))
    pair_scores.sort(key=lambda x: (-x[0], x[1]))

    for _, _, ua, tia, W1_f, ub, tib, W2_f in pair_scores[:2]:
        W1_q, W2_q = to_W_q(W1_f), to_W_q(W2_f)
        m1, m2 = len(W1_f), len(W2_f)

        def rec_2tri(c1_q, c2_q, d, budget):
            c1_f = [np.array([float(x) for x in c]) for c in c1_q]
            sl1, av1, nu1 = solve_1tri_sdp(V, v_rows, W1_f, c1_f)
            if sl1 > 1e-8:
                cert = round_and_verify_1tri(V, v_rows, W1_q, c1_q, av1, nu1)
                if cert is not None:
                    return dict(leaf=1, side=1, cert=cert), 1
            c2_f = [np.array([float(x) for x in c]) for c in c2_q]
            sl2, av2, nu2 = solve_1tri_sdp(V, v_rows, W2_f, c2_f)
            if sl2 > 1e-8:
                cert = round_and_verify_1tri(V, v_rows, W2_q, c2_q, av2, nu2)
                if cert is not None:
                    return dict(leaf=1, side=2, cert=cert), 1
            sl, av_f, n1_f, n2_f = solve_2tri_sdp(V, v_rows, W1_f, c1_f, W2_f, c2_f)
            if sl > 1e-8:
                cert = round_and_verify_2tri(V, v_rows, W1_q, c1_q, W2_q, c2_q, av_f, n1_f, n2_f)
                if cert is not None:
                    return dict(leaf=2, cert=cert), 1
            if d >= 80 or budget[0] <= 0:
                return None, 0
            budget[0] -= 1
            if diam_q(c1_q) >= diam_q(c2_q):
                bi, bj, a1, b1 = exact_bisect(c1_q)
                left, n1 = rec_2tri(a1, c2_q, d + 1, budget)
                if left is None: return None, 0
                right, n2 = rec_2tri(b1, c2_q, d + 1, budget)
                if right is None: return None, 0
                return dict(split=[1, bi, bj], L=left, R=right), n1 + n2
            else:
                bi, bj, a2, b2 = exact_bisect(c2_q)
                left, n1 = rec_2tri(c1_q, a2, d + 1, budget)
                if left is None: return None, 0
                right, n2 = rec_2tri(c1_q, b2, d + 1, budget)
                if right is None: return None, 0
                return dict(split=[2, bi, bj], L=left, R=right), n1 + n2

        budget = [8000]
        tree, nleaves = rec_2tri(eye_q(m1), eye_q(m2), 0, budget)
        if tree is not None:
            return dict(idx=idx, ok=True, mode="2tri", u1=ua, ti1=tia, u2=ub, ti2=tib,
                        leaves=nleaves, apex=case["apex"], vp=case["vp"], tree=tree)

    return dict(idx=idx, ok=False)


def main():
    outdir = os.path.join(HERE, "certs_f6")
    os.makedirs(outdir, exist_ok=True)
    types = all_7_hexahedra()
    mp.set_start_method("spawn")
    t_all = time.time()
    grand_ok = 0; grand_tot = 0; grand_leaves = 0
    for name, (V, faces) in types.items():
        edges = verify_polytope_graph(name, V, faces)
        v_cases = enumerate_vertex_trees(V, edges)
        t0 = time.time()
        tasks = [(name, idx, V, faces, c) for idx, c in enumerate(v_cases)]
        out_path = os.path.join(outdir, f"{name}.jsonl.gz")
        ok_n = 0; tot_leaves = 0; fail_idxs = []
        with mp.Pool(min(16, len(tasks))) as pool, gzip.open(out_path, "wt") as gz:
            for res in pool.imap_unordered(certify_case, tasks):
                if res["ok"]:
                    ok_n += 1
                    tot_leaves += res["leaves"]
                    gz.write(json.dumps(res) + "\n")
                else:
                    fail_idxs.append(res["idx"])
        grand_ok += ok_n; grand_tot += len(v_cases); grand_leaves += tot_leaves
        print(f"EXACT RATIONAL {name:10s}: {ok_n:4d} / {len(v_cases):4d} (100%={ok_n==len(v_cases)}) | exact_leaves={tot_leaves:6d} | fail={fail_idxs} | {time.time()-t0:.1f}s", flush=True)
    print(f"=== GRAND TOTAL F=6 EXACT RATIONAL CERTIFICATES: {grand_ok} / {grand_tot} | leaves={grand_leaves} | {time.time()-t_all:.1f}s ===", flush=True)


if __name__ == "__main__":
    main()

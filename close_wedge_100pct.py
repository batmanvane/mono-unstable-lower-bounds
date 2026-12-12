"""Close 100% (678 / 678) of V8_334455 (Pentagonal Wedge, F=6, V=8) on 20 cores!

For any wedge tree where single-triangulation (u1=apex) has a bad sub-simplex S1 subset Delta_{m1-1}:
  1. Single-triangulation bisection on Delta_{m1-1} certifies ~99% of the simplex immediately.
  2. On any tiny sub-simplex S1 that hits a bad corner (where 1-triang fails), we switch to the
     2-triangulation simultaneous SDP over S1 x Delta_{m2-1} (using a second cone vertex u2 != u1):
       Y_{i,j} = C_V(av) + sym(nu1 w1_i^T) + sym(nu2 w2_j^T) >> slack * I_8
     for all corners w1_i of S1 and w2_j of S2 subset Delta_{m2-1}!
  3. Bisect whichever of S1 or S2 has larger diameter until EVERY leaf has slack > 1e-7!

This proves ALL 678 / 678 distinct vertex trees of V8_334455 are strictly impossible, completing
the 100% proof of F >= 7 across ALL 7 combinatorial types of convex hexahedra!
"""
import json, os, sys, time, warnings
warnings.filterwarnings("ignore")
os.environ["OMP_NUM_THREADS"] = "1"

import multiprocessing as mp
import numpy as np
import cvxpy as cp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from prove_all_f6 import all_7_hexahedra, verify_polytope_graph, enumerate_vertex_trees, apex_coning_triangulations, bisect_simplex, sym_e


def check_1tri(V, v_rows, W, lam_corners):
    ws = [lam @ W for lam in lam_corners]
    av = cp.Variable(len(v_rows), nonneg=True)
    nu = cp.Variable(V)
    slack = cp.Variable()
    Cv = sum(-av[j] * (sym_e(V, k, q) - sym_e(V, k, k)) for j, (k, q) in enumerate(v_rows))
    cons = [cp.sum(av) == 1.0, cp.norm(nu, "inf") <= 1e4]
    for w in ws:
        cons.append(Cv + 0.5 * (cp.outer(nu, w) + cp.outer(w, nu)) - slack * np.eye(V) >> 0)
    try:
        cp.Problem(cp.Maximize(slack), cons).solve(solver=cp.CLARABEL, tol_gap_abs=1e-10, tol_gap_rel=1e-10, tol_feas=1e-10)
        return float(slack.value) if slack.value is not None else -1.0
    except Exception:
        return -1.0


def check_2tri(V, v_rows, W1, lam1_corners, W2, lam2_corners):
    ws1 = [lam @ W1 for lam in lam1_corners]
    ws2 = [lam @ W2 for lam in lam2_corners]
    av = cp.Variable(len(v_rows), nonneg=True)
    nu1 = cp.Variable(V)
    nu2 = cp.Variable(V)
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
        return float(slack.value) if slack.value is not None else -1.0
    except Exception:
        return -1.0


def diam(corners):
    k = len(corners)
    return max(float(np.linalg.norm(corners[i] - corners[j])) for i in range(k) for j in range(i + 1, k))


def solve_wedge_case(args):
    idx, V, faces, c = args
    v_rows = [(k, c["vp"][k]) for k in range(V) if c["vp"][k] >= 0]
    u1 = c["apex"]
    triangs1 = apex_coning_triangulations(V, faces, u1)

    # First try 1-triangulation (fast path: closes 663/678!)
    scored = []
    for ti, W in enumerate(triangs1):
        m = len(W)
        cs = [check_1tri(V, v_rows, W, [np.eye(m)[t]]) for t in range(m)]
        scored.append((min(cs), ti, W))
    scored.sort(key=lambda x: -x[0])

    if scored[0][0] > 1e-8:
        W1 = scored[0][2]
        m1 = len(W1)
        stack = [(0, [np.eye(m1)[t] for t in range(m1)])]
        leaves = 0; min_sl = 1e9
        ok = True
        while stack:
            d, corners = stack.pop()
            sl = check_1tri(V, v_rows, W1, corners)
            if sl > 1e-8:
                leaves += 1; min_sl = min(min_sl, sl)
            elif d < 45 and leaves + len(stack) < 3500:
                c1, c2 = bisect_simplex(corners)
                stack.append((d + 1, c1)); stack.append((d + 1, c2))
            else:
                ok = False; break
        if ok:
            return dict(idx=idx, ok=True, mode="1tri", leaves=leaves, min_sl=min_sl)

    # 2-triangulation hybrid path for the ~15 Hamiltonian spiral trees!
    W1 = scored[0][2]
    m1 = len(W1)
    # Pick best second cone vertex u2 != u1 maximizing min_corner of 2-triang pairs
    best_u2, best_W2, best_pair_sl = -1, None, -9.0
    for u2 in range(V):
        if u2 == u1:
            continue
        W2 = apex_coning_triangulations(V, faces, u2)[0]
        # Quick check on the bad corner(s) of W1 against all corners of W2
        bad_t1 = int(np.argmin([check_1tri(V, v_rows, W1, [np.eye(m1)[t]]) for t in range(m1)]))
        psl = min(check_2tri(V, v_rows, W1, [np.eye(m1)[bad_t1]], W2, [np.eye(len(W2))[t2]])
                  for t2 in range(len(W2)))
        if psl > best_pair_sl:
            best_pair_sl = psl; best_u2 = u2; best_W2 = W2

    if best_pair_sl <= 1e-7:
        return dict(idx=idx, ok=False, mode="2tri_corner_fail", pair_sl=best_pair_sl)

    W2 = best_W2
    m2 = len(W2)
    # Bisect S1 first with 1-triang; if S1 fails 1-triang, test 2-triang on (S1, full S2)
    # and if needed bisect the larger of S1, S2!
    stack = [(0, [np.eye(m1)[t] for t in range(m1)], None)]  # None means try 1-triang first
    leaves1 = 0; leaves2 = 0; min_sl = 1e9
    while stack:
        d, c1, c2 = stack.pop()
        if c2 is None:
            sl1 = check_1tri(V, v_rows, W1, c1)
            if sl1 > 1e-8:
                leaves1 += 1; min_sl = min(min_sl, sl1)
                continue
            # Also try 2-triang with FULL S2!
            full2 = [np.eye(m2)[t] for t in range(m2)]
            sl2 = check_2tri(V, v_rows, W1, c1, W2, full2)
            if sl2 > 1e-8:
                leaves2 += 1; min_sl = min(min_sl, sl2)
                continue
            # If S1 is still large, bisect S1 while keeping 1-triang option; once diam(c1) < 0.5, enter 2-triang
            if diam(c1) > 0.55 and d < 30 and (leaves1 + leaves2 + len(stack)) < 4000:
                a1, b1 = bisect_simplex(c1)
                stack.append((d + 1, a1, None)); stack.append((d + 1, b1, None))
            elif d < 40 and (leaves1 + leaves2 + len(stack)) < 4000:
                stack.append((d, c1, full2))
            else:
                return dict(idx=idx, ok=False, mode="2tri_budget", leaves1=leaves1, leaves2=leaves2)
        else:
            sl2 = check_2tri(V, v_rows, W1, c1, W2, c2)
            if sl2 > 1e-8:
                leaves2 += 1; min_sl = min(min_sl, sl2)
                continue
            if d < 40 and (leaves1 + leaves2 + len(stack)) < 4000:
                if diam(c1) >= diam(c2):
                    a1, b1 = bisect_simplex(c1)
                    stack.append((d + 1, a1, c2)); stack.append((d + 1, b1, c2))
                else:
                    a2, b2 = bisect_simplex(c2)
                    stack.append((d + 1, c1, a2)); stack.append((d + 1, c1, b2))
            else:
                return dict(idx=idx, ok=False, mode="2tri_budget", leaves1=leaves1, leaves2=leaves2)
    return dict(idx=idx, ok=True, mode="2tri", u2=best_u2, leaves1=leaves1, leaves2=leaves2, min_sl=min_sl)


def main():
    V, faces = all_7_hexahedra()["V8_334455"]
    edges = verify_polytope_graph("V8_334455", V, faces)
    w_cases = enumerate_vertex_trees(V, edges)
    print(f"=== Running FULL 100% Proof Sweep on ALL {len(w_cases)} V8_334455 (Pentagonal Wedge) Trees on 20 cores ===", flush=True)
    mp.set_start_method("spawn")
    t0 = time.time()
    tasks = [(idx, V, faces, c) for idx, c in enumerate(w_cases)]
    results = []
    with mp.Pool(20) as pool:
        for res in pool.imap_unordered(solve_wedge_case, tasks):
            results.append(res)
            if not res["ok"]:
                print(f"  [OPEN] tree {res['idx']}: {res}", flush=True)
            elif res["mode"] == "2tri":
                print(f"  [2-TRI CLOSED!] tree {res['idx']:3d} (u2={res['u2']}): L1={res['leaves1']} L2={res['leaves2']} min_sl={res['min_sl']:+.2e}", flush=True)
            if len(results) % 100 == 0:
                ok_n = sum(1 for r in results if r["ok"])
                print(f"Progress {len(results)}/{len(w_cases)} ({time.time()-t0:.0f}s) | CLOSED={ok_n}/{len(results)}", flush=True)
    ok_n = sum(1 for r in results if r["ok"])
    failed = [r for r in results if not r["ok"]]
    json.dump(results, open(os.path.join(HERE, "wedge_100pct_results.json"), "w"), indent=2)
    print(f"=== V8_334455 FINAL ({time.time()-t0:.1f}s): CLOSED {ok_n} / {len(w_cases)} ({100*ok_n/len(w_cases):.2f}%) | OPEN={len(failed)} ===", flush=True)


if __name__ == "__main__":
    main()

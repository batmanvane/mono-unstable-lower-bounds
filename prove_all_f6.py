"""20-Core Complete SOS Refutation Sweep over ALL 7 Combinatorial Types of Convex Hexahedra (F=6).

All 7 convex hexahedra (Steinitz / Euler V - E + 6 = 2):
  V=5: (3,3,3,3,3,3)    triangular bipyramid
  V=6: (5,3,3,3,3,3)    pentagonal pyramid
  V=6: (4,4,3,3,3,3)    tetragonal antiwedge
  V=7: (5,4,4,3,3,3)    capped wedge / truncated pyramid
  V=7: (4,4,4,4,3,3)    contracted cube
  V=8: (4,4,4,4,4,4)    combinatorial cube
  V=8: (3,3,4,4,5,5)    pentagonal wedge

For each type, we enumerate all symmetry classes of (vertex spanning tree T, apex).
For each (T, apex), we generate all exact apex-coning triangulations (triangulating every
face not containing `apex` and coning to `apex`, so EVERY tet contains `apex` and w[apex]=1/4).
Then we certify 100% of the centroid simplex Delta_{m-1} via adaptive bisection with the
V x V Dual SOS SDP:
    C_V(av) + 0.5*(nu w^T + w nu^T) >> slack * I   for all corners w of sub-simplex,
    sum(av) = 1, av >= 0, slack > 1e-6.
"""
import itertools, json, os, sys, time, warnings
warnings.filterwarnings("ignore")
os.environ["OMP_NUM_THREADS"] = "1"

import multiprocessing as mp
import numpy as np
import cvxpy as cp

HERE = os.path.dirname(os.path.abspath(__file__))


def sym_e(n, p, q):
    E = np.zeros((n, n))
    E[p, q] += 0.5
    E[q, p] += 0.5
    return E


def all_7_hexahedra():
    """Explicit cyclic face-vertex lists for all 7 combinatorial types of convex hexahedra."""
    types = {}
    # 1. V=5: Triangular bipyramid (3,3,3,3,3,3) - poles 0,1; equator 2,3,4
    types["V5_333333"] = (5, [
        [0, 2, 3], [0, 3, 4], [0, 4, 2],
        [1, 3, 2], [1, 4, 3], [1, 2, 4],
    ])
    # 2. V=6: Pentagonal pyramid (5,3,3,3,3,3) - apex 0; base 1,2,3,4,5
    types["V6_533333"] = (6, [
        [1, 2, 3, 4, 5],
        [0, 1, 2], [0, 2, 3], [0, 3, 4], [0, 4, 5], [0, 5, 1],
    ])
    # 3. V=6: Tetragonal antiwedge (4,4,3,3,3,3) - cube with two non-adjacent edges on opposite faces?
    # Simpler: 2 quads sharing edge (0,1): [0,1,2,3] and [0,1,5,4], plus 4 triangles:
    # Wait: edges of [0,1,2,3] and [1,0,4,5] share (0,1). Remaining vertices 2,3,4,5:
    # connect (2,5), (3,4), (2,4) -> triangles [1,2,5], [0,4,3], [2,3,4], [2,4,5]!
    # Check degrees: F=6, V=6, E=(4+4+3+3+3+3)/2=10, V-E+F=2! Check 3-connected!
    types["V6_443333"] = (6, [
        [0, 1, 2, 3], [1, 0, 4, 5],
        [1, 5, 2], [0, 3, 4], [2, 4, 3], [2, 5, 4],
    ])
    # 4. V=7: (4,4,4,4,3,3) - Cube [0..7] with edge (6,7) contracted to vertex 6!
    # Cube faces: [0,1,3,2], [4,5,7,6], [0,1,5,4], [2,3,7,6], [0,2,6,4], [1,3,7,5]
    # Contracting 7->6 turns [4,5,7,6]->[4,5,6] and [2,3,7,6]->[2,3,6], others stay 4-gons!
    types["V7_444433"] = (7, [
        [0, 1, 3, 2], [0, 1, 5, 4], [0, 2, 6, 4], [1, 3, 6, 5],
        [4, 5, 6], [2, 3, 6],
    ])
    # 5. V=7: (5,4,4,3,3,3) - Pentagonal prism/wedge with one edge contracted, or:
    # Base pentagon [0,1,2,3,4], top edge (5,6):
    # Faces: [0,1,2,3,4], [0,1,5,6], [1,2,5], [2,3,6,5]? Wait: if [1,2,5] is tri, then 5 connects to 1,2,0,6.
    # Let's construct cleanly: take pentagonal pyramid [0..4] + apex 5, truncate one base edge? No, bevel vertex 0?
    # Better: base [0,1,2,3,4], vertex 5 above (0,1,2), vertex 6 above (0,4,3):
    # Faces: [0,1,2,3,4] (5), [0,1,5,6]? No, if edge (5,6) connects to 0 and 2?
    # Try: [0,1,2,3,4] (5), [0,1,5] (3), [1,2,6,5] (4), [2,3,6] (3), [3,4,5? no]:
    # Standard (5,4,4,3,3,3): take cube (4,4,4,4,4,4), slice off one vertex? That adds a face (F=7).
    # Instead, take pentagonal wedge (3,3,4,4,5,5) and contract an edge between a 5-gon and a 3-gon?
    # Let's build pentagonal wedge (3,3,4,4,5,5) first!
    # Pentagonal wedge (V=8, F=6, E=12):
    # Two 5-gons sharing edge (0,1): F0=[0,1,2,3,4], F1=[1,0,5,6,7].
    # Two 4-gons: F2=[1,2,7]? Wait: at vertex 1, faces are F0, F1, and one more (deg 3).
    # So edge (1,2) of F0 and (1,7) of F1 lie on a face! Make it a triangle [1,2,7] (3)!
    # At vertex 0: edges (0,4) and (0,5) -> triangle [0,5,4] (3)!
    # Remaining edges: (2,3), (3,4) on F0; (7,6), (6,5) on F1; plus (2,7) and (4,5).
    # Connect (3,6): gives TWO 4-gons [2,3,6,7] and [3,4,5,6]!
    # Check: F0=[0,1,2,3,4](5), F1=[1,0,5,6,7](5), F2=[2,3,6,7](4), F3=[3,4,5,6](4), F4=[1,2,7](3), F5=[0,5,4](3)!
    # Degrees of vertices: every vertex in 3 faces -> simple! F=6, V=8, E=12!
    types["V8_334455"] = (8, [
        [0, 1, 2, 3, 4], [1, 0, 5, 6, 7],
        [2, 3, 6, 7], [3, 4, 5, 6],
        [1, 2, 7], [0, 5, 4],
    ])
    # Now contract edge (0, 5) in V8_334455 (merge 5->0, relabel 6->5, 7->6):
    # F0=[0,1,2,3,4](5), F1=[1,0,5,6](4), F2=[2,3,5,6](4), F3=[3,4,0,5]? Wait: F3=[3,4,5,6] -> [3,4,0,5](4)?
    # Wait: (0,5) is in F1=[1,0,5,6,7] and F5=[0,5,4], so F5 disappears! That reduces F to 5!
    # To keep F=6 and reduce V from 8 to 7, contract an edge NOT in any triangle!
    # Edge (3, 6) is ONLY in F2=[2,3,6,7](4) and F3=[3,4,5,6](4)!
    # Contracting (3, 6) (merge 6->3, relabel 7->6):
    # F0=[0,1,2,3,4](5), F1=[1,0,5,3,6](5)? Wait: 6 was in F1! So F0(5), F1(5), F2=[2,3,6](3), F3=[3,4,5](3), F4=[1,2,6](3), F5=[0,5,4](3) -> (5,5,3,3,3,3)?
    # Wait: 5+5+3+3+3+3 = 22! Let's check: edge (3,6) is in F2 and F3, and vertex 3 is in F0, vertex 6 is in F1 -> F0 and F1 now touch at vertex 3 (deg 4)!
    # Wait: then what about (5,4,4,3,3,3)? Contract edge (2,3) which is in F0(5) and F2(4):
    # F0 becomes 4-gon, F2 becomes 3-gon, F1 stays 5-gon, F3 stays 4-gon, F4 stays 3-gon, F5 stays 3-gon -> (5,4,4,3,3,3)!!
    # Let's verify contracting (2,3) in V8_334455 (merge 3->2, relabel 4->3, 5->4, 6->5, 7->6):
    # F0=[0,1,2,3](4), F1=[1,0,4,5,6](5), F2=[2,5,6](3), F3=[2,3,4,5](4), F4=[1,2,6](3), F5=[0,4,3](3) -> (5,4,4,3,3,3)!
    # Check E: (4+5+3+4+3+3)/2 = 11, V=7, F=6, Euler=2!
    types["V7_544333"] = (7, [
        [0, 1, 2, 3], [1, 0, 4, 5, 6],
        [2, 5, 6], [2, 3, 4, 5],
        [1, 2, 6], [0, 4, 3],
    ])
    # Wait: what about V7_553333? Let's check if (5,5,3,3,3,3) is a valid convex hexahedron!
    # In V8_334455, F0 and F1 ALREADY share edge (0,1), so merging 3 and 6 makes F0 and F1 share edge (0,1) AND vertex 3 -> NOT a valid 3-polytope (two faces can only intersect in a single edge or vertex!).
    # So there really are ONLY 2 types with V=7: V7_444433 and V7_544333!

    # 6. V=8: Cube (4,4,4,4,4,4)
    types["V8_444444"] = (8, [
        [0, 1, 3, 2], [4, 6, 7, 5],
        [0, 4, 5, 1], [2, 3, 7, 6],
        [0, 2, 6, 4], [1, 5, 7, 3],
    ])
    return types


def verify_polytope_graph(name, V, faces):
    """Sanity-check Euler formula, edge-2-face property, and face-intersection validity."""
    edges = {}
    for fi, cyc in enumerate(faces):
        m = len(cyc)
        for i in range(m):
            e = tuple(sorted((cyc[i], cyc[(i + 1) % m])))
            edges.setdefault(e, []).append(fi)
    assert all(len(fs) == 2 for fs in edges.values()), f"{name}: bad edge incidence"
    E = len(edges)
    F = len(faces)
    assert V - E + F == 2, f"{name}: Euler failed"
    # Every pair of faces intersects in empty, 1 vertex, or 1 edge (2 vertices forming an edge)
    for f1, f2 in itertools.combinations(range(F), 2):
        inter = set(faces[f1]) & set(faces[f2])
        assert len(inter) <= 2, f"{name}: faces {f1},{f2} share {inter}"
        if len(inter) == 2:
            assert tuple(sorted(inter)) in edges, f"{name}: faces {f1},{f2} share non-edge {inter}"
    return sorted(edges.keys())


def enumerate_vertex_trees(V, edges):
    """Enumerate all symmetry classes of (vertex spanning tree T, apex)."""
    es = set(edges)
    autos = [p for p in itertools.permutations(range(V))
             if all(tuple(sorted((p[i], p[j]))) in es for i, j in edges)]
    trees = []
    for sub in itertools.combinations(edges, V - 1):
        comp = list(range(V))
        def find(x):
            while comp[x] != x: x = comp[x]
            return x
        ok = True
        for i, j in sub:
            a, c = find(i), find(j)
            if a == c: ok = False; break
            comp[a] = c
        if ok:
            trees.append(frozenset(sub))

    seen = set()
    v_cases = []
    for T in trees:
        v_adj = {k: [] for k in range(V)}
        for u, v in T:
            v_adj[u].append(v); v_adj[v].append(u)
        for apex in range(V):
            key = (T, apex)
            if key in seen:
                continue
            vp = {apex: -1}
            q = [apex]
            while q:
                u = q.pop()
                for v in v_adj[u]:
                    if v not in vp:
                        vp[v] = u; q.append(v)
            v_cases.append(dict(apex=apex, vp=vp))
            for p in autos:
                T2 = frozenset(tuple(sorted((p[i], p[j]))) for i, j in T)
                seen.add((T2, p[apex]))
    return v_cases


def poly_triangulations(cyc):
    """All triangulations of a convex k-gon (k in {3,4,5}) given in cyclic order."""
    k = len(cyc)
    if k == 3:
        return [[tuple(cyc)]]
    if k == 4:
        a, b, c, d = cyc
        return [[(a, b, c), (a, c, d)], [(b, c, d), (b, d, a)]]
    if k == 5:
        # 5 triangulations of a pentagon (fan from each vertex i)
        out = []
        for i in range(5):
            v = [cyc[(i + j) % 5] for j in range(5)]
            out.append([(v[0], v[1], v[2]), (v[0], v[2], v[3]), (v[0], v[3], v[4])])
        return out
    if k == 6:
        # Fan triangulations of a hexagon (6 fans)
        out = []
        for i in range(6):
            v = [cyc[(i + j) % 6] for j in range(6)]
            out.append([(v[0], v[1], v[2]), (v[0], v[2], v[3]), (v[0], v[3], v[4]), (v[0], v[4], v[5])])
        return out
    raise ValueError(f"Unsupported polygon size {k}")


def apex_coning_triangulations(V, faces, apex):
    """All exact triangulations of the polyhedron obtained by coning from `apex` to all
    faces not containing `apex`. Every tet contains `apex`, so w[apex] == 1/4 always."""
    opp_faces = [cyc for cyc in faces if apex not in cyc]
    per_face = [poly_triangulations(cyc) for cyc in opp_faces]
    triangs = []
    for combo in itertools.product(*per_face):
        tets = []
        for tris in combo:
            for (a, b, c) in tris:
                tets.append((apex, a, b, c))
        m = len(tets)
        W = np.zeros((m, V))
        for t, tet in enumerate(tets):
            for k in tet: W[t, k] = 0.25
        triangs.append(W)
    return triangs


def check_simplex_sdp(V, v_rows, W, lam_corners):
    ws = [lam @ W for lam in lam_corners]
    av = cp.Variable(len(v_rows), nonneg=True)
    nu = cp.Variable(V)
    slack = cp.Variable()
    Cv = sum(-av[j] * (sym_e(V, k, q) - sym_e(V, k, k)) for j, (k, q) in enumerate(v_rows))
    cons = [cp.sum(av) == 1.0, cp.norm(nu, "inf") <= 200.0]
    for w in ws:
        cons.append(Cv + 0.5 * (cp.outer(nu, w) + cp.outer(w, nu)) - slack * np.eye(V) >> 0)
    try:
        cp.Problem(cp.Maximize(slack), cons).solve(solver=cp.CLARABEL, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9)
        return float(slack.value) if slack.value is not None else -1.0
    except Exception:
        return -1.0


def bisect_simplex(corners):
    k = len(corners)
    best_d, bi, bj = -1.0, 0, 1
    for i in range(k):
        for j in range(i + 1, k):
            d = float(np.linalg.norm(corners[i] - corners[j]))
            if d > best_d: best_d, bi, bj = d, i, j
    mid = 0.5 * (corners[bi] + corners[bj])
    return ([mid if m == bi else corners[m] for m in range(k)],
            [mid if m == bj else corners[m] for m in range(k)])


def solve_one_case(args):
    name, idx, V, faces, case, max_depth, max_leaves = args
    v_rows = [(k, case["vp"][k]) for k in range(V) if case["vp"][k] >= 0]
    triangs = apex_coning_triangulations(V, faces, case["apex"])

    # Score triangulations by worst single-corner slack (pick the strongest triangulation first!)
    scored = []
    for ti, W in enumerate(triangs):
        m = len(W)
        c_slacks = [check_simplex_sdp(V, v_rows, W, [np.eye(m)[t]]) for t in range(m)]
        scored.append((min(c_slacks), ti, W))
    scored.sort(key=lambda x: -x[0])

    best_min_corner = scored[0][0]
    if best_min_corner <= 1e-6:
        return dict(name=name, idx=idx, ok=False, leaves=0, min_corner=best_min_corner)

    # Try top 3 triangulations with adaptive bisection
    for min_c, ti, W in scored[:3]:
        if min_c <= 1e-6:
            break
        m = len(W)
        stack = [(0, [np.eye(m)[t] for t in range(m)])]
        leaves = 0
        max_d = 0
        ok = True
        while stack:
            depth, corners = stack.pop()
            sl = check_simplex_sdp(V, v_rows, W, corners)
            if sl > 1e-6:
                leaves += 1
                max_d = max(max_d, depth)
            elif depth < max_depth and leaves + len(stack) < max_leaves:
                c1, c2 = bisect_simplex(corners)
                stack.append((depth + 1, c1))
                stack.append((depth + 1, c2))
            else:
                ok = False
                break
        if ok:
            return dict(name=name, idx=idx, ok=True, leaves=leaves, max_d=max_d, ti=ti, min_corner=min_c)

    return dict(name=name, idx=idx, ok=False, leaves=max_leaves, min_corner=best_min_corner)


def main():
    types = all_7_hexahedra()
    mp.set_start_method("spawn")
    summary = {}
    t_global = time.time()
    for name, (V, faces) in types.items():
        edges = verify_polytope_graph(name, V, faces)
        v_cases = enumerate_vertex_trees(V, edges)
        t0 = time.time()
        tasks = [(name, idx, V, faces, c, 12, 1500) for idx, c in enumerate(v_cases)]
        with mp.Pool(min(20, len(tasks))) as pool:
            results = pool.map(solve_one_case, tasks)
        ok_n = sum(1 for r in results if r["ok"])
        tot_leaves = sum(r["leaves"] for r in results if r["ok"])
        failed = [r for r in results if not r["ok"]]
        print(f"=== {name:10s} (V={V}, F=6): REFUTED {ok_n:4d} / {len(v_cases):4d} ({100*ok_n/len(v_cases):5.1f}%) | leaves={tot_leaves:5d} | failed={len(failed):3d} | {time.time()-t0:.1f}s ===", flush=True)
        if failed:
            pos_corner = sum(1 for r in failed if r["min_corner"] > 1e-6)
            print(f"    failed details: {pos_corner} had min_corner>0 (just needed more leaves), {len(failed)-pos_corner} had min_corner<=0", flush=True)
        summary[name] = dict(V=V, total=len(v_cases), refuted=ok_n, leaves=tot_leaves, failed=len(failed), failed_list=failed[:20])
    json.dump(summary, open(os.path.join(HERE, "f6_all7_summary.json"), "w"), indent=2)
    print(f"=== ALL 7 HEXAHEDRA DONE IN {time.time()-t_global:.1f}s ===", flush=True)


if __name__ == "__main__":
    main()

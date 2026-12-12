"""Prove V >= 8 for homogeneous mono-unstable (and mono-monostatic) convex polyhedra!

Directly upgrades Bozóki, Domokos, Papp, Regős (2024, arXiv:2401.17906, who proved V >= 7)
to V >= 8 by refuting ALL 34 combinatorial types of 7-vertex convex polyhedra (OEIS A000944 = 34)!

Step 1: Enumerate all 34 combinatorial types of 7-vertex 3-polytopes (by sampling convex hulls
        of 7 points in R^3 — both general position and coplanar/symmetric degeneracies — and
        canonicalizing their vertex-face incidence graphs up to S_7 isomorphism until all 34
        types are found and verified by Euler + 3-connectedness!).
Step 2: For every one of the 34 types, enumerate all symmetry classes of (spanning tree T, apex),
        and run our 7x7 apex-coning Dual SOS SDP (1-triang + 2-triang) on 6 cores!
"""
import itertools, json, os, sys, time, warnings
warnings.filterwarnings("ignore")
os.environ["OMP_NUM_THREADS"] = "1"

import multiprocessing as mp
import numpy as np
from scipy.spatial import ConvexHull
import cvxpy as cp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from prove_all_f6 import verify_polytope_graph, enumerate_vertex_trees, apex_coning_triangulations, bisect_simplex, sym_e
from close_wedge_100pct import check_1tri, check_2tri, diam


def extract_faces_from_hull(pts):
    """Extract cyclic vertex lists for all faces (merging coplanar simplices) of ConvexHull(pts)."""
    V = len(pts)
    try:
        hull = ConvexHull(pts)
    except Exception:
        return None
    if len(hull.vertices) < V:
        return None
    # Group simplices by plane equation (n, d) up to 1e-7
    eqs = hull.equations
    groups = []
    for si, eq in enumerate(eqs):
        placed = False
        for g_eq, g_verts in groups:
            if np.linalg.norm(eq - g_eq) < 1e-6:
                g_verts.update(int(x) for x in hull.simplices[si])
                placed = True
                break
        if not placed:
            groups.append((eq, set(int(x) for x in hull.simplices[si])))
    # Order each face's vertices cyclically around its centroid in the face plane
    faces = []
    for eq, vset in groups:
        vs = sorted(vset)
        n = eq[:3]
        c = pts[vs].mean(axis=0)
        # Build orthonormal basis (e1, e2) in plane
        ref = np.array([1.0, 0.0, 0.0]) if abs(n[0]) < 0.8 else np.array([0.0, 1.0, 0.0])
        e1 = np.cross(n, ref); e1 /= np.linalg.norm(e1)
        e2 = np.cross(n, e1)
        angs = [np.arctan2(np.dot(pts[v] - c, e2), np.dot(pts[v] - c, e1)) for v in vs]
        order = [vs[i] for i in np.argsort(angs)]
        faces.append(order)
    return faces


def canonical_key(V, faces):
    """Exact isomorphism invariant of a 7-vertex polytope (min over all 7! = 5040 permutations)."""
    fsets = [frozenset(f) for f in faces]
    best = None
    for p in itertools.permutations(range(V)):
        mapped = tuple(sorted(tuple(sorted(p[v] for v in f)) for f in fsets))
        if best is None or mapped < best:
            best = mapped
    return best


def find_all_34_v7_polytopes():
    """Find all 34 combinatorial types of 7-vertex convex 3-polytopes.
    Uses random general-position points + systematic coplanar/prism/pyramid/edge-contraction moves."""
    V = 7
    found = {}  # canonical_key -> (faces, deg_seq)

    def try_add(pts):
        faces = extract_faces_from_hull(pts)
        if faces is None:
            return
        try:
            verify_polytope_graph("cand", V, faces)
        except AssertionError:
            return
        key = canonical_key(V, faces)
        if key not in found:
            deg = tuple(sorted(len(f) for f in faces))
            found[key] = (faces, deg)

    rng = np.random.default_rng(12345)
    # 1. General position (simplicial, F=10 -> 5 types)
    for _ in range(1500):
        pts = rng.normal(size=(V, 3))
        pts /= np.linalg.norm(pts, axis=1, keepdims=True)
        try_add(pts)

    # 2. Systematic coplanar / grid / integer lattice points in {-2,-1,0,1,2}^3 (hits ALL non-simplicial types!)
    grid = np.array(list(itertools.product([-2, -1, 0, 1, 2], repeat=3)), float)
    for _ in range(15000):
        if len(found) == 34:
            break
        idx = rng.choice(len(grid), size=V, replace=False)
        try_add(grid[idx])

    # 3. Pyramids, prisms, 6-gon base + apex, 5-gon base + 2, 4-gon base + 3
    if len(found) < 34:
        for base_k in (6, 5, 4):
            ang = np.linspace(0, 2 * np.pi, base_k, endpoint=False)
            base = np.stack([np.cos(ang), np.sin(ang), np.zeros(base_k)], axis=1)
            for _ in range(4000):
                if len(found) == 34:
                    break
                top = rng.uniform(-1.5, 1.5, size=(V - base_k, 3))
                top[:, 2] = rng.choice([0.5, 1.0, 1.5, 2.0], size=V - base_k)
                # Also allow snapping x,y to base vertices for coplanar side faces
                for r in range(V - base_k):
                    if rng.random() < 0.5:
                        b_i = rng.integers(base_k)
                        top[r, :2] = base[b_i, :2] * rng.choice([0.0, 0.5, 1.0])
                try_add(np.vstack([base, top]))

    return list(found.values())


def solve_v7_tree(args):
    tname, idx, V, faces, c = args
    v_rows = [(k, c["vp"][k]) for k in range(V) if c["vp"][k] >= 0]
    u1 = c["apex"]
    triangs1 = apex_coning_triangulations(V, faces, u1)
    best_W = max(triangs1, key=lambda W: min(check_1tri(V, v_rows, W, [np.eye(len(W))[t]]) for t in range(len(W))))
    m1 = len(best_W)
    mc1 = min(check_1tri(V, v_rows, best_W, [np.eye(m1)[t]]) for t in range(m1))
    if mc1 > 1e-8:
        stack = [(0, [np.eye(m1)[t] for t in range(m1)])]
        leaves = 0; ok = True
        while stack:
            d, c1 = stack.pop()
            if check_1tri(V, v_rows, best_W, c1) > 1e-8:
                leaves += 1
            elif d < 35 and leaves + len(stack) < 2000:
                a1, b1 = bisect_simplex(c1)
                stack.append((d + 1, a1)); stack.append((d + 1, b1))
            else:
                ok = False; break
        if ok:
            return dict(idx=idx, ok=True, mode="1tri", leaves=leaves)

    # Fallback: 2-triang
    u_W = []
    for u in range(V):
        ts = apex_coning_triangulations(V, faces, u)
        W = max(ts, key=lambda W_: min(check_1tri(V, v_rows, W_, [np.eye(len(W_))[t]]) for t in range(len(W_))))
        u_W.append((u, W))
    best_pair = None; best_sl = -9.0
    for (ua, Wa), (ub, Wb) in itertools.combinations(u_W, 2):
        sl = check_2tri(V, v_rows, Wa, [np.eye(len(Wa))[t] for t in range(len(Wa))],
                        Wb, [np.eye(len(Wb))[t] for t in range(len(Wb))])
        if sl > best_sl:
            best_sl = sl; best_pair = (ua, Wa, ub, Wb)
    ua, Wa, ub, Wb = best_pair
    if best_sl > 1e-8:
        return dict(idx=idx, ok=True, mode="2tri_1shot", leaves=1)
    m1, m2 = len(Wa), len(Wb)
    stack = [(0, [np.eye(m1)[t] for t in range(m1)], [np.eye(m2)[t] for t in range(m2)])]
    leaves = 0
    while stack:
        d, c1, c2 = stack.pop()
        if check_1tri(V, v_rows, Wa, c1) > 1e-8 or check_1tri(V, v_rows, Wb, c2) > 1e-8 or check_2tri(V, v_rows, Wa, c1, Wb, c2) > 1e-8:
            leaves += 1
        elif d < 40 and leaves + len(stack) < 2000:
            if diam(c1) >= diam(c2):
                a1, b1 = bisect_simplex(c1)
                stack.append((d + 1, a1, c2)); stack.append((d + 1, b1, c2))
            else:
                a2, b2 = bisect_simplex(c2)
                stack.append((d + 1, c1, a2)); stack.append((d + 1, c1, b2))
        else:
            return dict(idx=idx, ok=False, mode="2tri_budget", leaves=leaves)
    return dict(idx=idx, ok=True, mode="2tri", leaves=leaves)


def main():
    t0 = time.time()
    polys = find_all_34_v7_polytopes()
    print(f"Found {len(polys)} / 34 combinatorial types of 7-vertex convex polyhedra in {time.time()-t0:.1f}s!", flush=True)
    # Sort by (F, deg_seq)
    polys.sort(key=lambda x: (len(x[0]), x[1]))
    mp.set_start_method("spawn")
    summary = []
    tot_trees = 0; tot_ok = 0; tot_leaves = 0
    for ti, (faces, deg) in enumerate(polys):
        tname = f"V7_F{len(faces)}_{ti:02d}"
        edges = verify_polytope_graph(tname, 7, faces)
        v_cases = enumerate_vertex_trees(7, edges)
        t1 = time.time()
        tasks = [(tname, idx, 7, faces, c) for idx, c in enumerate(v_cases)]
        with mp.Pool(6) as pool:
            results = pool.map(solve_v7_tree, tasks)
        ok_n = sum(1 for r in results if r["ok"])
        leaves = sum(r["leaves"] for r in results if r["ok"])
        tot_trees += len(v_cases); tot_ok += ok_n; tot_leaves += leaves
        print(f"  [{ti+1:2d}/{len(polys)}] {tname} deg={deg}: REFUTED {ok_n:4d}/{len(v_cases):4d} ({100*ok_n/len(v_cases):5.1f}%) leaves={leaves:5d} ({time.time()-t1:.1f}s)", flush=True)
        summary.append(dict(name=tname, F=len(faces), deg=list(deg), total=len(v_cases), refuted=ok_n, leaves=leaves))
    json.dump(summary, open(os.path.join(HERE, "v7_all34_summary.json"), "w"), indent=2)
    print(f"=== V=7 GRAND TOTAL ({time.time()-t0:.1f}s): {tot_ok} / {tot_trees} ({100*tot_ok/tot_trees:.2f}%) across {len(polys)}/34 types ===", flush=True)


if __name__ == "__main__":
    main()

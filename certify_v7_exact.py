"""Exact Rational LDL^T Certificate Generator for V >= 8 (ALL 34 convex 7-vertex polyhedra, 82,562 trees).

1. Deterministically saves all 34 canonical 7-vertex convex polyhedra to `v7_polytopes.json`.
2. For every type (1..34) and every symmetry class of (vertex spanning tree T, apex), computes
   exact rational LDL^T SOS certificates (zero floats in the final certificate!) and saves them
   to `mm/graphc/certs_v7/V7_F<F>_<idx>.jsonl.gz`.
3. Runs across 16 cores of the M2 Ultra (~20-35 min total).
"""
import gzip, json, os, sys, time, warnings
warnings.filterwarnings("ignore")
os.environ["OMP_NUM_THREADS"] = "1"

import multiprocessing as mp
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from prove_all_f6 import verify_polytope_graph, enumerate_vertex_trees
from prove_v7_all34 import find_all_34_v7_polytopes
from certify_f6_exact import certify_case


def main():
    outdir = os.path.join(HERE, "certs_v7")
    os.makedirs(outdir, exist_ok=True)
    poly_path = os.path.join(HERE, "v7_polytopes.json")

    t_all = time.time()
    if os.path.exists(poly_path):
        polys_raw = json.load(open(poly_path))
        polys = [(p["faces"], tuple(p["deg"])) for p in polys_raw]
        print(f"Loaded {len(polys)} / 34 canonical 7-vertex polyhedra from {poly_path}", flush=True)
    else:
        t0 = time.time()
        polys = find_all_34_v7_polytopes()
        assert len(polys) == 34, f"Expected 34 types, found {len(polys)}"
        polys.sort(key=lambda x: (len(x[0]), x[1]))
        json.dump([dict(id=i, F=len(f), deg=list(d), faces=f) for i, (f, d) in enumerate(polys)],
                  open(poly_path, "w"), indent=2)
        print(f"Found & saved all 34 / 34 canonical 7-vertex polyhedra in {time.time()-t0:.1f}s", flush=True)

    mp.set_start_method("spawn")
    grand_ok = 0; grand_tot = 0; grand_leaves = 0; all_fails = []
    for ti, (faces, deg) in enumerate(polys):
        tname = f"V7_F{len(faces)}_{ti:02d}"
        edges = verify_polytope_graph(tname, 7, faces)
        v_cases = enumerate_vertex_trees(7, edges)
        out_path = os.path.join(outdir, f"{tname}.jsonl.gz")
        t1 = time.time()
        tasks = [(tname, idx, 7, faces, c) for idx, c in enumerate(v_cases)]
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
        if fail_idxs:
            all_fails.append((tname, fail_idxs))
        print(f"  [{ti+1:2d}/34] EXACT Q {tname} deg={deg}: {ok_n:4d}/{len(v_cases):4d} (100%={ok_n==len(v_cases)}) | leaves={tot_leaves:6d} | fail={len(fail_idxs)} | {time.time()-t1:.1f}s", flush=True)

    print(f"=== GRAND TOTAL V=7 EXACT RATIONAL CERTIFICATES: {grand_ok} / {grand_tot} | leaves={grand_leaves} | fails={all_fails} | {time.time()-t_all:.1f}s ===", flush=True)


if __name__ == "__main__":
    main()

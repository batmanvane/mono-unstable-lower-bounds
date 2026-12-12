"""Standalone, Zero-Float, Zero-SDP Independent Verifier for V >= 8 (all 34 7-vertex polyhedra)."""
import gzip, json, os, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from prove_all_f6 import verify_polytope_graph, enumerate_vertex_trees, apex_coning_triangulations
from certify_f6_exact import to_W_q, eye_q
from verify_f6_exact import verify_tree_1tri, verify_tree_2tri


def main():
    polys = json.load(open(os.path.join(HERE, "v7_polytopes.json")))
    assert len(polys) == 34, "Must have all 34 combinatorial types of 7-vertex convex polyhedra"
    cert_dir = os.path.join(HERE, "certs_v7")
    t0 = time.time()
    grand_cases = 0; grand_leaves = 0
    for p in polys:
        ti = p["id"]; faces = p["faces"]
        tname = f"V7_F{len(faces)}_{ti:02d}"
        edges = verify_polytope_graph(tname, 7, faces)
        v_cases = enumerate_vertex_trees(7, edges)
        path = os.path.join(cert_dir, f"{tname}.jsonl.gz")
        certs = {}
        with gzip.open(path, "rt") as gz:
            for line in gz:
                rec = json.loads(line)
                certs[rec["idx"]] = rec
        missing = [i for i in range(len(v_cases)) if i not in certs]
        assert not missing, f"{tname}: missing {len(missing)} cases"
        t1 = time.time()
        leaves = 0
        for idx, c in enumerate(v_cases):
            rec = certs[idx]
            assert rec["apex"] == c["apex"]
            v_rows = [(k, c["vp"][k]) for k in range(7) if c["vp"][k] >= 0]
            if rec["mode"] == "1tri":
                W1_q = to_W_q(apex_coning_triangulations(7, faces, rec["u1"])[rec["ti1"]])
                n = verify_tree_1tri(7, v_rows, W1_q, eye_q(len(W1_q)), rec["tree"])
            else:
                W1_q = to_W_q(apex_coning_triangulations(7, faces, rec["u1"])[rec["ti1"]])
                W2_q = to_W_q(apex_coning_triangulations(7, faces, rec["u2"])[rec["ti2"]])
                n = verify_tree_2tri(7, v_rows, W1_q, eye_q(len(W1_q)), W2_q, eye_q(len(W2_q)), rec["tree"])
            assert n > 0, f"{tname}[{idx}]: verification failed!"
            leaves += n
        grand_cases += len(v_cases); grand_leaves += leaves
        print(f"VERIFIED EXACT Q  [{ti+1:2d}/34] {tname}: {len(v_cases):4d}/{len(v_cases):4d} | {leaves:6d} leaves | {time.time()-t1:.1f}s", flush=True)
    print(f"=== Q.E.D.! V >= 8 INDEPENDENTLY VERIFIED IN EXACT RATIONAL ARITHMETIC ({time.time()-t0:.1f}s) ===", flush=True)
    print(f"    34/34 convex 7-vertex polyhedra | {grand_cases}/{grand_cases} trees | {grand_leaves} exact LDL^T leaves | ZERO floats!", flush=True)


if __name__ == "__main__":
    main()

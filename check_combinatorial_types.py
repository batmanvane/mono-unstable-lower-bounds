"""Completeness check of the combinatorial types used by the verifiers.

The counts of 3-dimensional convex polytopes are classical: 7 types with 6 faces and
34 types with 7 vertices (OEIS A000944).  A list of that length is therefore complete as
soon as every entry is a polyhedral face lattice and no two entries are isomorphic:
  - every vertex pair of a face boundary lies in exactly two faces, and V - E + F = 2,
  - the faces around every vertex form a single cycle (closed surface, hence a sphere),
  - the graph is 3-connected (Steinitz: the lattice is that of a convex polytope),
  - the lattices are pairwise non-isomorphic (canonical form over all vertex relabelings).
The check itself uses only the standard library; importing the list of hexahedra from
prove_all_f6.py requires numpy and cvxpy to be installed.
"""
import itertools, json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from prove_all_f6 import all_7_hexahedra


def connected(nodes, adj):
    nodes = set(nodes); start = next(iter(nodes)); seen = {start}; todo = [start]
    while todo:
        for y in adj[todo.pop()]:
            if y in nodes and y not in seen:
                seen.add(y); todo.append(y)
    return seen == nodes


def check_polyhedral(V, faces):
    edge_faces = {}
    for i, f in enumerate(faces):
        assert len(f) >= 3 and len(set(f)) == len(f)
        for a, b in zip(f, f[1:] + f[:1]):
            edge_faces.setdefault(frozenset((a, b)), []).append(i)
    assert all(len(x) == 2 for x in edge_faces.values())
    assert V - len(edge_faces) + len(faces) == 2
    adj = {v: set() for v in range(V)}
    for e in edge_faces:
        a, b = e; adj[a].add(b); adj[b].add(a)
    for v in range(V):
        # link of v: neighbours joined when consecutive around a face through v
        link = {u: set() for u in adj[v]}
        for f in faces:
            if v in f:
                k = f.index(v); a, b = f[k - 1], f[(k + 1) % len(f)]
                link[a].add(b); link[b].add(a)
        assert all(len(x) == 2 for x in link.values()) and connected(link, link)
    for cut in itertools.combinations(range(V), 2):
        assert connected(set(range(V)) - set(cut), adj)
    return adj


def canonical(V, faces, adj):
    """Smallest face-set (as bitmasks) over all relabelings that sort vertices by degree."""
    classes = {}
    for v in range(V):
        classes.setdefault((len(adj[v]), tuple(sorted(len(f) for f in faces if v in f))), []).append(v)
    keys = sorted(classes)
    best = None
    for perms in itertools.product(*(itertools.permutations(classes[k]) for k in keys)):
        pos = {v: i for i, v in enumerate(itertools.chain(*perms))}
        c = tuple(sorted(sum(1 << pos[v] for v in f) for f in faces))
        if best is None or c < best:
            best = c
    return (tuple((k, len(classes[k])) for k in keys), best)


def main():
    hexa = [(V, [list(f) for f in faces]) for V, faces in all_7_hexahedra().values()]
    sept = [(7, [list(f) for f in p["faces"]]) for p in json.load(open(os.path.join(HERE, "v7_polytopes.json")))]
    for name, types, count in (("F = 6", hexa, 7), ("V = 7", sept, 34)):
        forms = {canonical(V, faces, check_polyhedral(V, faces)) for V, faces in types}
        assert len(types) == count and len(forms) == count, (name, len(types), len(forms))
        if name == "F = 6":
            assert all(len(faces) == 6 for _, faces in types)
        print(f"{name}: {count} polyhedral types, pairwise non-isomorphic -> list is complete")


if __name__ == "__main__":
    main()

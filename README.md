# Machine-Verified Lower Bounds for Homogeneous Mono-Unstable and Mono-Monostatic Convex Polyhedra

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25132847.svg)](https://doi.org/10.5281/zenodo.25132847)

**Author:** Robert Flassig, Brandenburg University of Applied Sciences, Department of Engineering  
**Preprint:** [`paper.pdf`](paper.pdf) ([LaTeX source](paper.tex)) | **Zenodo Archive:** [10.5281/zenodo.25132847](https://doi.org/10.5281/zenodo.25132847)

This repository contains the complete, self-contained, **exact rational arithmetic** proof certificates, independent verifiers, and Lean 4 formalization establishing two new sharp lower bounds for homogeneous (uniform-density) convex polyhedra in ℝ³:

- **Theorem 1 (*F* ≥ 7):** Every homogeneous, mono-unstable (and hence every homogeneous, mono-monostatic) convex polyhedron has at least **7 faces** (*F* ≥ 7).
  - Certified across all **7** combinatorial types of convex hexahedra (OEIS A000944(6) = 7), covering all **2,381** symmetry classes of rooted vertex spanning trees via **62,694** exact rational *LDL*ᵀ Sum-of-Squares (SOS) leaves (`1.45 MB` compressed, **zero floating-point arithmetic** during verification, ~5 min on 1 CPU core).
- **Theorem 2 (*V* ≥ 8):** Every homogeneous, mono-unstable (and hence every homogeneous, mono-monostatic) convex polyhedron has at least **8 vertices** (*V* ≥ 8).
  - Directly improves the *V* ≥ 7 bound of Bozóki, Domokos, Papp, and Regős (2024, [`arXiv:2401.17906`](https://arxiv.org/abs/2401.17906)), covering all **34** combinatorial types of convex 7-vertex polyhedra (OEIS A000944(7) = 34) and all **82,562** symmetry classes of rooted vertex spanning trees via **174,704** exact rational *LDL*ᵀ leaves (`5.4 MB` compressed, **zero floating-point arithmetic** during verification, ~4 min on 1 CPU core).

## Method Summary

1. **Spanning-Tree Reduction:** If a convex polyhedron *P* ⊂ ℝ³ with centroid at the origin (*G* = 0) has a single unstable equilibrium vertex *v*<sub>apex</sub> (*U* = 1), then every vertex *v<sub>k</sub>* ≠ *v*<sub>apex</sub> has an edge-neighbor *v*<sub>*q*(*k*)</sub> with *v*<sub>*q*(*k*)</sub> · *v<sub>k</sub>* ≥ ‖*v<sub>k</sub>*‖² (equality occurs if the edge is orthogonal to *v<sub>k</sub>*), which still implies ‖*v*<sub>*q*(*k*)</sub>‖ > ‖*v<sub>k</sub>*‖ because the two vertices are distinct. Choosing one ascending edge per non-apex vertex yields a spanning tree *T* of the 1-skeleton of *P* rooted at *v*<sub>apex</sub>.
2. **Exact Vertex-Coning Centroid Parameterization:** For any vertex *u* of a strictly convex polyhedron *P*, triangulating all faces not containing *u* and coning each triangle to *u* partitions *P* into *m* positively oriented tetrahedra *T*<sub>1</sub>, …, *T<sub>m</sub>*. Hence the homogeneous centroid satisfies *G* = ∑<sub>*t*=1…*m*</sub> *λ<sub>t</sub>* *c*(*T<sub>t</sub>*) = 0 for some *λ* ∈ Δ<sub>*m*−1</sub>, giving an exact vertex weight vector *w*(*λ*) = ∑<sub>*t*=1…*m*</sub> *λ<sub>t</sub>* *w*<sup>(*t*)</sup> with *w<sub>u</sub>*(*λ*) = 1/4 identically.
3. **Dual SOS / Gram-Matrix Refutation over Δ<sub>*m*−1</sub>:** In the *V* × *V* Gram matrix *M* = *X X*ᵀ ≽ 0 of vertex coordinates, the centroid condition is *M w*(*λ*) = 0 and the ascent inequalities are *M*<sub>*k*, *q*(*k*)</sub> − *M*<sub>*k*, *k*</sub> ≥ 0. A dual certificate (*a<sub>v</sub>* ≥ 0, ∑ *a<sub>v</sub>* > 0, *ν* ∈ ℝ<sup>*V*</sup>) satisfying

   ```text
   Y(w) := C(a_v) + 1/2 (ν w^T + w ν^T) ≻ 0
   ```

   at all corners of a sub-simplex *S* ⊂ Δ<sub>*m*−1</sub> simultaneously refutes **every** *λ* ∈ *S* by affine convexity of the positive definite cone: Tr(*Y M*) > 0 because *M* ≠ 0, while the ascent inequalities force Tr(*Y M*) ≤ 0. For the hardest 8-vertex Hamiltonian spiral trees, two simultaneous vertex-coning triangulations (*u*<sub>1</sub>, *u*<sub>2</sub>) yield a 2-multiplier certificate:

   ```text
   Y(w_1, w_2) := C(a_v) + sym(ν_1 w_1^T) + sym(ν_2 w_2^T) ≻ 0
   ```

4. **Zero-Float Exact Rational & Lean 4 Verification:**
   - Every certificate is rounded to exact rationals ℚ and verified via exact rational *LDL*ᵀ decomposition with strictly positive pivots (*D<sub>k</sub>* > 0) using Python's `fractions.Fraction` (zero floating-point operations).
   - **Lemma 1 (Spanning-Tree Reduction)** is formally proved in the Lean 4 kernel in [`SpanningTreeReduction.lean`](SpanningTreeReduction.lean) (zero `sorry`, zero external dependencies, constructive).
   - **Lemma 2 (Vertex-Coning Centroid Parameterization & Gram Nullspace)** is formally proved in the Lean 4 kernel in [`VertexConingCentroid.lean`](VertexConingCentroid.lean) (zero `sorry`, zero external dependencies, constructive).
   - **Proposition 1 (Affine Simplex SOS Refutation over any `OrderedCommRing R`)** and its **two-triangulation extension** (all corner pairs of *S*<sub>1</sub> × *S*<sub>2</sub>) are formally proved in the Lean 4 kernel in [`SOSRefutation.lean`](SOSRefutation.lean) (zero `sorry`, zero external dependencies).
   - A concrete rational *LDL*ᵀ certificate checker in [`CubeCert0.lean`](CubeCert0.lean) (zero `sorry`) demonstrates full formal kernel verification of an individual leaf.

## Independent Verification

```bash
# Verify F >= 7 (all 7 hexahedra, 2,381 trees, 62,694 exact rational leaves; ~5 min on 1 CPU core, ZERO floats)
python verify_f6_exact.py

# Verify V >= 8 (all 34 7-vertex polyhedra, 82,562 trees, 174,704 exact rational leaves; ~4 min on 1 CPU core, ZERO floats)
python verify_v7_exact.py

# Lean files: checked with Lean 4.9.0-rc1, pinned in lean-toolchain (elan selects it automatically)

# Verify Lemma 1 (Spanning-Tree Reduction, 0 sorry, constructive)
lean SpanningTreeReduction.lean

# Verify Lemma 2 (Vertex-Coning Centroid & Gram Nullspace, 0 sorry, constructive)
lean VertexConingCentroid.lean

# Verify Proposition 1 and its two-triangulation extension (over any OrderedCommRing R, 0 sorry)
lean SOSRefutation.lean

# Verify sample concrete rational LDL^T certificate in Lean 4 kernel (0 sorry)
lean CubeCert0.lean
```

## Methodology & Transparency Note

The algorithmic discovery, SDP certificate generation, and verification code were developed in a human–AI collaborative workflow. Because every proof certificate is independently verified in exact rational arithmetic (and Proposition 1 is formally verified in the Lean 4 kernel), the validity of the theorems does not depend on any heuristic or floating-point solver.

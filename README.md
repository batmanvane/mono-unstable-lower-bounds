# Machine-Verified Lower Bounds for Homogeneous Mono-Unstable and Mono-Monostatic Convex Polyhedra

This repository contains the complete, self-contained, **exact rational arithmetic** proof certificates and verifiers establishing two new sharp lower bounds for homogeneous (uniform-density) convex polyhedra in $\mathbb{R}^3$:

- **Theorem 1 ($F \ge 7$):** Every homogeneous, mono-unstable (and hence every homogeneous, mono-monostatic) convex polyhedron has at least **7 faces** ($F \ge 7$).
  - Certified across all **7** combinatorial types of convex hexahedra (OEIS A000944(6) = 7), covering all **2,381** symmetry classes of rooted vertex spanning trees via **62,694** exact rational $LDL^T$ Sum-of-Squares (SOS) leaves (`1.45 MB` compressed, **zero floating-point arithmetic** during verification).
- **Theorem 2 ($V \ge 8$):** Every homogeneous, mono-unstable (and hence every homogeneous, mono-monostatic) convex polyhedron has at least **8 vertices** ($V \ge 8$).
  - Directly improves the $V \ge 7$ bound of Bozóki, Domokos, Papp, and Regős (2024, `arXiv:2401.17906`), covering all **34** combinatorial types of convex 7-vertex polyhedra (OEIS A000944(7) = 34) and all **82,562** symmetry classes of rooted vertex spanning trees.

## Method Summary

1. **Spanning-Tree Reduction:** If a convex polyhedron $P \subset \mathbb{R}^3$ with centroid at the origin $G = 0$ has a single unstable equilibrium vertex $v_{\text{apex}}$ ($U = 1$), then every vertex $v_k \neq v_{\text{apex}}$ has an edge-neighbor $v_{q(k)}$ with $v_{q(k)} \cdot v_k > \|v_k\|^2$, which implies $\|v_{q(k)}\| > \|v_k\|$. Choosing one ascending edge per non-apex vertex yields a spanning tree $T$ of the 1-skeleton of $P$ rooted at $v_{\text{apex}}$.
2. **Exact Vertex-Coning Centroid Parameterization:** For any vertex $u$ of a strictly convex polyhedron $P$, triangulating all faces not containing $u$ and coning each triangle to $u$ partitions $P$ into $m$ positively oriented tetrahedra $T_1, \dots, T_m$. Hence the homogeneous centroid satisfies $G = \sum_{t=1}^m \lambda_t c(T_t) = 0$ for some $\lambda \in \Delta_{m-1}$, giving an exact vertex weight vector $w(\lambda) = \sum_{t=1}^m \lambda_t w^{(t)}$ with $w_u(\lambda) = \frac{1}{4}$ identically.
3. **Dual SOS / Gram-Matrix Refutation over $\Delta_{m-1}$:** In the $V \times V$ Gram matrix $M = X X^T \succeq 0$ of vertex coordinates, the centroid condition is $M w(\lambda) = 0$ and the ascent inequalities are $M_{k, q(k)} - M_{k, k} > 0$. A dual certificate $(a_v \ge 0, \sum a_v > 0, \nu \in \mathbb{R}^V)$ satisfying
   $$Y(w) := C(a_v) + \tfrac{1}{2}(\nu w^T + w \nu^T) \succeq 0$$
   at all corners of a sub-simplex $S \subset \Delta_{m-1}$ simultaneously refutes **every** $\lambda \in S$ by affine convexity of the PSD cone. For the hardest 8-vertex Hamiltonian spiral trees, two simultaneous vertex-coning triangulations $(u_1, u_2)$ yield a 2-multiplier certificate $Y(w_1, w_2) = C(a_v) + \text{sym}(\nu_1 w_1^T) + \text{sym}(\nu_2 w_2^T) \succeq 0$.
4. **Zero-Float Exact Rational & Lean 4 Verification:** Every certificate is rounded to exact rationals $\mathbb{Q}$ and verified via exact rational $LDL^T$ decomposition ($D_k \ge 0$). A standalone Lean 4 kernel checker (`CubeCert0.lean`, zero `sorry`, zero external dependencies) demonstrates full formal kernel verification.

## Independent Verification

```bash
# Verify F >= 7 (all 7 hexahedra, 2,381 trees, 62,694 exact rational leaves; ~5 min on 1 CPU core, ZERO floats)
python verify_f6_exact.py

# Verify V >= 8 (all 34 7-vertex polyhedra, 82,562 trees, exact rational arithmetic)
python verify_v7_exact.py

# Verify general Proposition 1 (Affine Simplex SOS Refutation over any OrderedCommRing R, 0 sorry)
lean SOSRefutation.lean

# Verify sample concrete rational LDL^T certificate in Lean 4 kernel (0 sorry)
lean CubeCert0.lean
```

## Methodology & Transparency Note

The algorithmic discovery, SDP certificate generation, and verification code were developed in a human–AI collaborative workflow. Because every proof certificate is independently verified in exact rational arithmetic (and demonstrated in the Lean 4 kernel), the validity of the theorems does not depend on any heuristic or floating-point solver.

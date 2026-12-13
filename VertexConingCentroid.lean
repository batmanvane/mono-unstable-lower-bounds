/-
  VertexConingCentroid.lean — Formal Lean 4 Kernel Proof of Lemma 2
  (Vertex-Coning Centroid Parameterization & Gram-Matrix Nullspace Identity)

  Self-contained in Lean 4 core (ZERO external dependencies, ZERO sorry, ZERO axioms beyond
  Lean core `[propext, Quot.sound]` — completely constructive!).
  Works over ANY CommRing R (in particular ℝ and ℚ).

  Given n vertices v : Fin n → Vec3 R and m tetrahedra T_t = (u, a_t, b_t, c_t) sharing a
  common cone vertex u : Fin n with volume fractions λ : Fin m → R (∑_t λ_t = 1):
    - Each tetrahedron T_t has (4-scaled) vertex weight indicator
        w_t(k) := δ(k, u) + δ(k, a_t) + δ(k, b_t) + δ(k, c_t)
      and (4-scaled) centroid 4·c(T_t) = v_u + v_{a_t} + v_{b_t} + v_{c_t}.
    - The combined vertex weight vector is
        w(λ, k) := ∑_t λ_t · w_t(k).

  What is formally proved in the Lean 4 kernel:
    1. `tet_weight_sum`:
       For every tetrahedron t, ∑_k w_t(k) = 4.
    2. `tet_centroid_eq_weighted_sum`:
       For every tetrahedron t, ∑_k w_t(k) · v_k = v_u + v_{a_t} + v_{b_t} + v_{c_t}.
    3. `coning_centroid_eq_weighted_sum`:
       For any volume fractions λ : Fin m → R,
         ∑_k w(λ, k) · v_k = ∑_t λ_t · (v_u + v_{a_t} + v_{b_t} + v_{c_t}).
    4. `cone_vertex_weight_eq_sum_lambda`:
       If u ∉ {a_t, b_t, c_t} for all t, then w(λ, u) = ∑_t λ_t identically
       (hence after dividing by 4, w_u(λ) = 1/4 identically on the simplex Δ_{m-1}!).
    5. `weights_sum_eq_four_mul_sum_lambda`:
       ∑_k w(λ, k) = 4 · ∑_t λ_t.
    6. `gram_null_of_centroid_zero`:
       If ∑_k w_k · v_k = 0 in R³, then the Gram matrix M_{i,j} = ⟨v_i, v_j⟩ satisfies
         ∑_j M_{i,j} · w_j = 0  for every i : Fin n.
-/

namespace MonoUnstableCentroid

/-- Minimal commutative ring (zero external dependencies). -/
class CommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  add_comm : ∀ a b : R, add a b = add b a
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_comm : ∀ a b : R, mul a b = mul b a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

section Algebra

variable {R : Type} [CommRing R]

local infixl:65 " +ᵣ " => CommRing.add
local infixl:70 " *ᵣ " => CommRing.mul
local prefix:75 "-ᵣ" => CommRing.neg
local notation "zR" => CommRing.zero
local notation "oR" => CommRing.one

private theorem add_zero (a : R) : a +ᵣ zR = a := by
  rw [CommRing.add_comm, CommRing.zero_add]

private theorem add_left_cancel {a b c : R} (h : c +ᵣ a = c +ᵣ b) : a = b := by
  have h1 := congrArg (fun x => (-ᵣ c) +ᵣ x) h
  dsimp only at h1
  rw [← CommRing.add_assoc, ← CommRing.add_assoc,
      CommRing.add_left_neg, CommRing.zero_add, CommRing.zero_add] at h1
  exact h1

private theorem mul_zero (a : R) : a *ᵣ zR = zR := by
  have h : a *ᵣ zR +ᵣ a *ᵣ zR = a *ᵣ zR +ᵣ zR := by
    rw [← CommRing.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

private theorem zero_mul (a : R) : zR *ᵣ a = zR := by
  rw [CommRing.mul_comm, mul_zero]

private theorem mul_one (a : R) : a *ᵣ oR = a := by
  rw [CommRing.mul_comm, CommRing.one_mul]

private theorem right_distrib (a b c : R) : (a +ᵣ b) *ᵣ c = a *ᵣ c +ᵣ b *ᵣ c := by
  rw [CommRing.mul_comm, CommRing.left_distrib, CommRing.mul_comm c a, CommRing.mul_comm c b]

/-- Finite sum over `Fin n`. -/
def finSum : {n : Nat} → (Fin n → R) → R
  | 0, _ => zR
  | _ + 1, f => finSum (fun i => f i.castSucc) +ᵣ f (Fin.last _)

private theorem finSum_zero : ∀ {n : Nat}, finSum (fun _ : Fin n => (zR : R)) = zR
  | 0 => rfl
  | n + 1 => by
    unfold finSum
    rw [@finSum_zero n, add_zero]

private theorem finSum_congr : ∀ {n : Nat} {f g : Fin n → R},
    (∀ i, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    unfold finSum
    rw [finSum_congr (fun i => h i.castSucc), h (Fin.last _)]

private theorem finSum_add : ∀ {n : Nat} (f g : Fin n → R),
    finSum (fun i => f i +ᵣ g i) = finSum f +ᵣ finSum g
  | 0, _, _ => (add_zero zR).symm
  | _ + 1, f, g => by
    unfold finSum
    rw [finSum_add]
    have swap4 : ∀ a b c d : R, (a +ᵣ b) +ᵣ (c +ᵣ d) = (a +ᵣ c) +ᵣ (b +ᵣ d) := by
      intro a b c d
      rw [CommRing.add_assoc a b (c +ᵣ d), ← CommRing.add_assoc b c d,
          CommRing.add_comm b c, CommRing.add_assoc c b d, ← CommRing.add_assoc a c (b +ᵣ d)]
    exact swap4 _ _ _ _

private theorem finSum_mul_left : ∀ {n : Nat} (c : R) (f : Fin n → R),
    finSum (fun i => c *ᵣ f i) = c *ᵣ finSum f
  | 0, c, _ => (mul_zero c).symm
  | _ + 1, c, f => by
    unfold finSum
    rw [finSum_mul_left c, ← CommRing.left_distrib]

private theorem finSum_mul_right : ∀ {n : Nat} (f : Fin n → R) (c : R),
    finSum (fun i => f i *ᵣ c) = finSum f *ᵣ c
  | 0, _, c => (zero_mul c).symm
  | _ + 1, f, c => by
    unfold finSum
    rw [finSum_mul_right _ c, ← right_distrib]

private theorem finSum_comm : ∀ {m n : Nat} (f : Fin m → Fin n → R),
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j))
  | 0, _, _ => by
    change (zR : R) = finSum (fun _ => (zR : R))
    exact finSum_zero.symm
  | m + 1, _, f => by
    change finSum (fun i : Fin m => finSum (fun j => f i.castSucc j)) +ᵣ
      finSum (fun j => f (Fin.last m) j) =
      finSum (fun j => finSum (fun i : Fin m => f i.castSucc j) +ᵣ f (Fin.last m) j)
    rw [finSum_comm (fun i j => f i.castSucc j), ← finSum_add]

/-- Kronecker delta on `Fin n`. -/
def kron {n : Nat} (k j : Fin n) : R :=
  if k = j then oR else zR

private theorem finSum_kron_mul : ∀ {n : Nat} (j : Fin n) (f : Fin n → R),
    finSum (fun k => kron k j *ᵣ f k) = f j
  | 0, j, _ => Fin.elim0 j
  | n + 1, j, f => by
    unfold finSum
    by_cases hlast : j = Fin.last n
    · subst hlast
      have h0 : finSum (fun i : Fin n => kron i.castSucc (Fin.last n) *ᵣ f i.castSucc) = zR := by
        rw [finSum_congr (g := fun _ : Fin n => (zR : R)) (fun i => by
          have hne : i.castSucc ≠ Fin.last n := by
            intro heq
            have hv := congrArg Fin.val heq
            dsimp [Fin.castSucc, Fin.last] at hv
            have := i.isLt
            omega
          simp [kron, hne, zero_mul])]
        exact finSum_zero
      dsimp only
      rw [h0, CommRing.zero_add]
      simp [kron, CommRing.one_mul]
    · have hjlt : j.val < n := by
        have hne : j.val ≠ n := fun hv => hlast (Fin.ext hv)
        have := j.isLt
        omega
      let j' : Fin n := ⟨j.val, hjlt⟩
      have hj_eq : j'.castSucc = j := Fin.ext rfl
      have hlast_zero : kron (Fin.last n) j *ᵣ f (Fin.last n) = zR := by
        have hne : Fin.last n ≠ j := fun heq => hlast heq.symm
        simp [kron, hne, zero_mul]
      dsimp only
      rw [hlast_zero, add_zero]
      have hcongr : finSum (fun i : Fin n => kron i.castSucc j *ᵣ f i.castSucc) =
          finSum (fun i : Fin n => kron i j' *ᵣ f i.castSucc) := by
        apply finSum_congr
        intro i
        have hiff : i.castSucc = j ↔ i = j' := by
          constructor
          · intro h
            have hv := congrArg Fin.val h
            dsimp [Fin.castSucc, j'] at hv
            exact Fin.ext hv
          · intro h; subst h; exact hj_eq
        by_cases hi : i = j'
        · have hi2 : i.castSucc = j := hiff.mpr hi
          simp [kron, hi, hi2, hj_eq]
        · have hi2 : i.castSucc ≠ j := fun h => hi (hiff.mp h)
          simp [kron, hi, hi2]
      rw [hcongr, finSum_kron_mul j' (fun i => f i.castSucc), hj_eq]

private theorem finSum_kron {n : Nat} (j : Fin n) :
    finSum (fun k => kron k j) = (oR : R) := by
  have h := finSum_kron_mul j (fun _ => (oR : R))
  rw [finSum_congr (fun k => mul_one (kron k j))] at h
  exact h

/-- 3D vector over R. -/
structure Vec3 (R : Type) where
  x : R
  y : R
  z : R

def vecZero : Vec3 R := ⟨zR, zR, zR⟩
def vecAdd (a b : Vec3 R) : Vec3 R := ⟨a.x +ᵣ b.x, a.y +ᵣ b.y, a.z +ᵣ b.z⟩
def vecSmul (c : R) (a : Vec3 R) : Vec3 R := ⟨c *ᵣ a.x, c *ᵣ a.y, c *ᵣ a.z⟩
def dot3 (a b : Vec3 R) : R := (a.x *ᵣ b.x +ᵣ a.y *ᵣ b.y) +ᵣ a.z *ᵣ b.z

/-- Componentwise finite sum of 3D vectors. -/
def finSumVec {n : Nat} (f : Fin n → Vec3 R) : Vec3 R :=
  ⟨finSum (fun i => (f i).x), finSum (fun i => (f i).y), finSum (fun i => (f i).z)⟩

/-- A tetrahedron in a vertex-coning triangulation from cone vertex `u`. -/
structure ConeTet (n : Nat) (u : Fin n) where
  a : Fin n
  b : Fin n
  c : Fin n

/-- 4-scaled vertex weight indicator of a cone tetrahedron (u, a, b, c). -/
def tetWeight {n : Nat} {u : Fin n} (T : ConeTet n u) (k : Fin n) : R :=
  ((kron k u +ᵣ kron k T.a) +ᵣ kron k T.b) +ᵣ kron k T.c

/-- 4-scaled centroid of a cone tetrahedron: v_u + v_a + v_b + v_c. -/
def tetCentroid4 {n : Nat} {u : Fin n} (v : Fin n → Vec3 R) (T : ConeTet n u) : Vec3 R :=
  vecAdd (vecAdd (vecAdd (v u) (v T.a)) (v T.b)) (v T.c)

/-- Combined 4-scaled vertex weight vector w(λ, k) = ∑_t λ_t · tetWeight(T_t, k). -/
def coningWeight {n m : Nat} {u : Fin n} (T : Fin m → ConeTet n u)
    (lam : Fin m → R) (k : Fin n) : R :=
  finSum (fun t => lam t *ᵣ tetWeight (T t) k)

/-- Lemma 2a: Every tetrahedron's 4-scaled vertex weights sum to 4 = 1+1+1+1. -/
theorem tet_weight_sum {n : Nat} {u : Fin n} (T : ConeTet n u) :
    finSum (fun k => tetWeight (R := R) T k) = ((oR +ᵣ oR) +ᵣ oR) +ᵣ oR := by
  unfold tetWeight
  rw [finSum_add, finSum_add, finSum_add,
      finSum_kron, finSum_kron, finSum_kron, finSum_kron]

private theorem vec3_ext {a b : Vec3 R}
    (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a; cases b
  dsimp only at hx hy hz
  rw [hx, hy, hz]

/-- Lemma 2b: Every tetrahedron's weighted vertex sum equals its 4-scaled centroid. -/
theorem tet_centroid_eq_weighted_sum {n : Nat} {u : Fin n}
    (v : Fin n → Vec3 R) (T : ConeTet n u) :
    finSumVec (fun k => vecSmul (tetWeight T k) (v k)) = tetCentroid4 v T := by
  have coord (proj : Vec3 R → R) :
      finSum (fun k => (((kron k u +ᵣ kron k T.a) +ᵣ kron k T.b) +ᵣ kron k T.c) *ᵣ proj (v k)) =
      ((proj (v u) +ᵣ proj (v T.a)) +ᵣ proj (v T.b)) +ᵣ proj (v T.c) := by
    rw [finSum_congr (fun k => by rw [right_distrib, right_distrib, right_distrib])]
    rw [finSum_add, finSum_add, finSum_add,
        finSum_kron_mul, finSum_kron_mul, finSum_kron_mul, finSum_kron_mul]
  exact vec3_ext (coord Vec3.x) (coord Vec3.y) (coord Vec3.z)

/-- Lemma 2c (Exact Vertex-Coning Centroid Parameterization):
    The vertex-weighted sum ∑_k w(λ, k) · v_k equals the volume-weighted sum of
    tetrahedral centroids ∑_t λ_t · (4 · c(T_t)). -/
theorem coning_centroid_eq_weighted_sum {n m : Nat} {u : Fin n}
    (v : Fin n → Vec3 R) (T : Fin m → ConeTet n u) (lam : Fin m → R) :
    finSumVec (fun k => vecSmul (coningWeight T lam k) (v k)) =
      finSumVec (fun t => vecSmul (lam t) (tetCentroid4 v (T t))) := by
  have coord (proj : Vec3 R → R)
      (hproj : ∀ t, finSum (fun k => tetWeight (T t) k *ᵣ proj (v k)) = proj (tetCentroid4 v (T t))) :
      finSum (fun k => coningWeight T lam k *ᵣ proj (v k)) =
      finSum (fun t => lam t *ᵣ proj (tetCentroid4 v (T t))) := by
    unfold coningWeight
    rw [finSum_congr (fun k => (finSum_mul_right _ _).symm)]
    rw [finSum_comm]
    apply finSum_congr
    intro t
    rw [finSum_congr (fun k => CommRing.mul_assoc (lam t) (tetWeight (T t) k) (proj (v k)))]
    rw [finSum_mul_left, hproj t]
  exact vec3_ext
    (coord Vec3.x (fun t => congrArg Vec3.x (tet_centroid_eq_weighted_sum v (T t))))
    (coord Vec3.y (fun t => congrArg Vec3.y (tet_centroid_eq_weighted_sum v (T t))))
    (coord Vec3.z (fun t => congrArg Vec3.z (tet_centroid_eq_weighted_sum v (T t))))

/-- Lemma 2d (Constant Cone-Vertex Weight):
    If no base triangle (a_t, b_t, c_t) contains the cone vertex u, then
    w(λ, u) = ∑_t λ_t identically (i.e. w_u(λ) = 1/4 on the unit simplex Δ_{m-1}). -/
theorem cone_vertex_weight_eq_sum_lambda {n m : Nat} {u : Fin n}
    (T : Fin m → ConeTet n u) (lam : Fin m → R)
    (hdisj : ∀ t : Fin m, u ≠ (T t).a ∧ u ≠ (T t).b ∧ u ≠ (T t).c) :
    coningWeight T lam u = finSum lam := by
  unfold coningWeight
  apply finSum_congr
  intro t
  have ⟨ha, hb, hc⟩ := hdisj t
  have htw : tetWeight (R := R) (T t) u = oR := by
    unfold tetWeight kron
    simp [ha, hb, hc, add_zero]
  rw [htw, mul_one]

/-- Lemma 2e: Total weight ∑_k w(λ, k) = 4 · ∑_t λ_t. -/
theorem weights_sum_eq_four_mul_sum_lambda {n m : Nat} {u : Fin n}
    (T : Fin m → ConeTet n u) (lam : Fin m → R) :
    finSum (fun k => coningWeight T lam k) = (((oR +ᵣ oR) +ᵣ oR) +ᵣ oR) *ᵣ finSum lam := by
  unfold coningWeight
  rw [finSum_comm]
  rw [finSum_congr (fun t => by rw [finSum_mul_left, tet_weight_sum, CommRing.mul_comm])]
  rw [finSum_mul_left]

/-- Lemma 2f (Centroid Zero ⇒ Gram-Matrix Nullspace):
    If ∑_k w_k · v_k = 0 in R³, then the Gram matrix M_{i,j} = ⟨v_i, v_j⟩ satisfies
    ∑_j M_{i,j} · w_j = 0 for every vertex i : Fin n. -/
theorem gram_null_of_centroid_zero {n : Nat}
    (v : Fin n → Vec3 R) (w : Fin n → R)
    (hzero : finSumVec (fun k => vecSmul (w k) (v k)) = vecZero)
    (i : Fin n) :
    finSum (fun j => dot3 (v i) (v j) *ᵣ w j) = zR := by
  have hx : finSum (fun j => w j *ᵣ (v j).x) = zR := congrArg Vec3.x hzero
  have hy : finSum (fun j => w j *ᵣ (v j).y) = zR := congrArg Vec3.y hzero
  have hz : finSum (fun j => w j *ᵣ (v j).z) = zR := congrArg Vec3.z hzero
  unfold dot3
  rw [finSum_congr (fun j => by rw [right_distrib, right_distrib])]
  rw [finSum_add, finSum_add]
  have term (c : R) (f : Fin n → R) (hf : finSum (fun j => w j *ᵣ f j) = zR) :
      finSum (fun j => (c *ᵣ f j) *ᵣ w j) = zR := by
    rw [finSum_congr (fun j => by
          rw [CommRing.mul_assoc, CommRing.mul_comm (f j) (w j)])]
    rw [finSum_mul_left, hf, mul_zero]
  rw [term (v i).x (fun j => (v j).x) hx,
      term (v i).y (fun j => (v j).y) hy,
      term (v i).z (fun j => (v j).z) hz,
      add_zero, add_zero]

end Algebra

end MonoUnstableCentroid

#print axioms MonoUnstableCentroid.tet_weight_sum
#print axioms MonoUnstableCentroid.tet_centroid_eq_weighted_sum
#print axioms MonoUnstableCentroid.coning_centroid_eq_weighted_sum
#print axioms MonoUnstableCentroid.cone_vertex_weight_eq_sum_lambda
#print axioms MonoUnstableCentroid.weights_sum_eq_four_mul_sum_lambda
#print axioms MonoUnstableCentroid.gram_null_of_centroid_zero

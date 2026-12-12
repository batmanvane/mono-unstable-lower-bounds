/-!
  Formal Lean 4 Proof of Proposition 1 (Affine Simplex SOS Refutation & 2-Triangulation Extension)
  for Homogeneous Mono-Unstable / Mono-Monostatic Convex Polyhedra.

  Proved over an arbitrary `OrderedCommRing R` (in particular R = ℝ and R = ℚ),
  with ZERO external dependencies (Lean 4 core only) and ZERO `sorry`.
-/

namespace MonoUnstableSOS

/-- Minimal ordered commutative ring interface (satisfied by ℝ, ℚ, ℤ). -/
class OrderedCommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  lt_of_le_of_lt : ∀ {a b c}, le a b → lt b c → lt a c
  lt_irrefl : ∀ a, ¬ lt a a
  add_le_add : ∀ {a b c d}, le a b → le c d → le (add a c) (add b d)
  add_lt_add_of_le_of_lt : ∀ {a b c d}, le a b → lt c d → lt (add a c) (add b d)
  mul_nonneg : ∀ {a b}, le zero a → le zero b → le zero (mul a b)
  mul_pos : ∀ {a b}, lt zero a → lt zero b → lt zero (mul a b)
  sq_nonneg : ∀ a, le zero (mul a a)
  neg_pos_of_lt : ∀ {a b}, lt a b → lt zero (add b (neg a))
  lt_of_le_and_ne : ∀ {a b}, le a b → a ≠ b → lt a b
  le_of_lt : ∀ {a b}, lt a b → le a b

section Algebra
variable {R : Type} [OrderedCommRing R]

local notation "𝟎" => OrderedCommRing.zero (R := R)
local notation "𝟏" => OrderedCommRing.one (R := R)
local infixl:65 " +ᵣ " => OrderedCommRing.add
local prefix:75 "⊖" => OrderedCommRing.neg
local infixl:70 " *ᵣ " => OrderedCommRing.mul
local infix:50 " ≤ᵣ " => OrderedCommRing.le
local infix:50 " <ᵣ " => OrderedCommRing.lt

theorem add_zero (a : R) : a +ᵣ 𝟎 = a := by
  rw [OrderedCommRing.add_comm, OrderedCommRing.zero_add]

theorem right_distrib (a b c : R) : (a +ᵣ b) *ᵣ c = (a *ᵣ c) +ᵣ (b *ᵣ c) := by
  rw [OrderedCommRing.mul_comm, OrderedCommRing.left_distrib,
      OrderedCommRing.mul_comm c a, OrderedCommRing.mul_comm c b]

theorem mul_zero (a : R) : a *ᵣ 𝟎 = 𝟎 := by
  have h1 : (a *ᵣ 𝟎) +ᵣ (a *ᵣ 𝟎) = a *ᵣ 𝟎 := by
    rw [← OrderedCommRing.left_distrib, OrderedCommRing.zero_add]
  have h2 : ((a *ᵣ 𝟎) +ᵣ (a *ᵣ 𝟎)) +ᵣ (⊖(a *ᵣ 𝟎)) = (a *ᵣ 𝟎) +ᵣ (⊖(a *ᵣ 𝟎)) := congrArg (· +ᵣ ⊖(a *ᵣ 𝟎)) h1
  rw [OrderedCommRing.add_assoc, OrderedCommRing.add_neg, add_zero] at h2
  exact h2

theorem zero_mul (a : R) : 𝟎 *ᵣ a = 𝟎 := by
  rw [OrderedCommRing.mul_comm, mul_zero]

theorem neg_mul (a b : R) : (⊖a) *ᵣ b = ⊖(a *ᵣ b) := by
  have h1 : (a *ᵣ b) +ᵣ ((⊖a) *ᵣ b) = 𝟎 := by
    rw [← right_distrib, OrderedCommRing.add_neg, zero_mul]
  have h2 : (⊖(a *ᵣ b)) +ᵣ ((a *ᵣ b) +ᵣ ((⊖a) *ᵣ b)) = (⊖(a *ᵣ b)) +ᵣ 𝟎 := congrArg (⊖(a *ᵣ b) +ᵣ ·) h1
  rw [← OrderedCommRing.add_assoc, OrderedCommRing.add_comm (⊖(a *ᵣ b)) (a *ᵣ b),
      OrderedCommRing.add_neg, OrderedCommRing.zero_add, add_zero] at h2
  exact h2

theorem mul_neg (a b : R) : a *ᵣ (⊖b) = ⊖(a *ᵣ b) := by
  rw [OrderedCommRing.mul_comm, neg_mul, OrderedCommRing.mul_comm]

theorem neg_add (a b : R) : ⊖(a +ᵣ b) = (⊖a) +ᵣ (⊖b) := by
  have h1 : (a +ᵣ b) +ᵣ ((⊖a) +ᵣ (⊖b)) = 𝟎 := by
    calc (a +ᵣ b) +ᵣ ((⊖a) +ᵣ (⊖b))
      _ = (a +ᵣ (⊖a)) +ᵣ (b +ᵣ (⊖b)) := by
          rw [OrderedCommRing.add_assoc, ← OrderedCommRing.add_assoc b (⊖a) (⊖b),
              OrderedCommRing.add_comm b (⊖a), OrderedCommRing.add_assoc (⊖a) b (⊖b),
              ← OrderedCommRing.add_assoc]
      _ = 𝟎 +ᵣ 𝟎 := by rw [OrderedCommRing.add_neg, OrderedCommRing.add_neg]
      _ = 𝟎 := OrderedCommRing.zero_add 𝟎
  have h2 : (⊖(a +ᵣ b)) +ᵣ ((a +ᵣ b) +ᵣ ((⊖a) +ᵣ (⊖b))) = (⊖(a +ᵣ b)) +ᵣ 𝟎 :=
    congrArg (⊖(a +ᵣ b) +ᵣ ·) h1
  rw [← OrderedCommRing.add_assoc, OrderedCommRing.add_comm (⊖(a +ᵣ b)) (a +ᵣ b),
      OrderedCommRing.add_neg, OrderedCommRing.zero_add, add_zero] at h2
  exact h2.symm

theorem neg_zero : (⊖(𝟎 : R)) = 𝟎 := by
  have h := OrderedCommRing.add_neg (𝟎 : R)
  rw [OrderedCommRing.zero_add] at h
  exact h

theorem not_le_and_lt_zero {x : R} (hle : 𝟎 ≤ᵣ x) (hlt : 𝟎 <ᵣ ⊖x) : False := by
  have h1 : 𝟎 +ᵣ 𝟎 <ᵣ x +ᵣ (⊖x) := OrderedCommRing.add_lt_add_of_le_of_lt hle hlt
  rw [OrderedCommRing.zero_add, OrderedCommRing.add_neg] at h1
  exact OrderedCommRing.lt_irrefl 𝟎 h1

/-- Finite sum over `Fin n`. -/
def sumFin : (n : Nat) → (Fin n → R) → R
  | 0, _ => 𝟎
  | n + 1, f => sumFin n (fun i => f i.castSucc) +ᵣ f (Fin.last n)

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => (𝟎 : R)) = 𝟎 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih, OrderedCommRing.zero_add]

theorem sumFin_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFin_add {n : Nat} (f g : Fin n → R) :
    sumFin n (fun i => f i +ᵣ g i) = sumFin n f +ᵣ sumFin n g := by
  induction n with
  | zero =>
    simp only [sumFin]
    rw [OrderedCommRing.zero_add]
  | succ n ih =>
    simp only [sumFin]
    rw [ih]
    -- (A + B) + (c + d) = (A + c) + (B + d)
    rw [OrderedCommRing.add_assoc, ← OrderedCommRing.add_assoc (sumFin n (fun i => g i.castSucc)),
        OrderedCommRing.add_comm (sumFin n (fun i => g i.castSucc)) (f (Fin.last n)),
        OrderedCommRing.add_assoc (f (Fin.last n)), ← OrderedCommRing.add_assoc]

theorem sumFin_neg {n : Nat} (f : Fin n → R) :
    sumFin n (fun i => ⊖(f i)) = ⊖(sumFin n f) := by
  induction n with
  | zero =>
    simp only [sumFin]
    exact neg_zero.symm
  | succ n ih =>
    simp only [sumFin]
    rw [ih, neg_add]

theorem sumFin_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    c *ᵣ sumFin n f = sumFin n (fun i => c *ᵣ f i) := by
  induction n with
  | zero =>
    simp only [sumFin]
    exact mul_zero c
  | succ n ih =>
    simp only [sumFin]
    rw [OrderedCommRing.left_distrib, ih]

theorem sumFin_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    sumFin n f *ᵣ c = sumFin n (fun i => f i *ᵣ c) := by
  rw [OrderedCommRing.mul_comm, sumFin_mul_left]
  exact sumFin_congr (fun i => OrderedCommRing.mul_comm c (f i))

theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → R) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    exact (sumFin_zero n).symm
  | succ m ih =>
    simp only [sumFin]
    rw [ih, ← sumFin_add]

theorem sumFin_nonneg {n : Nat} {f : Fin n → R} (h : ∀ i, 𝟎 ≤ᵣ f i) :
    𝟎 ≤ᵣ sumFin n f := by
  induction n with
  | zero => exact OrderedCommRing.le_refl 𝟎
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    have h3 := OrderedCommRing.add_le_add h1 h2
    rw [OrderedCommRing.zero_add] at h3
    exact h3

/-- If `a i ≥ 0`, `∑ a i > 0`, and `m i > 0` for all `i`, then `∑ a i * m i > 0`. -/
theorem sumFin_weighted_pos {n : Nat} {a m : Fin n → R}
    (ha : ∀ i, 𝟎 ≤ᵣ a i) (hsum : 𝟎 <ᵣ sumFin n a) (hm : ∀ i, 𝟎 <ᵣ m i) :
    𝟎 <ᵣ sumFin n (fun i => a i *ᵣ m i) := by
  induction n with
  | zero =>
    simp only [sumFin] at hsum
    exact False.elim (OrderedCommRing.lt_irrefl 𝟎 hsum)
  | succ n ih =>
    simp only [sumFin] at hsum ⊢
    by_cases hlast : a (Fin.last n) = 𝟎
    · rw [hlast, add_zero] at hsum
      have h1 := ih (fun i => ha i.castSucc) hsum (fun i => hm i.castSucc)
      rw [hlast, zero_mul, add_zero]
      exact h1
    · have ha_pos : 𝟎 <ᵣ a (Fin.last n) :=
        OrderedCommRing.lt_of_le_and_ne (ha (Fin.last n)) (Ne.symm hlast)
      have hterm_pos : 𝟎 <ᵣ a (Fin.last n) *ᵣ m (Fin.last n) :=
        OrderedCommRing.mul_pos ha_pos (hm (Fin.last n))
      have hrest_nonneg : 𝟎 ≤ᵣ sumFin n (fun i => a i.castSucc *ᵣ m i.castSucc) :=
        sumFin_nonneg (fun i =>
          OrderedCommRing.mul_nonneg (ha i.castSucc) (OrderedCommRing.le_of_lt (hm i.castSucc)))
      have htot := OrderedCommRing.add_lt_add_of_le_of_lt hrest_nonneg hterm_pos
      rw [OrderedCommRing.zero_add] at htot
      exact htot

/-- 3D vector over `R` and its Euclidean inner product. -/
structure Vec3 (R : Type) where
  x : R
  y : R
  z : R

def Vec3.dot (u v : Vec3 R) : R :=
  (u.x *ᵣ v.x) +ᵣ (u.y *ᵣ v.y) +ᵣ (u.z *ᵣ v.z)

theorem Vec3.dot_comm (u v : Vec3 R) : u.dot v = v.dot u := by
  simp only [Vec3.dot]
  rw [OrderedCommRing.mul_comm u.x v.x, OrderedCommRing.mul_comm u.y v.y,
      OrderedCommRing.mul_comm u.z v.z]

/-- Key quadratic-form identity for a single rank-1 term:
    `∑_i ∑_j L_i * L_j * (v_i · v_j) = (∑_i L_i v_i.x)^2 + (∑_i L_i v_i.y)^2 + (∑_i L_i v_i.z)^2 ≥ 0`. -/
theorem gram_rank1_nonneg {V : Nat} (L : Fin V → R) (v : Fin V → Vec3 R) :
    𝟎 ≤ᵣ sumFin V (fun i => sumFin V (fun j => (L i *ᵣ L j) *ᵣ (v i).dot (v j))) := by
  have expand_coord : ∀ (c : Fin V → R),
      sumFin V (fun i => sumFin V (fun j => (L i *ᵣ L j) *ᵣ (c i *ᵣ c j))) =
      (sumFin V (fun i => L i *ᵣ c i)) *ᵣ (sumFin V (fun j => L j *ᵣ c j)) := by
    intro c
    rw [sumFin_mul_right]
    apply sumFin_congr; intro i
    rw [sumFin_mul_left]
    apply sumFin_congr; intro j
    -- (L i * L j) * (c i * c j) = (L i * c i) * (L j * c j)
    rw [OrderedCommRing.mul_assoc, OrderedCommRing.mul_assoc,
        ← OrderedCommRing.mul_assoc (L j) (c i) (c j),
        OrderedCommRing.mul_comm (L j) (c i),
        OrderedCommRing.mul_assoc (c i) (L j) (c j),
        ← OrderedCommRing.mul_assoc (L i) (c i)]
  have hsplit :
      sumFin V (fun i => sumFin V (fun j => (L i *ᵣ L j) *ᵣ (v i).dot (v j))) =
      (sumFin V (fun i => sumFin V (fun j => (L i *ᵣ L j) *ᵣ ((v i).x *ᵣ (v j).x))) +ᵣ
       sumFin V (fun i => sumFin V (fun j => (L i *ᵣ L j) *ᵣ ((v i).y *ᵣ (v j).y)))) +ᵣ
       sumFin V (fun i => sumFin V (fun j => (L i *ᵣ L j) *ᵣ ((v i).z *ᵣ (v j).z))) := by
    simp only [Vec3.dot]
    have h1 : ∀ i,
        sumFin V (fun j => (L i *ᵣ L j) *ᵣ (((v i).x *ᵣ (v j).x) +ᵣ ((v i).y *ᵣ (v j).y) +ᵣ ((v i).z *ᵣ (v j).z))) =
        (sumFin V (fun j => (L i *ᵣ L j) *ᵣ ((v i).x *ᵣ (v j).x)) +ᵣ
         sumFin V (fun j => (L i *ᵣ L j) *ᵣ ((v i).y *ᵣ (v j).y))) +ᵣ
         sumFin V (fun j => (L i *ᵣ L j) *ᵣ ((v i).z *ᵣ (v j).z)) := by
      intro i
      rw [← sumFin_add, ← sumFin_add]
      apply sumFin_congr; intro j
      rw [OrderedCommRing.left_distrib, OrderedCommRing.left_distrib]
    rw [sumFin_congr h1, sumFin_add, sumFin_add]
  rw [hsplit, expand_coord (fun i => (v i).x), expand_coord (fun i => (v i).y),
      expand_coord (fun i => (v i).z)]
  have hx := OrderedCommRing.sq_nonneg (sumFin V (fun i => L i *ᵣ (v i).x))
  have hy := OrderedCommRing.sq_nonneg (sumFin V (fun i => L i *ᵣ (v i).y))
  have hz := OrderedCommRing.sq_nonneg (sumFin V (fun i => L i *ᵣ (v i).z))
  have hxy := OrderedCommRing.add_le_add hx hy
  rw [OrderedCommRing.zero_add] at hxy
  have hxyz := OrderedCommRing.add_le_add hxy hz
  rw [OrderedCommRing.zero_add] at hxyz
  exact hxyz

/-- **Lemma 1 (Exact LDL^T PSD ⇒ Non-negative Gram Trace):**
    If `Y_{ij} = ∑_m D_m * L_{im} * L_{jm}` with `D_m ≥ 0`, then `∑_{i,j} Y_{ij} (v_i · v_j) ≥ 0`. -/
theorem ldlt_gram_nonneg {V : Nat} (Y L : Fin V → Fin V → R) (D : Fin V → R) (v : Fin V → Vec3 R)
    (hD : ∀ m, 𝟎 ≤ᵣ D m)
    (hY : ∀ i j, Y i j = sumFin V (fun m => D m *ᵣ (L i m *ᵣ L j m))) :
    𝟎 ≤ᵣ sumFin V (fun i => sumFin V (fun j => Y i j *ᵣ (v i).dot (v j))) := by
  have hrew :
      sumFin V (fun i => sumFin V (fun j => Y i j *ᵣ (v i).dot (v j))) =
      sumFin V (fun m => D m *ᵣ sumFin V (fun i => sumFin V (fun j => (L i m *ᵣ L j m) *ᵣ (v i).dot (v j)))) := by
    have hstep1 : ∀ i,
        sumFin V (fun j => Y i j *ᵣ (v i).dot (v j)) =
        sumFin V (fun m => sumFin V (fun j => (D m *ᵣ (L i m *ᵣ L j m)) *ᵣ (v i).dot (v j))) := by
      intro i
      rw [sumFin_swap]
      apply sumFin_congr; intro j
      rw [hY i j, sumFin_mul_right]
    rw [sumFin_congr hstep1, sumFin_swap]
    apply sumFin_congr; intro m
    rw [sumFin_mul_left]
    apply sumFin_congr; intro i
    rw [sumFin_mul_left]
    apply sumFin_congr; intro j
    rw [OrderedCommRing.mul_assoc]
  rw [hrew]
  exact sumFin_nonneg (fun m => OrderedCommRing.mul_nonneg (hD m) (gram_rank1_nonneg (fun i => L i m) v))

/-- **Lemma 2 (Centroid Orthogonality):**
    If `∑_j w_j v_j = 0` componentwise, then `∑_{i,j} (ν_i w_j + w_i ν_j) (v_i · v_j) = 0`. -/
theorem centroid_sym_zero {V : Nat} (w nu : Fin V → R) (v : Fin V → Vec3 R)
    (hx : sumFin V (fun j => w j *ᵣ (v j).x) = 𝟎)
    (hy : sumFin V (fun j => w j *ᵣ (v j).y) = 𝟎)
    (hz : sumFin V (fun j => w j *ᵣ (v j).z) = 𝟎) :
    sumFin V (fun i => sumFin V (fun j => ((nu i *ᵣ w j) +ᵣ (w i *ᵣ nu j)) *ᵣ (v i).dot (v j))) = 𝟎 := by
  have half_zero : ∀ (a b : Fin V → R),
      sumFin V (fun j => b j *ᵣ (v j).x) = 𝟎 →
      sumFin V (fun j => b j *ᵣ (v j).y) = 𝟎 →
      sumFin V (fun j => b j *ᵣ (v j).z) = 𝟎 →
      sumFin V (fun i => sumFin V (fun j => (a i *ᵣ b j) *ᵣ (v i).dot (v j))) = 𝟎 := by
    intro a b hbx hby hbz
    have hrow : ∀ i, sumFin V (fun j => (a i *ᵣ b j) *ᵣ (v i).dot (v j)) = 𝟎 := by
      intro i
      have hcoord : ∀ (c : Fin V → R) (u : R),
          sumFin V (fun j => b j *ᵣ c j) = 𝟎 →
          sumFin V (fun j => (a i *ᵣ b j) *ᵣ (u *ᵣ c j)) = 𝟎 := by
        intro c u hbc
        have heq : sumFin V (fun j => (a i *ᵣ b j) *ᵣ (u *ᵣ c j)) =
                   (a i *ᵣ u) *ᵣ sumFin V (fun j => b j *ᵣ c j) := by
          rw [sumFin_mul_left]
          apply sumFin_congr; intro j
          rw [OrderedCommRing.mul_assoc, OrderedCommRing.mul_assoc,
              ← OrderedCommRing.mul_assoc (b j) u (c j),
              OrderedCommRing.mul_comm (b j) u,
              OrderedCommRing.mul_assoc u (b j) (c j),
              ← OrderedCommRing.mul_assoc (a i) u]
        rw [heq, hbc, mul_zero]
      simp only [Vec3.dot]
      have h1 :
          sumFin V (fun j => (a i *ᵣ b j) *ᵣ (((v i).x *ᵣ (v j).x) +ᵣ ((v i).y *ᵣ (v j).y) +ᵣ ((v i).z *ᵣ (v j).z))) =
          (sumFin V (fun j => (a i *ᵣ b j) *ᵣ ((v i).x *ᵣ (v j).x)) +ᵣ
           sumFin V (fun j => (a i *ᵣ b j) *ᵣ ((v i).y *ᵣ (v j).y))) +ᵣ
           sumFin V (fun j => (a i *ᵣ b j) *ᵣ ((v i).z *ᵣ (v j).z)) := by
        rw [← sumFin_add, ← sumFin_add]
        apply sumFin_congr; intro j
        rw [OrderedCommRing.left_distrib, OrderedCommRing.left_distrib]
      rw [h1, hcoord (fun j => (v j).x) (v i).x hbx,
              hcoord (fun j => (v j).y) (v i).y hby,
              hcoord (fun j => (v j).z) (v i).z hbz,
              OrderedCommRing.zero_add, OrderedCommRing.zero_add]
    rw [sumFin_congr hrow, sumFin_zero]
  have h1 := half_zero nu w hx hy hz
  have h2 : sumFin V (fun i => sumFin V (fun j => (w i *ᵣ nu j) *ᵣ (v i).dot (v j))) = 𝟎 := by
    rw [sumFin_swap]
    have hsym : ∀ j, sumFin V (fun i => (w i *ᵣ nu j) *ᵣ (v i).dot (v j)) =
                     sumFin V (fun i => (nu j *ᵣ w i) *ᵣ (v j).dot (v i)) := by
      intro j; apply sumFin_congr; intro i
      rw [OrderedCommRing.mul_comm (w i) (nu j), Vec3.dot_comm (v i) (v j)]
    rw [sumFin_congr hsym]
    exact h1
  have hsum :
      sumFin V (fun i => sumFin V (fun j => ((nu i *ᵣ w j) +ᵣ (w i *ᵣ nu j)) *ᵣ (v i).dot (v j))) =
      sumFin V (fun i => sumFin V (fun j => (nu i *ᵣ w j) *ᵣ (v i).dot (v j))) +ᵣ
      sumFin V (fun i => sumFin V (fun j => (w i *ᵣ nu j) *ᵣ (v i).dot (v j))) := by
    rw [← sumFin_add]
    apply sumFin_congr; intro i
    rw [← sumFin_add]
    apply sumFin_congr; intro j
    rw [right_distrib]
  rw [hsum, h1, h2, OrderedCommRing.zero_add]

/-- **Main Theorem (Proposition 1 — Affine Simplex Dual SOS Refutation):**
    For any 3D vertex configuration `v` whose centroid is `∑_j w_j v_j = 0` with
    `w = ∑_r θ_r w^(r)` (`θ_r ≥ 0`), if there exists a valid exact `LDL^T` certificate
    `(av, nu)` on every corner `r = 0..m-1` of the sub-simplex `S`, then `v` CANNOT satisfy
    the strict ascent inequalities `v_{p(k)} · v_k > v_k · v_k` for all `k`. -/
theorem sos_simplex_refutation
    {V M K : Nat}
    (v : Fin V → Vec3 R)
    (src dst : Fin K → Fin V)
    (av : Fin K → R)
    (nu : Fin V → R)
    (w_corner : Fin M → Fin V → R)
    (theta : Fin M → R)
    (C2 : Fin V → Fin V → R)
    (Y2 L : Fin M → Fin V → Fin V → R)
    (D : Fin M → Fin V → R)
    -- 1. Strict ascent along every tree edge (src k -> dst k):
    (hascent : ∀ k, (v (src k)).dot (v (src k)) <ᵣ (v (dst k)).dot (v (src k)))
    -- 2. Valid non-negative multipliers with strictly positive sum:
    (hav_nonneg : ∀ k, 𝟎 ≤ᵣ av k)
    (hav_pos : 𝟎 <ᵣ sumFin K av)
    -- 3. Centroid at origin for convex combination w = ∑_r θ_r w^(r), θ_r ≥ 0:
    (htheta : ∀ r, 𝟎 ≤ᵣ theta r)
    (hcx : sumFin V (fun j => (sumFin M (fun r => theta r *ᵣ w_corner r j)) *ᵣ (v j).x) = 𝟎)
    (hcy : sumFin V (fun j => (sumFin M (fun r => theta r *ᵣ w_corner r j)) *ᵣ (v j).y) = 𝟎)
    (hcz : sumFin V (fun j => (sumFin M (fun r => theta r *ᵣ w_corner r j)) *ᵣ (v j).z) = 𝟎)
    -- 4. C2 is the doubled tree-margin matrix: Tr(C2 * G) = -2 * ∑_k av_k (v_{dst k}·v_{src k} - |v_{src k}|^2)
    (hC2_trace :
      sumFin V (fun i => sumFin V (fun j => C2 i j *ᵣ (v i).dot (v j))) =
      ⊖(sumFin K (fun k => (av k +ᵣ av k) *ᵣ
        ((v (dst k)).dot (v (src k)) +ᵣ ⊖((v (src k)).dot (v (src k)))))))
    -- 5. At every corner r, Y2 r = C2 + (nu w_r^T + w_r nu^T) has exact LDL^T with D r ≥ 0:
    (hY2_def : ∀ r i j, Y2 r i j = C2 i j +ᵣ ((nu i *ᵣ w_corner r j) +ᵣ (w_corner r i *ᵣ nu j)))
    (hD_nonneg : ∀ r m, 𝟎 ≤ᵣ D r m)
    (hY2_ldlt : ∀ r i j, Y2 r i j = sumFin V (fun m => D r m *ᵣ (L r i m *ᵣ L r j m)))
    (htheta_sum : sumFin M theta = 𝟏) :
    False := by
  -- Step A: Non-negativity of ∑_r θ_r Tr(Y2_r G) ≥ 0
  have h_pos_side :
      𝟎 ≤ᵣ sumFin M (fun r => theta r *ᵣ sumFin V (fun i => sumFin V (fun j => Y2 r i j *ᵣ (v i).dot (v j)))) :=
    sumFin_nonneg (fun r =>
      OrderedCommRing.mul_nonneg (htheta r) (ldlt_gram_nonneg (Y2 r) (L r) (D r) v (hD_nonneg r) (hY2_ldlt r)))
  -- Step B: Expand ∑_r θ_r Tr(Y2_r G) = (∑_r θ_r) Tr(C2 G) + Tr((nu w^T + w nu^T) G) = Tr(C2 G) + 0
  have h_expand :
      sumFin M (fun r => theta r *ᵣ sumFin V (fun i => sumFin V (fun j => Y2 r i j *ᵣ (v i).dot (v j)))) =
      sumFin V (fun i => sumFin V (fun j => C2 i j *ᵣ (v i).dot (v j))) := by
    have hsplit : ∀ r,
        sumFin V (fun i => sumFin V (fun j => Y2 r i j *ᵣ (v i).dot (v j))) =
        sumFin V (fun i => sumFin V (fun j => C2 i j *ᵣ (v i).dot (v j))) +ᵣ
        sumFin V (fun i => sumFin V (fun j => ((nu i *ᵣ w_corner r j) +ᵣ (w_corner r i *ᵣ nu j)) *ᵣ (v i).dot (v j))) := by
      intro r
      rw [← sumFin_add]
      apply sumFin_congr; intro i
      rw [← sumFin_add]
      apply sumFin_congr; intro j
      rw [hY2_def r i j, right_distrib]
    rw [sumFin_congr (fun r => by rw [hsplit r, OrderedCommRing.left_distrib]), sumFin_add]
    -- First part: ∑_r θ_r * Tr(C2 G) = (∑_r θ_r) * Tr(C2 G) = 1 * Tr(C2 G) = Tr(C2 G)
    have hpart1 :
        sumFin M (fun r => theta r *ᵣ sumFin V (fun i => sumFin V (fun j => C2 i j *ᵣ (v i).dot (v j)))) =
        sumFin V (fun i => sumFin V (fun j => C2 i j *ᵣ (v i).dot (v j))) := by
      rw [← sumFin_mul_right, htheta_sum, OrderedCommRing.one_mul]
    -- Second part: ∑_r θ_r * Tr(sym(nu, w_r) G) = Tr(sym(nu, w) G) = 0
    have hpart2 :
        sumFin M (fun r => theta r *ᵣ
          sumFin V (fun i => sumFin V (fun j => ((nu i *ᵣ w_corner r j) +ᵣ (w_corner r i *ᵣ nu j)) *ᵣ (v i).dot (v j)))) = 𝟎 := by
      have hcomm :
          sumFin M (fun r => theta r *ᵣ
            sumFin V (fun i => sumFin V (fun j => ((nu i *ᵣ w_corner r j) +ᵣ (w_corner r i *ᵣ nu j)) *ᵣ (v i).dot (v j)))) =
          sumFin V (fun i => sumFin V (fun j =>
            ((nu i *ᵣ sumFin M (fun r => theta r *ᵣ w_corner r j)) +ᵣ
             (sumFin M (fun r => theta r *ᵣ w_corner r i) *ᵣ nu j)) *ᵣ (v i).dot (v j))) := by
        have hstep : ∀ r,
            theta r *ᵣ sumFin V (fun i => sumFin V (fun j => ((nu i *ᵣ w_corner r j) +ᵣ (w_corner r i *ᵣ nu j)) *ᵣ (v i).dot (v j))) =
            sumFin V (fun i => sumFin V (fun j => (theta r *ᵣ ((nu i *ᵣ w_corner r j) +ᵣ (w_corner r i *ᵣ nu j))) *ᵣ (v i).dot (v j))) := by
          intro r
          rw [sumFin_mul_left]
          apply sumFin_congr; intro i
          rw [sumFin_mul_left]
          apply sumFin_congr; intro j
          rw [OrderedCommRing.mul_assoc]
        rw [sumFin_congr hstep, sumFin_swap]
        apply sumFin_congr; intro i
        rw [sumFin_swap]
        apply sumFin_congr; intro j
        rw [← sumFin_mul_right]
        apply congrArg (· *ᵣ (v i).dot (v j))
        rw [sumFin_mul_left, sumFin_mul_right, ← sumFin_add]
        apply sumFin_congr; intro r
        rw [OrderedCommRing.left_distrib]
        have ha1 : theta r *ᵣ (nu i *ᵣ w_corner r j) = nu i *ᵣ (theta r *ᵣ w_corner r j) := by
          rw [← OrderedCommRing.mul_assoc, OrderedCommRing.mul_comm (theta r) (nu i), OrderedCommRing.mul_assoc]
        have ha2 : theta r *ᵣ (w_corner r i *ᵣ nu j) = (theta r *ᵣ w_corner r i) *ᵣ nu j := by
          rw [OrderedCommRing.mul_assoc]
        rw [ha1, ha2]
      rw [hcomm]
      exact centroid_sym_zero (fun j => sumFin M (fun r => theta r *ᵣ w_corner r j)) nu v hcx hcy hcz
    rw [hpart1, hpart2, add_zero]
  -- Step C: Contradiction! 0 ≤ Tr(C2 G) = -∑_k (2 av_k) * margin_k < 0
  rw [h_expand, hC2_trace] at h_pos_side
  have h2av_nonneg : ∀ k, 𝟎 ≤ᵣ av k +ᵣ av k := fun k => by
    have h := OrderedCommRing.add_le_add (hav_nonneg k) (hav_nonneg k)
    rw [OrderedCommRing.zero_add] at h; exact h
  have h2av_pos : 𝟎 <ᵣ sumFin K (fun k => av k +ᵣ av k) := by
    rw [sumFin_add]
    have h := OrderedCommRing.add_lt_add_of_le_of_lt (OrderedCommRing.le_of_lt hav_pos) hav_pos
    rw [OrderedCommRing.zero_add] at h; exact h
  have hmargin_pos : ∀ k, 𝟎 <ᵣ (v (dst k)).dot (v (src k)) +ᵣ ⊖((v (src k)).dot (v (src k))) :=
    fun k => OrderedCommRing.neg_pos_of_lt (hascent k)
  have h_neg_side :
      𝟎 <ᵣ sumFin K (fun k => (av k +ᵣ av k) *ᵣ
        ((v (dst k)).dot (v (src k)) +ᵣ ⊖((v (src k)).dot (v (src k))))) :=
    sumFin_weighted_pos h2av_nonneg h2av_pos hmargin_pos
  have hneg_neg :
      𝟎 <ᵣ ⊖(⊖(sumFin K (fun k => (av k +ᵣ av k) *ᵣ
        ((v (dst k)).dot (v (src k)) +ᵣ ⊖((v (src k)).dot (v (src k))))))) := by
    have hnn : ∀ a : R, ⊖(⊖a) = a := by
      intro a
      have h1 := OrderedCommRing.add_neg (⊖a)
      have h2 := congrArg (a +ᵣ ·) h1
      dsimp only at h2
      rw [← OrderedCommRing.add_assoc, OrderedCommRing.add_neg, OrderedCommRing.zero_add, add_zero] at h2
      exact h2
    rw [hnn]
    exact h_neg_side
  exact not_le_and_lt_zero h_pos_side hneg_neg

end Algebra
end MonoUnstableSOS

#print axioms MonoUnstableSOS.ldlt_gram_nonneg
#print axioms MonoUnstableSOS.centroid_sym_zero
#print axioms MonoUnstableSOS.sos_simplex_refutation

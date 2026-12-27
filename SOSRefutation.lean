/-!
  Formal Lean 4 Proof of Proposition 1 (Affine Simplex SOS Refutation) and of its
  two-triangulation extension (two cone vertices, all corner pairs of S₁ × S₂)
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
  sq_pos_of_ne : ∀ {a}, a ≠ zero → lt zero (mul a a)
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
    `∑_i ∑_j L_i * L_j * (v_i · v_j) = (∑_i L_i v_i.x)^2 + (∑_i L_i v_i.y)^2 + (∑_i L_i v_i.z)^2`. -/
theorem gram_rank1_eq {V : Nat} (L : Fin V → R) (v : Fin V → Vec3 R) :
    sumFin V (fun i => sumFin V (fun j => (L i *ᵣ L j) *ᵣ (v i).dot (v j))) =
    ((sumFin V (fun i => L i *ᵣ (v i).x) *ᵣ sumFin V (fun i => L i *ᵣ (v i).x)) +ᵣ
     (sumFin V (fun i => L i *ᵣ (v i).y) *ᵣ sumFin V (fun i => L i *ᵣ (v i).y))) +ᵣ
     (sumFin V (fun i => L i *ᵣ (v i).z) *ᵣ sumFin V (fun i => L i *ᵣ (v i).z)) := by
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

/-- The rank-1 quadratic form is a sum of three squares, hence nonnegative. -/
theorem gram_rank1_nonneg {V : Nat} (L : Fin V → R) (v : Fin V → Vec3 R) :
    𝟎 ≤ᵣ sumFin V (fun i => sumFin V (fun j => (L i *ᵣ L j) *ᵣ (v i).dot (v j))) := by
  rw [gram_rank1_eq]
  have hx := OrderedCommRing.sq_nonneg (sumFin V (fun i => L i *ᵣ (v i).x))
  have hy := OrderedCommRing.sq_nonneg (sumFin V (fun i => L i *ᵣ (v i).y))
  have hz := OrderedCommRing.sq_nonneg (sumFin V (fun i => L i *ᵣ (v i).z))
  have hxy := OrderedCommRing.add_le_add hx hy
  rw [OrderedCommRing.zero_add] at hxy
  have hxyz := OrderedCommRing.add_le_add hxy hz
  rw [OrderedCommRing.zero_add] at hxyz
  exact hxyz

/-- Expansion of the Gram trace of `Y = L D L^T` into its rank-1 terms. -/
theorem ldlt_gram_expand {V : Nat} (Y L : Fin V → Fin V → R) (D : Fin V → R) (v : Fin V → Vec3 R)
    (hY : ∀ i j, Y i j = sumFin V (fun m => D m *ᵣ (L i m *ᵣ L j m))) :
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

/-- **Lemma 1 (Exact LDL^T PSD ⇒ Non-negative Gram Trace):**
    If `Y_{ij} = ∑_m D_m * L_{im} * L_{jm}` with `D_m ≥ 0`, then `∑_{i,j} Y_{ij} (v_i · v_j) ≥ 0`. -/
theorem ldlt_gram_nonneg {V : Nat} (Y L : Fin V → Fin V → R) (D : Fin V → R) (v : Fin V → Vec3 R)
    (hD : ∀ m, 𝟎 ≤ᵣ D m)
    (hY : ∀ i j, Y i j = sumFin V (fun m => D m *ᵣ (L i m *ᵣ L j m))) :
    𝟎 ≤ᵣ sumFin V (fun i => sumFin V (fun j => Y i j *ᵣ (v i).dot (v j))) := by
  rw [ldlt_gram_expand Y L D v hY]
  exact sumFin_nonneg (fun m => OrderedCommRing.mul_nonneg (hD m) (gram_rank1_nonneg (fun i => L i m) v))

/-- Dichotomy for a sum of three squares: it is positive, or all three entries vanish. -/
theorem sq3_pos_or_zero (a b c : R) :
    (𝟎 <ᵣ ((a *ᵣ a) +ᵣ (b *ᵣ b)) +ᵣ (c *ᵣ c)) ∨ (a = 𝟎 ∧ b = 𝟎 ∧ c = 𝟎) := by
  have ha := OrderedCommRing.sq_nonneg a
  have hb := OrderedCommRing.sq_nonneg b
  have hc := OrderedCommRing.sq_nonneg c
  have pos_add : ∀ {x y : R}, 𝟎 <ᵣ x → 𝟎 ≤ᵣ y → 𝟎 <ᵣ x +ᵣ y := by
    intro x y hx hy
    have h := OrderedCommRing.add_lt_add_of_le_of_lt hy hx
    rw [OrderedCommRing.zero_add, OrderedCommRing.add_comm] at h
    exact h
  have add_pos : ∀ {x y : R}, 𝟎 ≤ᵣ x → 𝟎 <ᵣ y → 𝟎 <ᵣ x +ᵣ y := by
    intro x y hx hy
    have h := OrderedCommRing.add_lt_add_of_le_of_lt hx hy
    rw [OrderedCommRing.zero_add] at h
    exact h
  have hab : 𝟎 ≤ᵣ (a *ᵣ a) +ᵣ (b *ᵣ b) := by
    have h := OrderedCommRing.add_le_add ha hb
    rw [OrderedCommRing.zero_add] at h
    exact h
  by_cases h1 : a = 𝟎
  · by_cases h2 : b = 𝟎
    · by_cases h3 : c = 𝟎
      · exact Or.inr ⟨h1, h2, h3⟩
      · exact Or.inl (add_pos hab (OrderedCommRing.sq_pos_of_ne h3))
    · exact Or.inl (pos_add (add_pos ha (OrderedCommRing.sq_pos_of_ne h2)) hc)
  · exact Or.inl (pos_add (pos_add (OrderedCommRing.sq_pos_of_ne h1) hb) hc)

/-- A nonnegative sum with one positive term is positive. -/
theorem sumFin_pos_of_exists {n : Nat} {f : Fin n → R} (h : ∀ i, 𝟎 ≤ᵣ f i)
    (hex : ∃ i, 𝟎 <ᵣ f i) : 𝟎 <ᵣ sumFin n f := by
  induction n with
  | zero => exact hex.elim (fun i _ => i.elim0)
  | succ n ih =>
    simp only [sumFin]
    by_cases hlast : 𝟎 <ᵣ f (Fin.last n)
    · have h1 := OrderedCommRing.add_lt_add_of_le_of_lt
        (sumFin_nonneg (fun i : Fin n => h i.castSucc)) hlast
      rw [OrderedCommRing.zero_add] at h1
      exact h1
    · have hex' : ∃ i : Fin n, 𝟎 <ᵣ f i.castSucc := by
        obtain ⟨i, hi⟩ := hex
        by_cases hin : i.val < n
        · exact ⟨⟨i.val, hin⟩, hi⟩
        · have hil : i = Fin.last n := Fin.ext (by
            have := i.isLt
            simp only [Fin.last]
            omega)
          rw [hil] at hi
          exact absurd hi hlast
      have h1 := OrderedCommRing.add_lt_add_of_le_of_lt (h (Fin.last n))
        (ih (fun i => h i.castSucc) hex')
      rw [OrderedCommRing.zero_add, OrderedCommRing.add_comm] at h1
      exact h1

/-- If `L` is unit lower triangular and `∑_i L_{im} c_i = 0` for every column `m`, then `c = 0`. -/
theorem unit_lower_injective {n : Nat} (L : Fin n → Fin n → R) (c : Fin n → R)
    (hdiag : ∀ m, L m m = 𝟏) (hupper : ∀ i m : Fin n, i.val < m.val → L i m = 𝟎)
    (hc : ∀ m, sumFin n (fun i => L i m *ᵣ c i) = 𝟎) : ∀ i, c i = 𝟎 := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    have hlast : c (Fin.last n) = 𝟎 := by
      have h := hc (Fin.last n)
      simp only [sumFin] at h
      have h0 : ∀ i : Fin n, L i.castSucc (Fin.last n) *ᵣ c i.castSucc = 𝟎 := by
        intro i
        rw [hupper i.castSucc (Fin.last n) i.isLt, zero_mul]
      rw [sumFin_congr h0, sumFin_zero, OrderedCommRing.zero_add, hdiag,
          OrderedCommRing.one_mul] at h
      exact h
    have hrest : ∀ i : Fin n, c i.castSucc = 𝟎 := by
      apply ih (fun i m => L i.castSucc m.castSucc) (fun i => c i.castSucc)
      · exact fun m => hdiag m.castSucc
      · exact fun i m him => hupper i.castSucc m.castSucc him
      · intro m
        have h := hc m.castSucc
        simp only [sumFin] at h
        rw [hlast, mul_zero, add_zero] at h
        exact h
    intro i
    by_cases hin : i.val < n
    · exact hrest ⟨i.val, hin⟩
    · have hil : i = Fin.last n := Fin.ext (by
        have := i.isLt
        simp only [Fin.last]
        omega)
      rw [hil]
      exact hlast

/-- **Lemma 1' (Exact LDL^T with positive pivots ⇒ Positive Gram Trace):**
    If `Y = L D L^T` with `L` unit lower triangular and all `D_m > 0`, and not every `v_i` is
    the origin, then `∑_{i,j} Y_{ij} (v_i · v_j) > 0`. -/
theorem ldlt_gram_pos {V : Nat} (Y L : Fin V → Fin V → R) (D : Fin V → R) (v : Fin V → Vec3 R)
    (hD : ∀ m, 𝟎 <ᵣ D m)
    (hdiag : ∀ m, L m m = 𝟏) (hupper : ∀ i m : Fin V, i.val < m.val → L i m = 𝟎)
    (hY : ∀ i j, Y i j = sumFin V (fun m => D m *ᵣ (L i m *ᵣ L j m)))
    (hv : ∃ i, ¬((v i).x = 𝟎 ∧ (v i).y = 𝟎 ∧ (v i).z = 𝟎)) :
    𝟎 <ᵣ sumFin V (fun i => sumFin V (fun j => Y i j *ᵣ (v i).dot (v j))) := by
  rw [ldlt_gram_expand Y L D v hY]
  apply sumFin_pos_of_exists
  · exact fun m => OrderedCommRing.mul_nonneg (OrderedCommRing.le_of_lt (hD m))
      (gram_rank1_nonneg (fun i => L i m) v)
  · apply Classical.byContradiction
    intro hno
    have hcol : ∀ m, sumFin V (fun i => L i m *ᵣ (v i).x) = 𝟎 ∧
        sumFin V (fun i => L i m *ᵣ (v i).y) = 𝟎 ∧ sumFin V (fun i => L i m *ᵣ (v i).z) = 𝟎 := by
      intro m
      cases sq3_pos_or_zero (sumFin V (fun i => L i m *ᵣ (v i).x))
          (sumFin V (fun i => L i m *ᵣ (v i).y)) (sumFin V (fun i => L i m *ᵣ (v i).z)) with
      | inl hpos =>
        refine absurd ⟨m, OrderedCommRing.mul_pos (hD m) ?_⟩ hno
        rw [gram_rank1_eq (fun i => L i m) v]
        exact hpos
      | inr hz => exact hz
    obtain ⟨i, hi⟩ := hv
    exact hi ⟨unit_lower_injective L (fun i => (v i).x) hdiag hupper (fun m => (hcol m).1) i,
      unit_lower_injective L (fun i => (v i).y) hdiag hupper (fun m => (hcol m).2.1) i,
      unit_lower_injective L (fun i => (v i).z) hdiag hupper (fun m => (hcol m).2.2) i⟩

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

/-- Convex combinations of the corner centroid terms vanish:
    if `∑_j w_j v_j = 0` for `w = ∑_r θ_r w^(r)`, then
    `∑_r θ_r ∑_{i,j} (ν_i w^(r)_j + w^(r)_i ν_j) (v_i · v_j) = 0`. -/
theorem centroid_comb_zero {V M : Nat} (w_corner : Fin M → Fin V → R) (theta : Fin M → R)
    (nu : Fin V → R) (v : Fin V → Vec3 R)
    (hcx : sumFin V (fun j => (sumFin M (fun r => theta r *ᵣ w_corner r j)) *ᵣ (v j).x) = 𝟎)
    (hcy : sumFin V (fun j => (sumFin M (fun r => theta r *ᵣ w_corner r j)) *ᵣ (v j).y) = 𝟎)
    (hcz : sumFin V (fun j => (sumFin M (fun r => theta r *ᵣ w_corner r j)) *ᵣ (v j).z) = 𝟎) :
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

/-- `0 < 1` as soon as some coordinate of the configuration is nonzero. -/
theorem one_pos_of_config {V : Nat} (v : Fin V → Vec3 R)
    (hv : ∃ i, ¬((v i).x = 𝟎 ∧ (v i).y = 𝟎 ∧ (v i).z = 𝟎)) : (𝟎 : R) <ᵣ 𝟏 := by
  have h1 : (𝟏 : R) ≠ 𝟎 := by
    intro h10
    have hall : ∀ a : R, a = 𝟎 := fun a => by
      rw [← OrderedCommRing.one_mul a, h10, zero_mul]
    obtain ⟨i, hi⟩ := hv
    exact hi ⟨hall _, hall _, hall _⟩
  have h2 := OrderedCommRing.sq_pos_of_ne h1
  rw [OrderedCommRing.one_mul] at h2
  exact h2

/-- The tree part cannot be positive: `Tr(C2 G) = -∑_k 2 av_k margin_k ≤ 0`. -/
theorem tree_trace_not_pos {V K : Nat} (v : Fin V → Vec3 R) (src dst : Fin K → Fin V)
    (av : Fin K → R)
    (hascent : ∀ k, (v (src k)).dot (v (src k)) ≤ᵣ (v (dst k)).dot (v (src k)))
    (hav_nonneg : ∀ k, 𝟎 ≤ᵣ av k)
    (hpos : 𝟎 <ᵣ ⊖(sumFin K (fun k => (av k +ᵣ av k) *ᵣ
        ((v (dst k)).dot (v (src k)) +ᵣ ⊖((v (src k)).dot (v (src k))))))) : False := by
  have h2av_nonneg : ∀ k, 𝟎 ≤ᵣ av k +ᵣ av k := fun k => by
    have h := OrderedCommRing.add_le_add (hav_nonneg k) (hav_nonneg k)
    rw [OrderedCommRing.zero_add] at h; exact h
  have hmargin_nonneg : ∀ k, 𝟎 ≤ᵣ (v (dst k)).dot (v (src k)) +ᵣ ⊖((v (src k)).dot (v (src k))) := by
    intro k
    have h := OrderedCommRing.add_le_add (hascent k)
      (OrderedCommRing.le_refl (⊖((v (src k)).dot (v (src k)))))
    rw [OrderedCommRing.add_neg] at h
    exact h
  exact not_le_and_lt_zero
    (sumFin_nonneg (fun k => OrderedCommRing.mul_nonneg (h2av_nonneg k) (hmargin_nonneg k)))
    hpos
/-- **Main Theorem (Proposition 1 — Affine Simplex Dual SOS Refutation):**
    For any 3D vertex configuration `v` whose centroid is `∑_j w_j v_j = 0` with
    `w = ∑_r θ_r w^(r)` (`θ_r ≥ 0`), if there exists a valid exact `LDL^T` certificate
    `(av, nu)` with positive pivots `D > 0` on every corner `r = 0..m-1` of the sub-simplex `S`,
    then a configuration `v` that is not entirely at the origin CANNOT satisfy the (non-strict)
    ascent inequalities `v_{p(k)} · v_k ≥ v_k · v_k` for all `k`. -/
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
    -- 0. Not all vertices lie at the origin:
    (hv : ∃ i, ¬((v i).x = 𝟎 ∧ (v i).y = 𝟎 ∧ (v i).z = 𝟎))
    -- 1. Non-strict ascent along every tree edge (src k -> dst k):
    (hascent : ∀ k, (v (src k)).dot (v (src k)) ≤ᵣ (v (dst k)).dot (v (src k)))
    -- 2. Non-negative multipliers:
    (hav_nonneg : ∀ k, 𝟎 ≤ᵣ av k)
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
    -- 5. At every corner r, Y2 r = C2 + (nu w_r^T + w_r nu^T) has exact LDL^T, L r unit lower triangular, D r > 0:
    (hY2_def : ∀ r i j, Y2 r i j = C2 i j +ᵣ ((nu i *ᵣ w_corner r j) +ᵣ (w_corner r i *ᵣ nu j)))
    (hD_pos : ∀ r m, 𝟎 <ᵣ D r m)
    (hL_diag : ∀ r m, L r m m = 𝟏)
    (hL_upper : ∀ r (i m : Fin V), i.val < m.val → L r i m = 𝟎)
    (hY2_ldlt : ∀ r i j, Y2 r i j = sumFin V (fun m => D r m *ᵣ (L r i m *ᵣ L r j m)))
    (htheta_sum : sumFin M theta = 𝟏) :
    False := by
  -- Step A: Positivity of ∑_r θ_r Tr(Y2_r G) > 0  (0 < 1 because some coordinate is nonzero)
  have h_one_pos : (𝟎 : R) <ᵣ 𝟏 := one_pos_of_config v hv
  have h_pos_side :
      𝟎 <ᵣ sumFin M (fun r => theta r *ᵣ sumFin V (fun i => sumFin V (fun j => Y2 r i j *ᵣ (v i).dot (v j)))) :=
    sumFin_weighted_pos htheta (by rw [htheta_sum]; exact h_one_pos)
      (fun r => ldlt_gram_pos (Y2 r) (L r) (D r) v (hD_pos r) (hL_diag r) (hL_upper r) (hY2_ldlt r) hv)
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
      exact centroid_comb_zero w_corner theta nu v hcx hcy hcz
    rw [hpart1, hpart2, add_zero]
  -- Step C: Contradiction! 0 < Tr(C2 G) = -∑_k (2 av_k) * margin_k ≤ 0
  rw [h_expand, hC2_trace] at h_pos_side
  exact tree_trace_not_pos v src dst av hascent hav_nonneg h_pos_side

/-- **Two-Triangulation Extension of Proposition 1:**
    Two cone vertices give two centroid parameterizations `w₁ = ∑_r θ₁_r w₁^(r)` and
    `w₂ = ∑_s θ₂_s w₂^(s)` of the same configuration.  If with common multipliers
    `(av, nu₁, nu₂)` the matrix `C(av) + sym(nu₁ w₁^(r)) + sym(nu₂ w₂^(s))` has an exact `LDL^T`
    certificate with positive pivots at EVERY corner pair `(r, s)` of `S₁ × S₂`, then a
    configuration `v` that is not entirely at the origin CANNOT satisfy the (non-strict)
    ascent inequalities. -/
theorem sos_two_triangulation_refutation
    {V M₁ M₂ K : Nat}
    (v : Fin V → Vec3 R)
    (src dst : Fin K → Fin V)
    (av : Fin K → R)
    (nu₁ nu₂ : Fin V → R)
    (w₁ : Fin M₁ → Fin V → R)
    (w₂ : Fin M₂ → Fin V → R)
    (theta₁ : Fin M₁ → R)
    (theta₂ : Fin M₂ → R)
    (C2 : Fin V → Fin V → R)
    (Y2 L : Fin M₁ → Fin M₂ → Fin V → Fin V → R)
    (D : Fin M₁ → Fin M₂ → Fin V → R)
    (hv : ∃ i, ¬((v i).x = 𝟎 ∧ (v i).y = 𝟎 ∧ (v i).z = 𝟎))
    (hascent : ∀ k, (v (src k)).dot (v (src k)) ≤ᵣ (v (dst k)).dot (v (src k)))
    (hav_nonneg : ∀ k, 𝟎 ≤ᵣ av k)
    -- Both centroid parameterizations vanish:
    (htheta₁ : ∀ r, 𝟎 ≤ᵣ theta₁ r)
    (htheta₁_sum : sumFin M₁ theta₁ = 𝟏)
    (hcx₁ : sumFin V (fun j => (sumFin M₁ (fun r => theta₁ r *ᵣ w₁ r j)) *ᵣ (v j).x) = 𝟎)
    (hcy₁ : sumFin V (fun j => (sumFin M₁ (fun r => theta₁ r *ᵣ w₁ r j)) *ᵣ (v j).y) = 𝟎)
    (hcz₁ : sumFin V (fun j => (sumFin M₁ (fun r => theta₁ r *ᵣ w₁ r j)) *ᵣ (v j).z) = 𝟎)
    (htheta₂ : ∀ s, 𝟎 ≤ᵣ theta₂ s)
    (htheta₂_sum : sumFin M₂ theta₂ = 𝟏)
    (hcx₂ : sumFin V (fun j => (sumFin M₂ (fun s => theta₂ s *ᵣ w₂ s j)) *ᵣ (v j).x) = 𝟎)
    (hcy₂ : sumFin V (fun j => (sumFin M₂ (fun s => theta₂ s *ᵣ w₂ s j)) *ᵣ (v j).y) = 𝟎)
    (hcz₂ : sumFin V (fun j => (sumFin M₂ (fun s => theta₂ s *ᵣ w₂ s j)) *ᵣ (v j).z) = 𝟎)
    (hC2_trace :
      sumFin V (fun i => sumFin V (fun j => C2 i j *ᵣ (v i).dot (v j))) =
      ⊖(sumFin K (fun k => (av k +ᵣ av k) *ᵣ
        ((v (dst k)).dot (v (src k)) +ᵣ ⊖((v (src k)).dot (v (src k)))))))
    -- At every corner pair (r, s): exact LDL^T, L unit lower triangular, D > 0:
    (hY2_def : ∀ r s i j, Y2 r s i j =
      (C2 i j +ᵣ ((nu₁ i *ᵣ w₁ r j) +ᵣ (w₁ r i *ᵣ nu₁ j))) +ᵣ ((nu₂ i *ᵣ w₂ s j) +ᵣ (w₂ s i *ᵣ nu₂ j)))
    (hD_pos : ∀ r s m, 𝟎 <ᵣ D r s m)
    (hL_diag : ∀ r s m, L r s m m = 𝟏)
    (hL_upper : ∀ r s (i m : Fin V), i.val < m.val → L r s i m = 𝟎)
    (hY2_ldlt : ∀ r s i j, Y2 r s i j = sumFin V (fun m => D r s m *ᵣ (L r s i m *ᵣ L r s j m))) :
    False := by
  have h_one_pos : (𝟎 : R) <ᵣ 𝟏 := one_pos_of_config v hv
  -- Step A: ∑_r θ₁_r ∑_s θ₂_s Tr(Y2_rs G) > 0
  have h_pos_side :
      𝟎 <ᵣ sumFin M₁ (fun r => theta₁ r *ᵣ sumFin M₂ (fun s => theta₂ s *ᵣ
        sumFin V (fun i => sumFin V (fun j => Y2 r s i j *ᵣ (v i).dot (v j))))) :=
    sumFin_weighted_pos htheta₁ (by rw [htheta₁_sum]; exact h_one_pos) (fun r =>
      sumFin_weighted_pos htheta₂ (by rw [htheta₂_sum]; exact h_one_pos) (fun s =>
        ldlt_gram_pos (Y2 r s) (L r s) (D r s) v (hD_pos r s) (hL_diag r s) (hL_upper r s)
          (hY2_ldlt r s) hv))
  -- Averages of a constant plus a term with zero average
  have havg : ∀ {M : Nat} (theta : Fin M → R) (T : R) (A : Fin M → R),
      sumFin M theta = 𝟏 → sumFin M (fun r => theta r *ᵣ A r) = 𝟎 →
      sumFin M (fun r => theta r *ᵣ (T +ᵣ A r)) = T := by
    intro M theta T A hsum hA
    rw [sumFin_congr (fun r => OrderedCommRing.left_distrib (theta r) T (A r)), sumFin_add, hA,
        add_zero, ← sumFin_mul_right, hsum, OrderedCommRing.one_mul]
  -- Step B: Tr(Y2_rs G) = (Tr(C2 G) + A_r) + B_s, and both centroid terms average to zero
  have hsplit : ∀ r s,
      sumFin V (fun i => sumFin V (fun j => Y2 r s i j *ᵣ (v i).dot (v j))) =
      (sumFin V (fun i => sumFin V (fun j => C2 i j *ᵣ (v i).dot (v j))) +ᵣ
        sumFin V (fun i => sumFin V (fun j => ((nu₁ i *ᵣ w₁ r j) +ᵣ (w₁ r i *ᵣ nu₁ j)) *ᵣ (v i).dot (v j)))) +ᵣ
        sumFin V (fun i => sumFin V (fun j => ((nu₂ i *ᵣ w₂ s j) +ᵣ (w₂ s i *ᵣ nu₂ j)) *ᵣ (v i).dot (v j))) := by
    intro r s
    rw [← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro i
    rw [← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro j
    rw [hY2_def r s i j, right_distrib, right_distrib]
  have h_expand :
      sumFin M₁ (fun r => theta₁ r *ᵣ sumFin M₂ (fun s => theta₂ s *ᵣ
        sumFin V (fun i => sumFin V (fun j => Y2 r s i j *ᵣ (v i).dot (v j))))) =
      sumFin V (fun i => sumFin V (fun j => C2 i j *ᵣ (v i).dot (v j))) := by
    have hinner : ∀ r,
        theta₁ r *ᵣ sumFin M₂ (fun s => theta₂ s *ᵣ
          sumFin V (fun i => sumFin V (fun j => Y2 r s i j *ᵣ (v i).dot (v j)))) =
        theta₁ r *ᵣ (sumFin V (fun i => sumFin V (fun j => C2 i j *ᵣ (v i).dot (v j))) +ᵣ
          sumFin V (fun i => sumFin V (fun j => ((nu₁ i *ᵣ w₁ r j) +ᵣ (w₁ r i *ᵣ nu₁ j)) *ᵣ (v i).dot (v j)))) := by
      intro r
      rw [sumFin_congr (fun s => congrArg (theta₂ s *ᵣ ·) (hsplit r s))]
      rw [havg theta₂ _ _ htheta₂_sum (centroid_comb_zero w₂ theta₂ nu₂ v hcx₂ hcy₂ hcz₂)]
    rw [sumFin_congr hinner]
    exact havg theta₁ _ _ htheta₁_sum (centroid_comb_zero w₁ theta₁ nu₁ v hcx₁ hcy₁ hcz₁)
  -- Step C: Contradiction with Tr(C2 G) ≤ 0
  rw [h_expand, hC2_trace] at h_pos_side
  exact tree_trace_not_pos v src dst av hascent hav_nonneg h_pos_side

end Algebra
end MonoUnstableSOS

#print axioms MonoUnstableSOS.ldlt_gram_nonneg
#print axioms MonoUnstableSOS.ldlt_gram_pos
#print axioms MonoUnstableSOS.centroid_sym_zero
#print axioms MonoUnstableSOS.sos_simplex_refutation
#print axioms MonoUnstableSOS.sos_two_triangulation_refutation

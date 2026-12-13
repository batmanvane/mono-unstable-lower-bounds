/-
  SpanningTreeReduction.lean — Formal Lean 4 Kernel Proof of Lemma 1
  (Ascending-Edge Spanning Tree Reduction for Mono-Unstable Polyhedra)

  Self-contained in Lean 4 core (ZERO external dependencies, ZERO sorry).
  Works over ANY OrderedCommRing R (in particular ℝ and ℚ).

  What is formally proved in the Lean 4 kernel:
    1. `ascent_normSq_lt`:
       For any two vectors a, b ∈ R³, if ⟨a, b⟩ > ⟨b, b⟩ then ⟨a, a⟩ > ⟨b, b⟩.
       (From 0 ≤ ‖a - b‖² = ‖a‖² - 2⟨a, b⟩ + ‖b‖².)
    2. `ascent_reaches_apex`:
       Given n vertices v : Fin n → Vec3 R, a distinguished apex : Fin n, and
       a parent map q : Fin n → Fin n such that every non-apex vertex k satisfies
       ⟨v (q k), v k⟩ > ⟨v k, v k⟩, iterating q reaches `apex` from EVERY vertex
       in strictly fewer than n steps (and hence has no cycles outside `apex`).
-/

namespace MonoUnstableSpanningTree

/-- Minimal ordered commutative ring (matching SOSRefutation.lean, zero external deps). -/
class OrderedCommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_comm : ∀ a b : R, add a b = add b a
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_comm : ∀ a b : R, mul a b = mul b a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a : R, le a a
  le_trans : ∀ {a b c : R}, le a b → le b c → le a c
  le_of_lt : ∀ {a b : R}, lt a b → le a b
  lt_irrefl : ∀ a : R, ¬ lt a a
  lt_of_le_of_lt : ∀ {a b c : R}, le a b → lt b c → lt a c
  lt_of_lt_of_le : ∀ {a b c : R}, lt a b → le b c → lt a c
  lt_trans : ∀ {a b c : R}, lt a b → lt b c → lt a c
  add_le_add_left : ∀ {a b : R}, le a b → ∀ c : R, le (add c a) (add c b)
  add_lt_add_left : ∀ {a b : R}, lt a b → ∀ c : R, lt (add c a) (add c b)
  sq_nonneg : ∀ a : R, le zero (mul a a)

section Algebra

variable {R : Type} [OrderedCommRing R]

local infixl:65 " +ᵣ " => OrderedCommRing.add
local infixl:70 " *ᵣ " => OrderedCommRing.mul
local prefix:75 "-ᵣ" => OrderedCommRing.neg
local infix:50 " ≤ᵣ " => OrderedCommRing.le
local infix:50 " <ᵣ " => OrderedCommRing.lt
local notation "zR" => OrderedCommRing.zero
local notation "oR" => OrderedCommRing.one

private def sub (a b : R) : R := a +ᵣ (-ᵣ b)
local infixl:65 " -ᵣ " => sub

private theorem add_zero (a : R) : a +ᵣ zR = a := by
  rw [OrderedCommRing.add_comm, OrderedCommRing.zero_add]

private theorem add_right_neg (a : R) : a +ᵣ (-ᵣ a) = zR := by
  rw [OrderedCommRing.add_comm, OrderedCommRing.add_left_neg]

private theorem right_distrib (a b c : R) : (a +ᵣ b) *ᵣ c = a *ᵣ c +ᵣ b *ᵣ c := by
  rw [OrderedCommRing.mul_comm, OrderedCommRing.left_distrib,
      OrderedCommRing.mul_comm c a, OrderedCommRing.mul_comm c b]

private theorem add_left_cancel {a b c : R} (h : c +ᵣ a = c +ᵣ b) : a = b := by
  have h1 := congrArg (fun x => (-ᵣ c) +ᵣ x) h
  dsimp only at h1
  rw [← OrderedCommRing.add_assoc, ← OrderedCommRing.add_assoc,
      OrderedCommRing.add_left_neg, OrderedCommRing.zero_add, OrderedCommRing.zero_add] at h1
  exact h1

private theorem mul_zero (a : R) : a *ᵣ zR = zR := by
  have h : a *ᵣ zR +ᵣ a *ᵣ zR = a *ᵣ zR +ᵣ zR := by
    rw [← OrderedCommRing.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

private theorem mul_neg (a b : R) : a *ᵣ (-ᵣ b) = -ᵣ (a *ᵣ b) := by
  have h : a *ᵣ b +ᵣ a *ᵣ (-ᵣ b) = a *ᵣ b +ᵣ (-ᵣ (a *ᵣ b)) := by
    rw [← OrderedCommRing.left_distrib, add_right_neg, mul_zero, add_right_neg]
  exact add_left_cancel h

private theorem neg_mul (a b : R) : (-ᵣ a) *ᵣ b = -ᵣ (a *ᵣ b) := by
  rw [OrderedCommRing.mul_comm, mul_neg, OrderedCommRing.mul_comm]

private theorem neg_neg (a : R) : -ᵣ (-ᵣ a) = a := by
  have h : (-ᵣ a) +ᵣ (-ᵣ (-ᵣ a)) = (-ᵣ a) +ᵣ a := by
    rw [add_right_neg, OrderedCommRing.add_left_neg]
  exact add_left_cancel h

private theorem add_le_add {a b c d : R} (hab : a ≤ᵣ b) (hcd : c ≤ᵣ d) :
    (a +ᵣ c) ≤ᵣ (b +ᵣ d) := by
  have h1 : (a +ᵣ c) ≤ᵣ (a +ᵣ d) := OrderedCommRing.add_le_add_left hcd a
  have h2 : (a +ᵣ d) ≤ᵣ (b +ᵣ d) := by
    rw [OrderedCommRing.add_comm a d, OrderedCommRing.add_comm b d]
    exact OrderedCommRing.add_le_add_left hab d
  exact OrderedCommRing.le_trans h1 h2

private theorem add_lt_add {a b c d : R} (hab : a <ᵣ b) (hcd : c <ᵣ d) :
    (a +ᵣ c) <ᵣ (b +ᵣ d) := by
  have h1 : (a +ᵣ c) <ᵣ (a +ᵣ d) := OrderedCommRing.add_lt_add_left hcd a
  have h2 : (a +ᵣ d) <ᵣ (b +ᵣ d) := by
    rw [OrderedCommRing.add_comm a d, OrderedCommRing.add_comm b d]
    exact OrderedCommRing.add_lt_add_left hab d
  exact OrderedCommRing.lt_trans h1 h2

private theorem le_of_sub_nonneg {a b : R} (h : zR ≤ᵣ (a -ᵣ b)) : b ≤ᵣ a := by
  have h1 := OrderedCommRing.add_le_add_left h b
  rw [add_zero] at h1
  have h2 : b +ᵣ (a -ᵣ b) = a := by
    unfold sub
    rw [OrderedCommRing.add_comm a (-ᵣ b), ← OrderedCommRing.add_assoc,
        add_right_neg, OrderedCommRing.zero_add]
  rw [h2] at h1
  exact h1

/-- Key 1D square expansion: (a - b)² = (a² + b²) - (a*b + a*b). -/
private theorem sq_sub_eq (a b : R) :
    (a -ᵣ b) *ᵣ (a -ᵣ b) = (a *ᵣ a +ᵣ b *ᵣ b) -ᵣ (a *ᵣ b +ᵣ a *ᵣ b) := by
  unfold sub
  rw [OrderedCommRing.left_distrib, right_distrib, right_distrib,
      mul_neg, neg_mul, neg_mul, mul_neg, neg_neg, OrderedCommRing.mul_comm b a]
  -- Goal: (a*a + -(a*b)) + (-(a*b) + b*b) = (a*a + b*b) + -(a*b + a*b)
  have hneg : (-ᵣ (a *ᵣ b)) +ᵣ (-ᵣ (a *ᵣ b)) = -ᵣ (a *ᵣ b +ᵣ a *ᵣ b) := by
    have h : (a *ᵣ b +ᵣ a *ᵣ b) +ᵣ ((-ᵣ (a *ᵣ b)) +ᵣ (-ᵣ (a *ᵣ b))) =
             (a *ᵣ b +ᵣ a *ᵣ b) +ᵣ (-ᵣ (a *ᵣ b +ᵣ a *ᵣ b)) := by
      rw [add_right_neg]
      rw [OrderedCommRing.add_assoc, ← OrderedCommRing.add_assoc (a *ᵣ b) (-ᵣ (a *ᵣ b)),
          add_right_neg, OrderedCommRing.zero_add, add_right_neg]
    exact add_left_cancel h
  -- Rewrite LHS to (a*a + b*b) + (-(a*b) + -(a*b))
  rw [OrderedCommRing.add_assoc (a *ᵣ a),
      ← OrderedCommRing.add_assoc (-ᵣ (a *ᵣ b)) (-ᵣ (a *ᵣ b)) (b *ᵣ b),
      OrderedCommRing.add_comm ((-ᵣ (a *ᵣ b)) +ᵣ (-ᵣ (a *ᵣ b))) (b *ᵣ b),
      ← OrderedCommRing.add_assoc (a *ᵣ a), hneg]

/-- 3D vector over R. -/
structure Vec3 (R : Type) where
  x : R
  y : R
  z : R

/-- Euclidean dot product in R³. -/
def dot3 (u v : Vec3 R) : R :=
  (u.x *ᵣ v.x +ᵣ u.y *ᵣ v.y) +ᵣ u.z *ᵣ v.z

/-- Squared Euclidean norm in R³. -/
def normSq (u : Vec3 R) : R := dot3 u u

/-- Lemma 1a (Ascent strictly increases squared norm):
    If ⟨a, b⟩ > ⟨b, b⟩ in R³, then ⟨a, a⟩ > ⟨b, b⟩. -/
theorem ascent_normSq_lt (a b : Vec3 R) (h : normSq b <ᵣ dot3 a b) :
    normSq b <ᵣ normSq a := by
  -- From 0 ≤ (a.x - b.x)² + (a.y - b.y)² + (a.z - b.z)², we get 2⟨a,b⟩ ≤ ⟨a,a⟩ + ⟨b,b⟩.
  have hx : zR ≤ᵣ (a.x -ᵣ b.x) *ᵣ (a.x -ᵣ b.x) := OrderedCommRing.sq_nonneg _
  have hy : zR ≤ᵣ (a.y -ᵣ b.y) *ᵣ (a.y -ᵣ b.y) := OrderedCommRing.sq_nonneg _
  have hz : zR ≤ᵣ (a.z -ᵣ b.z) *ᵣ (a.z -ᵣ b.z) := OrderedCommRing.sq_nonneg _
  rw [sq_sub_eq] at hx hy hz
  have hx' : (a.x *ᵣ b.x +ᵣ a.x *ᵣ b.x) ≤ᵣ (a.x *ᵣ a.x +ᵣ b.x *ᵣ b.x) := le_of_sub_nonneg hx
  have hy' : (a.y *ᵣ b.y +ᵣ a.y *ᵣ b.y) ≤ᵣ (a.y *ᵣ a.y +ᵣ b.y *ᵣ b.y) := le_of_sub_nonneg hy
  have hz' : (a.z *ᵣ b.z +ᵣ a.z *ᵣ b.z) ≤ᵣ (a.z *ᵣ a.z +ᵣ b.z *ᵣ b.z) := le_of_sub_nonneg hz
  have hxy := add_le_add hx' hy'
  have hxyz := add_le_add hxy hz'
  -- Rearrange LHS = dot3 a b + dot3 a b, RHS = normSq a + normSq b
  have rearrange6 : ∀ p1 p2 q1 q2 r1 r2 : R,
      ((p1 +ᵣ p2) +ᵣ (q1 +ᵣ q2)) +ᵣ (r1 +ᵣ r2) =
      ((p1 +ᵣ q1) +ᵣ r1) +ᵣ ((p2 +ᵣ q2) +ᵣ r2) := by
    intro p1 p2 q1 q2 r1 r2
    have pq : (p1 +ᵣ p2) +ᵣ (q1 +ᵣ q2) = (p1 +ᵣ q1) +ᵣ (p2 +ᵣ q2) := by
      rw [OrderedCommRing.add_assoc p1 p2 (q1 +ᵣ q2),
          ← OrderedCommRing.add_assoc p2 q1 q2,
          OrderedCommRing.add_comm p2 q1,
          OrderedCommRing.add_assoc q1 p2 q2,
          ← OrderedCommRing.add_assoc p1 q1 (p2 +ᵣ q2)]
    rw [pq]
    rw [OrderedCommRing.add_assoc (p1 +ᵣ q1) (p2 +ᵣ q2) (r1 +ᵣ r2),
        ← OrderedCommRing.add_assoc (p2 +ᵣ q2) r1 r2,
        OrderedCommRing.add_comm (p2 +ᵣ q2) r1,
        OrderedCommRing.add_assoc r1 (p2 +ᵣ q2) r2,
        ← OrderedCommRing.add_assoc (p1 +ᵣ q1) r1 ((p2 +ᵣ q2) +ᵣ r2)]
  have hlhs : ((a.x *ᵣ b.x +ᵣ a.x *ᵣ b.x) +ᵣ (a.y *ᵣ b.y +ᵣ a.y *ᵣ b.y)) +ᵣ
              (a.z *ᵣ b.z +ᵣ a.z *ᵣ b.z) = dot3 a b +ᵣ dot3 a b :=
    rearrange6 _ _ _ _ _ _
  have hrhs : ((a.x *ᵣ a.x +ᵣ b.x *ᵣ b.x) +ᵣ (a.y *ᵣ a.y +ᵣ b.y *ᵣ b.y)) +ᵣ
              (a.z *ᵣ a.z +ᵣ b.z *ᵣ b.z) = normSq a +ᵣ normSq b :=
    rearrange6 _ _ _ _ _ _
  rw [hlhs, hrhs] at hxyz
  -- Now normSq b + normSq b < dot3 a b + dot3 a b ≤ normSq a + normSq b
  have h2 : (normSq b +ᵣ normSq b) <ᵣ (normSq a +ᵣ normSq b) :=
    OrderedCommRing.lt_of_lt_of_le (add_lt_add h h) hxyz
  -- Cancel + normSq b on the right by adding -normSq b on the left
  have h3 := OrderedCommRing.add_lt_add_left h2 (-ᵣ (normSq b))
  have cancel : ∀ x y : R, (-ᵣ y) +ᵣ (x +ᵣ y) = x := by
    intro x y
    rw [OrderedCommRing.add_comm x y, ← OrderedCommRing.add_assoc,
        OrderedCommRing.add_left_neg, OrderedCommRing.zero_add]
  rw [cancel, cancel] at h3
  exact h3

/-- Iterate a parent map q : Fin n → Fin n. -/
def iterQ {n : Nat} (q : Fin n → Fin n) : Nat → Fin n → Fin n
  | 0, k => k
  | s + 1, k => iterQ q s (q k)

private theorem iterQ_succ_right {n : Nat} (q : Fin n → Fin n) (s : Nat) (k : Fin n) :
    iterQ q (s + 1) k = q (iterQ q s k) := by
  induction s generalizing k with
  | zero => rfl
  | succ s ih => exact ih (q k)

/-- If iterating q for s steps never hits `apex`, then normSq strictly increases along the path. -/
private theorem iterQ_normSq_strict {n : Nat} (v : Fin n → Vec3 R) (apex : Fin n)
    (q : Fin n → Fin n)
    (hasc : ∀ k : Fin n, k ≠ apex → normSq (v k) <ᵣ dot3 (v (q k)) (v k))
    (k : Fin n) (s : Nat)
    (hne : ∀ t, t < s → iterQ q t k ≠ apex) :
    ∀ t₁ t₂, t₁ < t₂ → t₂ ≤ s → normSq (v (iterQ q t₁ k)) <ᵣ normSq (v (iterQ q t₂ k)) := by
  intro t₁ t₂ h12 h2s
  induction t₂ with
  | zero => exact absurd h12 (Nat.not_lt_zero _)
  | succ t₂ ih =>
    have hstep : normSq (v (iterQ q t₂ k)) <ᵣ normSq (v (iterQ q (t₂ + 1) k)) := by
      rw [iterQ_succ_right]
      exact ascent_normSq_lt (v (q (iterQ q t₂ k))) (v (iterQ q t₂ k))
        (hasc (iterQ q t₂ k) (hne t₂ (Nat.lt_of_lt_of_le (Nat.lt_succ_self t₂) h2s)))
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h12) with
    | inl heq =>
      rw [heq]
      exact hstep
    | inr hlt =>
      exact OrderedCommRing.lt_trans (ih hlt (Nat.le_of_succ_le h2s)) hstep

/-- Pigeonhole helper: no injective map from Fin (m + 1) → Fin m. -/
private theorem not_inj_succ_fin : ∀ (m : Nat) (f : Fin (m + 1) → Fin m),
    (∀ i j, f i = f j → i = j) → False
  | 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | m + 1, f, hinj => by
    -- Build g : Fin (m + 1) → Fin m by swapping out f ⟨m + 1, _⟩
    let last : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
    let target : Fin (m + 1) := f last
    -- Map any x ≠ target in Fin (m + 1) to Fin m
    let shrink (x : Fin (m + 1)) (hx : x ≠ target) : Fin m :=
      if h : x.val < target.val then
        ⟨x.val, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ target.isLt)⟩
      else
        ⟨x.val - 1, by
          have hgt : target.val < x.val := by
            have hne : x.val ≠ target.val := fun heq => hx (Fin.ext heq)
            omega
          have := x.isLt
          omega⟩
    have shrink_inj : ∀ x y (hx : x ≠ target) (hy : y ≠ target),
        shrink x hx = shrink y hy → x = y := by
      intro x y hx hy hxy
      have hne_x : x.val ≠ target.val := fun heq => hx (Fin.ext heq)
      have hne_y : y.val ≠ target.val := fun heq => hy (Fin.ext heq)
      dsimp only [shrink] at hxy
      split at hxy <;> split at hxy
      · have hv := congrArg Fin.val hxy; dsimp only at hv; exact Fin.ext hv
      · have hv := congrArg Fin.val hxy; dsimp only at hv; omega
      · have hv := congrArg Fin.val hxy; dsimp only at hv; omega
      · have hv := congrArg Fin.val hxy; dsimp only at hv; exact Fin.ext (by omega)
    have hne_target : ∀ i : Fin (m + 1),
        f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ ≠ target := by
      intro i heq
      have := hinj ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ last heq
      have hv := congrArg Fin.val this
      dsimp only [last] at hv
      have := i.isLt
      omega
    let g : Fin (m + 1) → Fin m := fun i =>
      shrink (f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩) (hne_target i)
    apply not_inj_succ_fin m g
    intro i j hij
    have hfeq := shrink_inj _ _ (hne_target i) (hne_target j) hij
    have hidx := hinj _ _ hfeq
    have hv := congrArg Fin.val hidx
    dsimp only at hv
    exact Fin.ext hv

/-- Lemma 1 (Spanning-Tree Reduction for Mono-Unstable Polyhedra):
    For any n vertices v : Fin n → Vec3 R and distinguished vertex apex : Fin n,
    if every non-apex vertex k has an ascending neighbor q k with ⟨v (q k), v k⟩ > ⟨v k, v k⟩,
    then iterating q from ANY vertex k reaches `apex` in strictly fewer than n steps.
    In particular, the directed edges k → q k form a spanning tree rooted at `apex`. -/
theorem ascent_reaches_apex {n : Nat} (v : Fin n → Vec3 R) (apex : Fin n)
    (q : Fin n → Fin n)
    (hasc : ∀ k : Fin n, k ≠ apex → normSq (v k) <ᵣ dot3 (v (q k)) (v k))
    (k : Fin n) :
    ∃ s : Nat, s < n ∧ iterQ q s k = apex := by
  -- Proof by contradiction: if iterQ q t k ≠ apex for all t < n,
  -- then t ↦ iterQ q t k is injective from Fin (n + 1) → Fin n, impossible by pigeonhole!
  have hdec : ∀ m : Nat, (∃ s, s < m ∧ iterQ q s k = apex) ∨ (∀ t, t < m → iterQ q t k ≠ apex) := by
    intro m
    induction m with
    | zero => exact Or.inr (fun t ht => absurd ht (Nat.not_lt_zero _))
    | succ m ih =>
      cases ih with
      | inl hex =>
        let ⟨s, hs, heq⟩ := hex
        exact Or.inl ⟨s, Nat.lt_trans hs (Nat.lt_succ_self _), heq⟩
      | inr hall =>
        by_cases hm : iterQ q m k = apex
        · exact Or.inl ⟨m, Nat.lt_succ_self _, hm⟩
        · refine Or.inr (fun t ht => ?_)
          cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with
          | inl heq => rw [heq]; exact hm
          | inr hlt => exact hall t hlt
  cases hdec n with
  | inl hex => exact hex
  | inr hne =>
    exfalso
    have hstrict := iterQ_normSq_strict v apex q hasc k n hne
    apply not_inj_succ_fin n (fun i : Fin (n + 1) => iterQ q i.val k)
    intro i j hij
    by_cases hlt : i.val < j.val
    · have hns := hstrict i.val j.val hlt (Nat.le_of_lt_succ j.isLt)
      rw [hij] at hns
      exact absurd hns (OrderedCommRing.lt_irrefl _)
    · by_cases hgt : j.val < i.val
      · have hns := hstrict j.val i.val hgt (Nat.le_of_lt_succ i.isLt)
        rw [hij] at hns
        exact absurd hns (OrderedCommRing.lt_irrefl _)
      · exact Fin.ext (by omega)

end Algebra

end MonoUnstableSpanningTree

#print axioms MonoUnstableSpanningTree.ascent_normSq_lt
#print axioms MonoUnstableSpanningTree.ascent_reaches_apex

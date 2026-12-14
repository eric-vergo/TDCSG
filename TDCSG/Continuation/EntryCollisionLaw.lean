/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.StableStride

/-!
# Probability kernels with conditional loss of unit coordinates

A coordinate undergoes either a permutation or uniform averaging. A monoid homomorphism
selects the retained coordinates by the unit test. Loss at a product is the union of
the two loss sets, so the tensor of these kernels is itself a representation.
-/

@[expose] public section

noncomputable section

open Module Finset

namespace TDCSG.Continuation.EntryCollision

open StableStride

/-- Rational row-stochastic kernels forming a unital representation of the stride monoid. -/
structure Law (M X : Type) [Monoid M] [Fintype X] [DecidableEq X] where
  /-- Probability of moving from the first label to the second. -/
  mass : M → X → X → ℚ
  nonneg : ∀ n x y, 0 ≤ mass n x y
  total : ∀ n x, ∑ y, mass n x y = 1
  one : ∀ x y, mass 1 x y = if x = y then 1 else 0
  comp : ∀ n m x z, mass (n * m) x z = ∑ y, mass n x y * mass m y z

namespace Law

variable {M X Y : Type} [Monoid M] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Independent coordinates at the same stride. -/
def tensor (B : Law M X) (C : Law M Y) : Law M (X × Y) where
  mass n x y := B.mass n x.1 y.1 * C.mass n x.2 y.2
  nonneg _ _ _ := mul_nonneg (B.nonneg ..) (C.nonneg ..)
  total n x := by
    rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum, B.total, C.total, mul_one]
  one x y := by
    simp only [B.one, C.one, Prod.ext_iff]
    split_ifs <;> simp_all
  comp n m x z := by
    rw [B.comp, C.comp, Fintype.sum_prod_type, Fintype.sum_mul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_mul_mul_comm ..

/-- Relabel a kernel through a bijection. -/
def reindex (B : Law M X) (e : Y ≃ X) : Law M Y where
  mass n x y := B.mass n (e x) (e y)
  nonneg _ _ _ := B.nonneg ..
  total n x := (e.sum_comp (B.mass n (e x))).trans (B.total ..)
  one x y := by simp [B.one]
  comp n m x z := by
    rw [B.comp]
    exact (e.sum_comp fun y ↦ B.mass n (e x) y * B.mass m y (e z)).symm

section Local

variable {R S : Type} [CommMonoid R] [CommMonoid S] [Fintype Rˣ] [DecidableEq Rˣ]
  (f : M →* R) (g : M →* S)

open scoped Classical in
/-- The local coordinate survives exactly when both its own stride and the gate are units. -/
def prob (n : M) (x y : Rˣ) : ℚ :=
  if h : IsUnit (f n) ∧ IsUnit (g n) then
    if x * h.1.unit = y then 1 else 0
  else (Fintype.card Rˣ : ℚ)⁻¹

theorem prob_unit {n : M} (h : IsUnit (f n) ∧ IsUnit (g n)) (x y : Rˣ) :
    prob f g n x y = if x * h.1.unit = y then 1 else 0 := dite_eq_left h

theorem prob_lost {n : M} (h : ¬(IsUnit (f n) ∧ IsUnit (g n))) (x y : Rˣ) :
    prob f g n x y = (Fintype.card Rˣ : ℚ)⁻¹ := dite_eq_right h

theorem prob_total (n : M) (x : Rˣ) : ∑ y, prob f g n x y = 1 := by
  have hcard : (Fintype.card Rˣ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  by_cases h : IsUnit (f n) ∧ IsUnit (g n)
  · simp [prob_unit f g h]
  simp [prob_lost f g h, hcard]

theorem prob_column (n : M) (z : Rˣ) : ∑ y, prob f g n y z = 1 := by
  have hcard : (Fintype.card Rˣ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  by_cases h : IsUnit (f n) ∧ IsUnit (g n)
  · simp only [prob_unit f g h]
    exact (Equiv.sum_comp (Equiv.mulRight h.1.unit) (fun y ↦ if y = z then (1 : ℚ) else 0)).trans
      (by simp)
  simp [prob_lost f g h, hcard]

/-- A permutation while retained, the uniform kernel otherwise. -/
def coordinate : Law M Rˣ where
  mass := prob f g
  nonneg n x y := by unfold prob; split_ifs <;> positivity
  total := prob_total f g
  one x y := by
    have h : IsUnit (f 1) ∧ IsUnit (g 1) := by simp
    rw [prob_unit f g h, show h.1.unit = 1 by ext; simp, mul_one]
  comp n m x z := by
    have h : IsUnit (f (n * m)) ∧ IsUnit (g (n * m)) ↔
        (IsUnit (f n) ∧ IsUnit (g n)) ∧ (IsUnit (f m) ∧ IsUnit (g m)) := by
      simp only [map_mul, IsUnit.mul_iff]
      tauto
    by_cases hn : IsUnit (f n) ∧ IsUnit (g n)
    · by_cases hm : IsUnit (f m) ∧ IsUnit (g m)
      · have hnm := h.mpr ⟨hn, hm⟩
        have he : hnm.1.unit = hn.1.unit * hm.1.unit := by ext; simp
        rw [prob_unit f g hnm, he]
        simp only [prob_unit f g hn, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
        rw [prob_unit f g hm, mul_assoc]
      have hnm := mt h.mp (fun v ↦ hm v.2)
      simp only [prob_lost f g hnm, prob_lost f g hm, ← sum_mul, prob_total, one_mul]
    have hnm := mt h.mp (fun v ↦ hn v.1)
    simp only [prob_lost f g hnm, prob_lost f g hn, ← mul_sum, prob_column, mul_one]

end Local

/-- The operator on complex observables associated to the transition probabilities. -/
def op (B : Law M X) : M →* End ℂ (X → ℂ) where
  toFun n :=
    { toFun := fun f x ↦ ∑ y, (B.mass n x y : ℂ) * f y
      map_add' := by intros; ext x; simp [mul_add, sum_add_distrib]
      map_smul' := by
        intro c f
        funext x
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
        exact sum_congr rfl fun _ _ ↦ mul_left_comm .. }
  map_one' := by
    classical
    apply LinearMap.ext
    intro f
    funext x
    change ∑ y, (B.mass 1 x y : ℂ) * f y = f x
    simp [B.one, apply_ite Rat.cast, ite_mul]
  map_mul' n m := by
    apply LinearMap.ext
    intro f
    funext x
    change ∑ z, (B.mass (n * m) x z : ℂ) * f z =
      ∑ y, (B.mass n x y : ℂ) * ∑ z, (B.mass m y z : ℂ) * f z
    simp only [B.comp, Rat.cast_sum, Rat.cast_mul, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]

theorem op_single (B : Law M X) (n : M) (x y : X) :
    B.op n (Pi.single y 1) x = B.mass n x y := by
  change ∑ z, (B.mass n x z : ℂ) * (Pi.single y 1 : X → ℂ) z = _
  simp [Pi.single_apply]

end Law

end TDCSG.Continuation.EntryCollision

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.TorsionGraphLift
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Comparing component assignments by character orthogonality

Sum the standard character on the pairing between component labels
and vertex weights. In one order this counts assignments, in the other
it counts simultaneous relations. This also works over composite moduli.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.TorsionGraph

open Finset Fintype

/-- One variable per block of each of the three colours. -/
abbrev Labels (α β γ A : Type*) := (α → A) × (β → A) × (γ → A)

variable {V α β γ : Type*} (a : V → α) (b : V → β) (c : V → γ)

/-- The column variable is negated so all three signs agree. -/
abbrev Assignments (A : Type*) [AddCommGroup A] :=
  {x : Labels α β γ A // ∀ i, x.1 (a i) + x.2.1 (b i) + x.2.2 (c i) = 0}

private def split (A : Type*) [AddCommGroup A] :
    Assignments a b c (A × A) ≃ Assignments a b c A × Assignments a b c A where
  toFun x :=
    (⟨(fun i => (x.val.1 i).1, fun i => (x.val.2.1 i).1, fun i => (x.val.2.2 i).1),
      fun i => congrArg Prod.fst (x.property i)⟩,
     ⟨(fun i => (x.val.1 i).2, fun i => (x.val.2.1 i).2, fun i => (x.val.2.2 i).2),
      fun i => congrArg Prod.snd (x.property i)⟩)
  invFun x := ⟨(fun i => (x.1.val.1 i, x.2.val.1 i),
    fun i => (x.1.val.2.1 i, x.2.val.2.1 i), fun i => (x.1.val.2.2 i, x.2.val.2.2 i)),
    fun i => Prod.ext (x.1.property i) (x.2.property i)⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {n : ℕ}

private theorem orthogonal [NeZero n] {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (P : X → Prop) (f : X → Y → ZMod n)
    (ha : ∀ x y z, f x (y + z) = f x y + f x z)
    (hp : ∀ x, P x ↔ ∀ y, f x y = 0) :
    (∑ x, ∑ y, ZMod.stdAddChar (f x y)) = (Nat.card {x // P x} : ℂ) * card Y := by
  classical
  have he (x) : (∑ y, ZMod.stdAddChar (f x y)) = (if P x then 1 else 0) * card Y := by
    by_cases hx : P x
    · simp [hx, (hp x).mp hx]
    simp only [hx, ↓reduceIte, zero_mul]
    rw [hp] at hx
    push Not at hx
    obtain ⟨z, hz⟩ := hx
    have h := Equiv.sum_comp (Equiv.addLeft z) (fun y => ZMod.stdAddChar (f x y))
    simp only [Equiv.coe_addLeft, ha, AddChar.map_add_eq_mul, ← mul_sum] at h
    by_contra hne
    exact hz (ZMod.injective_stdAddChar (by rw [AddChar.map_zero_eq_one]
                                            exact (mul_eq_right₀ hne).mp h))
  simp_rw [he]
  rw [← sum_mul, sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

variable [Fintype V] [DecidableEq α] [DecidableEq β] [DecidableEq γ]

private def pairing (x : Labels α β γ (ZMod n)) (y : V → ZMod n) : ZMod n :=
  ∑ i, (x.1 (a i) + x.2.1 (b i) + x.2.2 (c i)) * y i

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
private theorem right (x : Labels α β γ (ZMod n)) :
    (∀ i, x.1 (a i) + x.2.1 (b i) + x.2.2 (c i) = 0) ↔ ∀ y, pairing a b c x y = 0 := by
  classical
  constructor
  · intro h y
    simp [pairing, h]
  · intro h i
    simpa [pairing, mul_ite] using h (fun j => if i = j then 1 else 0)

private theorem vanishes [Finite α] (x : α → ZMod n) (y : V → ZMod n)
    (h : y ∈ balanced a (ZMod n)) :
    ∑ i, x (a i) * y i = 0 := by
  let := Fintype.ofFinite α
  rw [← sum_fiberwise univ a (fun i => x (a i) * y i)]
  refine sum_eq_zero fun j _ => ?_
  have hj := h j
  simp only [eq_comm (a := j), ← sum_filter] at hj
  refine Eq.trans ?_ ((congrArg (x j * ·) hj).trans (mul_zero _))
  rw [mul_sum]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

private theorem left [Finite α] [Finite β] [Finite γ] (y : V → ZMod n) :
    y ∈ relations a b c (ZMod n) ↔ ∀ x, pairing a b c x y = 0 := by
  constructor
  · intro h x
    simp only [pairing, add_mul, sum_add_distrib, vanishes a _ _ h.1,
      vanishes b _ _ h.2.1, vanishes c _ _ h.2.2, add_zero]
  · intro h
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
    · simpa [pairing, ite_mul] using h (fun k => if j = k then 1 else 0, 0, 0)
    · simpa [pairing, ite_mul] using h (0, (fun k => if j = k then 1 else 0), 0)
    · simpa [pairing, ite_mul] using h (0, 0, fun k => if j = k then 1 else 0)

/-- Exact equality of the normalized sizes of the two kernels. -/
theorem dual_count [Fintype α] [Fintype β] [Fintype γ] (n : ℕ) [NeZero n] :
    Nat.card (Assignments a b c (ZMod n)) * n ^ card V =
      Nat.card (relations a b c (ZMod n)) * n ^ (card α + card β + card γ) := by
  classical
  have h₁ := orthogonal _ (pairing a b c (n := n))
    (by intros; simp [pairing, mul_add, sum_add_distrib]) (right a b c)
  have h₂ := orthogonal _ (fun y x => pairing a b c (n := n) x y)
    (by
      intro y x z
      unfold pairing
      rw [← sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← add_mul]
      congr 1
      ac_rfl) (left a b c)
  rw [sum_comm, h₂] at h₁
  have he := h₁.symm
  simp only [Labels, card_prod, card_fun, ZMod.card] at he
  rw [pow_add, pow_add, mul_assoc (n ^ card α)]
  exact_mod_cast he

private theorem product_count [Fintype α] [Fintype β] [Fintype γ] (p : ℕ) [NeZero p] :
    Nat.card (Assignments a b c (ZMod p × ZMod p)) * (p ^ 2) ^ card V =
      Nat.card (relations a b c (ZMod p)) ^ 2 * (p ^ 2) ^ (card α + card β + card γ) := by
  rw [Nat.card_congr (split a b c (ZMod p)), Nat.card_prod, ← pow_two]
  have h := congrArg (· ^ 2) (dual_count a b c p)
  have commute (k : ℕ) : (p ^ k) ^ 2 = (p ^ 2) ^ k := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  simp only [mul_pow, commute] at h
  exact h

omit [Fintype V] [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
/-- At equal group sizes, the product table always admits at least as many assignments. -/
theorem assignments_le [Finite V] [Finite α] [Finite β] [Finite γ] (p : ℕ) [NeZero p] :
    Nat.card (Assignments a b c (ZMod (p ^ 2))) ≤
      Nat.card (Assignments a b c (ZMod p × ZMod p)) := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  let := Fintype.ofFinite γ
  have hp := pow_ne_zero 2 (NeZero.ne p)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero (pow_ne_zero (card V) hp))
  rw [dual_count, product_count]
  exact Nat.mul_le_mul_right _ (count_le a b c p)

/-- The cyclic and product groups give equal counts precisely when every
mod-base relation lifts to the square. -/
theorem assignments_iff [Finite α] [Finite β] [Finite γ] (p : ℕ) [NeZero p] :
    Nat.card (Assignments a b c (ZMod (p ^ 2))) =
      Nat.card (Assignments a b c (ZMod p × ZMod p)) ↔
    Function.Surjective (reduction a b c p) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  let := Fintype.ofFinite γ
  have hp := pow_ne_zero 2 (NeZero.ne p)
  rw [← Nat.mul_left_inj (pow_ne_zero (card V) hp), dual_count, product_count,
    Nat.mul_left_inj (pow_ne_zero _ hp), count_iff]

end TDCSG.Physics.TorsionGraph

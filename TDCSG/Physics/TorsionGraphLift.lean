/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.DoublingMinorSeven
public import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index

/-!
# Lifting weights of three partitions modulo a square

The kernel of reduction on balanced weights is another copy of the
balanced weights modulo the base. The reduction map need not be onto.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.TorsionGraph

open Finset DoublingMinor

variable {V α β γ : Type*} [Fintype V] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  (a : V → α) (b : V → β) (c : V → γ)

/-- Weights summing to zero on every block. -/
def balanced (A : Type*) [AddCommGroup A] : AddSubgroup (V → A) where
  carrier := {y | ∀ j, (∑ i, if j = a i then y i else 0) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy j
    simpa only [Pi.add_apply, ← sum_filter, sum_add_distrib, add_zero] using
      congrArg₂ (· + ·) (hx j) (hy j)
  neg_mem' := by
    intro x hx j
    simpa only [Pi.neg_apply, ← sum_filter, sum_neg_distrib, neg_zero] using
      congrArg Neg.neg (hx j)

/-- Each of the three partitions imposes its own family of zero sums. -/
def relations (A : Type*) [AddCommGroup A] : AddSubgroup (V → A) :=
  balanced a A ⊓ (balanced b A ⊓ balanced c A)

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)

private theorem map_block (y : V → A) (j : α) :
    (∑ i, if j = a i then f (y i) else 0) = f (∑ i, if j = a i then y i else 0) := by
  simp [map_sum, apply_ite f]

theorem map_balanced {y : V → A} (h : y ∈ balanced a A) :
    f ∘ y ∈ balanced a B := by
  intro j
  simp only [Function.comp_apply]
  rw [map_block a f y, h j, map_zero]

private theorem of_map_balanced (hf : Function.Injective f) {y : V → A}
    (h : f ∘ y ∈ balanced a B) : y ∈ balanced a A := by
  intro j
  apply hf
  rw [← map_block, map_zero]
  exact h j

/-- Apply a homomorphism to every coefficient of a relation. -/
def changeWeights : relations a b c A →+ relations a b c B where
  toFun y := ⟨f ∘ y, map_balanced a f y.property.1,
    map_balanced b f y.property.2.1, map_balanced c f y.property.2.2⟩
  map_zero' := by ext; exact map_zero f
  map_add' x y := by ext; exact map_add f _ _

variable (p : ℕ) [NeZero p]

/-- Reduction of one coefficient modulo the base. -/
def reduce : ZMod (p ^ 2) →+ ZMod p :=
  (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)).toAddMonoidHom

omit [NeZero p] in
private theorem reduce_nat (n : ℕ) : reduce p n = n :=
  map_natCast (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) n

private def digit : ZMod p →+ ZMod (p ^ 2) :=
  ZMod.lift p ⟨{ toFun := fun x => (p : ZMod (p ^ 2)) * (x : ℤ)
                 map_zero' := by simp
                 map_add' := by simp [mul_add] }, by
    change (p : ZMod (p ^ 2)) * ((p : ℤ) : ZMod (p ^ 2)) = 0
    rw [Int.cast_natCast, ← pow_two, ← Nat.cast_pow, ZMod.natCast_self]⟩

omit [NeZero p] in
private theorem digit_nat (n : ℕ) : digit p n = ((p * n : ℕ) : ZMod (p ^ 2)) := by
  rw [← Int.cast_natCast, digit, ZMod.lift_coe]
  simp

private theorem digit_injective : Function.Injective (digit p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  rw [← x.natCast_zmod_val, digit_nat, ZMod.natCast_eq_zero_iff, pow_two] at hx
  rw [← x.natCast_zmod_val, ZMod.natCast_eq_zero_iff]
  exact (Nat.mul_dvd_mul_iff_left (NeZero.pos p)).mp hx

private theorem exact_digit (x : ZMod (p ^ 2)) :
    reduce p x = 0 ↔ ∃ t, digit p t = x := by
  constructor
  · rw [← x.natCast_zmod_val, reduce_nat, ZMod.natCast_eq_zero_iff]
    rintro ⟨n, hn⟩
    exact ⟨n, by rw [digit_nat, hn]⟩
  · rintro ⟨t, rfl⟩
    rw [← t.natCast_zmod_val, digit_nat, reduce_nat, Nat.cast_mul, ZMod.natCast_self, zero_mul]

/-- Reduction of simultaneous relations modulo the base. -/
def reduction := changeWeights a b c (reduce p)

private def kernelEquiv :
    relations a b c (ZMod p) ≃ (reduction a b c p).ker := by
  let g : relations a b c (ZMod p) → (reduction a b c p).ker :=
    fun y => ⟨changeWeights a b c (digit p) y, by
      apply Subtype.ext
      funext i
      exact (exact_digit p _).mpr ⟨y.val i, rfl⟩⟩
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · intro x y he
    apply Subtype.ext
    funext i
    exact digit_injective p (congrArg (fun z : (reduction a b c p).ker => z.val.val i) he)
  · intro z
    have h (i : V) : ∃ t, digit p t = z.val.val i := by
      apply (exact_digit p _).mp
      exact congrArg (fun y : relations a b c (ZMod p) => y.val i) z.property
    choose y hy using h
    have hz : digit p ∘ y = z.val.val := funext hy
    have hm : digit p ∘ y ∈ relations a b c (ZMod (p ^ 2)) := hz.symm ▸ z.val.property
    exact ⟨⟨y, of_map_balanced a _ (digit_injective p) hm.1,
      of_map_balanced b _ (digit_injective p) hm.2.1,
      of_map_balanced c _ (digit_injective p) hm.2.2⟩, Subtype.ext (Subtype.ext hz)⟩

/-- Missing lifts can only lower the count modulo the square. -/
theorem count_le :
    Nat.card (relations a b c (ZMod (p ^ 2))) ≤ Nat.card (relations a b c (ZMod p)) ^ 2 := by
  rw [← AddSubgroup.card_ker_mul_card_range (reduction a b c p),
    ← Nat.card_congr (kernelEquiv a b c p), pow_two (Nat.card _)]
  exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

/-- Squaring the mod-base count gives the count modulo its square
exactly when every relation lifts to the square. Primality is unnecessary. -/
theorem count_iff :
    Nat.card (relations a b c (ZMod (p ^ 2))) = Nat.card (relations a b c (ZMod p)) ^ 2 ↔
    Function.Surjective (reduction a b c p) := by
  rw [← AddSubgroup.card_ker_mul_card_range (reduction a b c p),
    ← Nat.card_congr (kernelEquiv a b c p), pow_two (Nat.card _),
    Nat.mul_right_inj Nat.card_pos.ne',
    AddSubgroup.card_eq_iff_eq_top, AddMonoidHom.range_eq_top]

omit [NeZero p] in
private theorem balanced_cast (z : V → ℤ) :
    (fun i => (z i : ZMod p)) ∈ balanced a (ZMod p) ↔
    ∀ j, (p : ℤ) ∣ block a z j := by
  simp [balanced, block, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_ite]

/-- If reduction misses a relation, no integral lift of that relation exists. -/
theorem obstruction (h : ¬Function.Surjective (reduction a b c p)) :
    ∃ y, Obstruction a b c p y := by
  unfold Function.Surjective at h
  push Not at h
  obtain ⟨x, hx⟩ := h
  let y : V → ℤ := fun i => (x.val i).val
  have hy : (fun i => (y i : ZMod p)) = x.val := by ext; simp [y]
  have hr : (fun i => (y i : ZMod p)) ∈ relations a b c (ZMod p) := hy.symm ▸ x.property
  refine ⟨y, (balanced_cast a p y).mp hr.1, (balanced_cast b p y).mp hr.2.1,
    (balanced_cast c p y).mp hr.2.2, ?_⟩
  rintro ⟨z, he, ha, hb, hc⟩
  apply hx ⟨fun i => (z i : ZMod (p ^ 2)),
    (balanced_cast a _ z).mpr (by simp [ha]), (balanced_cast b _ z).mpr (by simp [hb]),
    (balanced_cast c _ z).mpr (by simp [hc])⟩
  apply Subtype.ext
  rw [← hy]
  funext i
  change ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (z i : ZMod (p ^ 2)) = _
  rw [map_intCast, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact he i

end TDCSG.Physics.TorsionGraph

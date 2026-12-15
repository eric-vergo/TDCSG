/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.MarkerRateMass
import Mathlib.Tactic

/-! # Quantitative signed-rank converse for pure route markers -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.MarkerRate

open PairedLoss LossCirculation ZoomDecoder
open scoped ComplexOrder

variable {X I Y Z D : Type*} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [Fintype D]
  [DecidableEq I] [DecidableEq Z] [DecidableEq Y] [Nonempty I]

theorem pMin_nonneg (a : Bool → ℂ) : 0 ≤ pMin a := le_min (sq_nonneg _) (sq_nonneg _)

/-- Each signed combination has rank below the logical dimension, and
the rows missing a given label on both routes cannot carry the whole code. -/
theorem lower_of_signed_rank (lost : Bool → X → Bool) (kept : Bool → X → Y)
    (split : ∀ r, Function.Injective fun x ↦ (lost r x, kept r x)) (b : Bool)
    (small : (otherRows lost b).card ≤ Fintype.card I)
    (rank : ∀ t : ℂ, t * t = 1 →
      (lossBranch (lost false) (kept false) b +
        t • lossBranch (lost true) (kept true) b).rank < Fintype.card I)
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    (v : Bool → Z → ℂ) (hv : ∀ r, ∑ z, conj (v r z) * v r z = 1)
    (A : Matrix X I ℂ) (hA : Aᴴ * A = 1)
    (d : D → Matrix I (Z × Y) ℂ) (hd : ∑ i, (d i)ᴴ * d i = 1) :
    pMin a * overlap v ^ 2 * ((Fintype.card I : ℝ) - (otherRows lost b).card) ^ 2 ≤
      16 * (Fintype.card I : ℝ) ^ 2 * (Fintype.card I - 1 : ℝ) *
        infidelity lost kept a v A d := by
  let B (r : Bool) := lossBranch (lost r) (kept r) b * A
  have hr (t : ℂ) (ht : t * t = 1) : (B false + t • B true).rank < Fintype.card I := by
    unfold B
    rw [← Matrix.smul_mul, ← Matrix.add_mul]
    exact (rank_mul_le_left _ _).trans_lt (rank t ht)
  have hB (r : Bool) : (1 - (B r)ᴴ * B r).PosSemidef :=
    sector_contraction _ _ (split r) A hA b
  have h := signed_bound d hd v hv B hB (by simpa using hr 1 (by norm_num))
    (by simpa [sub_eq_add_neg] using hr (-1) (by norm_num))
  let E (r c : Bool) := defect (blocks d (v r) (lossBranch (lost r) (kept r) c * A))
  have hE (r : Bool) : pMin a * E r b ≤ ‖a r‖ ^ 2 * ∑ c, E r c := by
    have hp : pMin a ≤ ‖a r‖ ^ 2 := by
      cases r
      · exact min_le_left _ _
      · exact min_le_right _ _
    exact mul_le_mul hp
      (Finset.single_le_sum (f := E r) (fun _ _ ↦ defect_nonneg _) (Finset.mem_univ b))
      (defect_nonneg _) (sq_nonneg _)
  have hsum : pMin a * (E false b + E true b) ≤
      (Fintype.card I : ℝ) * infidelity lost kept a v A d := by
    rw [infidelity_eq d hd lost kept split a ha v hv A hA, Fintype.sum_bool, mul_add, add_comm]
    exact add_le_add (hE true) (hE false)
  have hk : 1 ≤ (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  have hc : 0 ≤ 16 * (Fintype.card I : ℝ) * (Fintype.card I - 1 : ℝ) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hk)
  have hmass := pow_le_pow_left₀ (sub_nonneg.mpr (show ((otherRows lost b).card : ℝ) ≤
    Fintype.card I by exact_mod_cast small)) (seen_mass lost kept split A hA b) 2
  calc
    _ ≤ pMin a * (overlap v ^ 2 * (matrixWeight (B false) + matrixWeight (B true)) ^ 2) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hmass (mul_nonneg (pMin_nonneg a) (sq_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_left h (pMin_nonneg a)
    _ = 16 * (Fintype.card I : ℝ) * (Fintype.card I - 1 : ℝ) *
        (pMin a * (E false b + E true b)) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hc
    _ = _ := by ring

open PairedLoss.Examples

/-- The two ranks of the unweighted label-one branches have bound nine. -/
theorem reflected_rank (t : ℂ) (ht : t * t = 1) :
    (lossBranch (lost false) (kept false) true +
      t • lossBranch (lost true) (kept true) true).rank ≤ 9 :=
  (rank_add_smul_le_of_orbit_cover lost kept true reflect
    (by intro x; exact (by decide : ∀ i, reflect (reflect i) = i) x)
    (by decide) (by decide) {25} (by decide) t ht).trans (by decide)

/-- At dimension ten, the swapped 27-row model loses at least a quadratic
amount of entanglement fidelity for every isometry and complete joint decoder. -/
theorem lower (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    (v : Bool → Z → ℂ) (hv : ∀ r, ∑ z, conj (v r z) * v r z = 1)
    (A : Matrix (Fin 27) (Fin 10) ℂ) (hA : Aᴴ * A = 1)
    (d : D → Matrix (Fin 10) (Z × Fin 27) ℂ) (hd : ∑ i, (d i)ᴴ * d i = 1) :
    pMin a * overlap v ^ 2 / 14400 ≤ infidelity lost kept a v A d := by
  have hj (r : Bool) : Function.Injective fun x ↦ (lost r x, kept r x) := by
    intro x y h
    have he := congrArg Prod.snd h
    cases r
    · exact he
    · have hi : Function.Involutive reflect := (by decide : ∀ i, reflect (reflect i) = i)
      exact hi.injective he
  have h := lower_of_signed_rank lost kept hj true (by decide)
    (fun t ht ↦ (reflected_rank t ht).trans_lt (by decide)) a ha v hv A hA d hd
  norm_num [show (otherRows lost true).card = 9 by decide] at h
  linarith only [h]

end TDCSG.Physics.MarkerRate

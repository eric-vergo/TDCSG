/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.PairedLossRecovery
import Mathlib.Tactic

/-! # An exact 27-row model of the reflected core -/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.PairedLoss.Examples

/-- The four cells occupy consecutive blocks of sizes 9, 8, 8 and 2. -/
def lost (r : Bool) (x : Fin 27) : Bool :=
  if r then decide ((9 ≤ x.val ∧ x.val < 17) ∨ 25 ≤ x.val) else decide (17 ≤ x.val)

/-- Reverse the first cell and the last cell, and exchange the two middle cells. -/
def reflect (x : Fin 27) : Fin 27 :=
  ⟨if x.val < 9 then 8 - x.val else if x.val < 17 then x.val + 8
    else if x.val < 25 then x.val - 8 else 51 - x.val, by split_ifs <;> omega⟩

/-- Use the row index on the false route and its reflected index on the true route. -/
def kept (r : Bool) (x : Fin 27) : Fin 27 := if r then reflect x else x

private theorem reflect_reflect (x : Fin 27) : reflect (reflect x) = x :=
  (by decide : ∀ i : Fin 27, reflect (reflect i) = i) x

private theorem transpose (r : Bool) (x : Fin 27) : lost (!r) (reflect x) = lost r x :=
  (by decide : ∀ (b : Bool) (i : Fin 27), lost (!b) (reflect i) = lost b i) r x

/-- All 27 rows survive the first two rounds at the dimension-nine bound. -/
theorem core_card : (core lost 9 2).card = 27 := by decide

variable {I P D : Type*} [Fintype I] [Fintype P] [Fintype D] [DecidableEq I]

/-- Exact recovery on the 27-row model has logical dimension at most nine. -/
theorem card_le_nine (a : Bool → ℂ) (ha : ∀ b, a b ≠ 0)
    (encode : P → Matrix (Fin 27) I ℂ) (decode : D → Matrix I (Fin 27) ℂ)
    (complete : ∑ d, (decode d)ᴴ * decode d = 1)
    (exact : CrossCell.Exact lost kept a encode decode) : Fintype.card I ≤ 9 := by
  let S := core lost 9 0
  let R (x : S) : S := ⟨reflect x, by simp [S, core]⟩
  let u : S := ⟨25, by simp [S, core]⟩
  have hinj (r : Bool) : Function.Injective fun x ↦ (lost r x, kept r x) := by
    intro x y h
    have hkeep := congrArg Prod.snd h
    cases r
    · exact hkeep
    · exact Function.Involutive.injective reflect_reflect hkeep
  have hpair (x : S) (hf : lost false x = true) (ht : lost true x = true) : x = u ∨ x = R u := by
    have h := (by decide : ∀ x : Fin 27, lost false x = true →
      lost true x = true → x = 25 ∨ x = reflect 25) x hf ht
    exact h.imp Subtype.ext Subtype.ext
  exact card_le_of_core_reflection lost kept true 9 0 hinj R
    (fun x ↦ Subtype.ext (reflect_reflect x))
    (fun r x ↦ transpose r x) (fun x ↦ reflect_reflect x) u hpair (by decide) (by decide)
    a ha encode decode complete exact

private def owner (x : Fin 27) : Option (Fin 9) :=
  if h : 9 ≤ x.val ∧ x.val < 17 then some ⟨x.val - 9, by omega⟩
  else if h : 17 ≤ x.val ∧ x.val < 25 then some ⟨x.val - 17, by omega⟩
  else if x.val = 0 ∨ x.val = 8 ∨ 25 ≤ x.val then some 8 else none

private theorem owner_reflect (x : Fin 27) : owner (reflect x) = owner x :=
  (by decide : ∀ i : Fin 27, owner (reflect i) = owner i) x

/-- Eight equal two-row columns and one equal four-row column attain nine. -/
theorem exact_nine (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) :
    ∃ A : Matrix (Fin 27) (Fin 9) ℂ, Aᴴ * A = 1 ∧
      ∃ decode : Bool ⊕ Fin 27 → Matrix (Fin 9) (Fin 27) ℂ,
        (∑ d, (decode d)ᴴ * decode d = 1) ∧
          CrossCell.Exact lost kept a (fun _ : Unit ↦ A) decode := by
  let w : ℂ := (Real.sqrt (1 / 2 : ℝ) : ℝ)
  have hw : conj w * w = (1 / 2 : ℂ) := by
    have h := congrArg (fun x : ℝ ↦ (x : ℂ))
      (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2))
    simpa [w] using h
  let weight (i : Fin 9) := if i = 8 then (1 / 2 : ℂ) else w
  apply exact_of_balanced_reflection lost kept reflect reflect_reflect (transpose false)
    reflect_reflect Function.injective_id owner owner_reflect weight _ a ha
  intro b i
  have hc := (by decide : ∀ (b : Bool) (i : Fin 9),
    (Finset.univ.filter fun x ↦ lost false x = b ∧ owner x = some i).card =
      if i = 8 then 2 else 1) b i
  rw [hc]
  by_cases hi : i = 8
  · simp only [weight, hi, ite_true]
    rw [map_div₀, map_one, map_ofNat]
    norm_num
  · simp [weight, hi, hw]

/-- A three-edge path of erased fibres. -/
def shortPath (r : Bool) (x : Fin 3) : Bool :=
  if r then decide (x ≠ 0) else decide (x = 2)

/-- One pruning round can leave a row that vanishes in the next round. -/
theorem successive_peels : (core shortPath 1 1).card = 1 ∧ (core shortPath 1 2).card = 0 :=
  by decide

/-- A variant with two fixed rows, instead of one exchanged pair, in the last cell. -/
def reflectMiddle (x : Fin 27) : Fin 27 :=
  if 9 ≤ x.val ∧ x.val < 25 then reflect x else x

/-- Pack the reflected index on the true route of the fixed-cell variant. -/
def keptMiddle (r : Bool) (x : Fin 27) : Fin 27 :=
  if r then reflectMiddle x else x

private def ownerTen (x : Fin 27) : Option (Fin 10) :=
  if h : 9 ≤ x.val ∧ x.val < 17 then some ⟨x.val - 9, by omega⟩
  else if h : 17 ≤ x.val ∧ x.val < 25 then some ⟨x.val - 17, by omega⟩
  else if x.val = 0 ∨ x.val = 25 then some 8
  else if x.val = 1 ∨ x.val = 26 then some 9 else none

/-- With the same loss table and only the off-diagonal cells exchanged,
two additional two-row columns give dimension ten. -/
theorem exact_ten_without_swap (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) :
    ∃ A : Matrix (Fin 27) (Fin 10) ℂ, Aᴴ * A = 1 ∧
      ∃ decode : Bool ⊕ Fin 27 → Matrix (Fin 10) (Fin 27) ℂ,
        (∑ d, (decode d)ᴴ * decode d = 1) ∧
          CrossCell.Exact lost keptMiddle a (fun _ : Unit ↦ A) decode := by
  have hR (x : Fin 27) : reflectMiddle (reflectMiddle x) = x :=
    (by decide : ∀ i : Fin 27, reflectMiddle (reflectMiddle i) = i) x
  have htranspose (x : Fin 27) : lost true (reflectMiddle x) = lost false x :=
    (by decide : ∀ i : Fin 27, lost true (reflectMiddle i) = lost false i) x
  have hinvariant (x : Fin 27) : ownerTen (reflectMiddle x) = ownerTen x :=
    (by decide : ∀ i : Fin 27, ownerTen (reflectMiddle i) = ownerTen i) x
  let w : ℂ := (Real.sqrt (1 / 2 : ℝ) : ℝ)
  have hw : conj w * w = (1 / 2 : ℂ) := by
    have h := congrArg (fun x : ℝ ↦ (x : ℂ))
      (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2))
    simpa [w] using h
  apply exact_of_balanced_reflection lost keptMiddle reflectMiddle hR htranspose hR
    Function.injective_id ownerTen hinvariant (fun _ ↦ w) _ a ha
  intro b i
  have hc := (by decide : ∀ (b : Bool) (i : Fin 10),
    (Finset.univ.filter fun x ↦ lost false x = b ∧ ownerTen x = some i).card = 1) b i
  simp [hc, hw]

end TDCSG.Physics.PairedLoss.Examples

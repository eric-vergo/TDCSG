/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.FixedEdge
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Recovering an unordered mixture from the doubling gaps

The base wiring and its two single-repetition readings determine the
elementary symmetric polynomials when the total weight is nonzero.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.MixtureRecovery

open Tetrahedron (Colour)
open Tetrahedron.Colour DoublingTensor TorsionGraph TorsionSigned FixedEdge

/-- Equality of the weights with multiplicity, allowing a permutation of colours. -/
def SameWeights (w z : Colour → ℚ) : Prop := ∃ σ : Equiv.Perm Colour, w = z ∘ σ

variable (w z : Colour → ℚ)

theorem energy_add_pairs : energy w + 2 * pairs w = total w ^ 2 := by
  unfold energy pairs total
  ring

theorem energy_pos (hw : triple w ≠ 0) : 0 < energy w := by
  have h : w row ≠ 0 := fun h => hw (by simp [triple, h])
  unfold energy
  positivity

theorem invariants_perm (σ : Equiv.Perm Colour) :
    total (w ∘ σ) = total w ∧ energy (w ∘ σ) = energy w ∧
      triple (w ∘ σ) = triple w := by
  obtain ⟨i, rfl⟩ := perm_surjective σ
  have h : Equiv.swap row column difference = difference := rfl
  fin_cases i <;> simp [perm, swap, turn, total, energy, triple, h, add_comm, add_left_comm,
    add_assoc, mul_comm, mul_left_comm]

private theorem pair_match {a b x y : ℚ} (hs : a + b = x + y) (hp : a * b = x * y) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  have h : (a - x) * (a - y) = 0 := by linear_combination a * hs - hp
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl ⟨sub_eq_zero.mp h, by linarith⟩
  · exact Or.inr ⟨sub_eq_zero.mp h, by linarith⟩

/-- Over the rationals, the sum, sum of squares and product determine
the weights with all multiplicities. -/
theorem sameWeights_iff :
    SameWeights w z ↔ total w = total z ∧ energy w = energy z ∧ triple w = triple z := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact invariants_perm z σ
  rintro ⟨hs, he, hp⟩
  have ht : pairs w = pairs z := by
    have hw := energy_add_pairs w
    have hz := energy_add_pairs z
    rw [hs, he] at hw
    linarith
  have h : (w row - z row) * (w row - z column) * (w row - z difference) = 0 := by
    unfold total at hs
    unfold pairs at ht
    unfold triple at hp
    linear_combination (w row)^2 * hs - (w row) * ht + hp
  obtain ⟨k, hk⟩ : ∃ k, w row = z k := by
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact ⟨row, sub_eq_zero.mp h⟩
      exact ⟨column, sub_eq_zero.mp h⟩
    exact ⟨difference, sub_eq_zero.mp h⟩
  let σ := Equiv.swap row k
  let v := z ∘ σ
  have hrow : w row = v row := by simpa [v, σ] using hk
  obtain ⟨hsv, hev, _⟩ := invariants_perm z σ
  have hsum : w column + w difference = v column + v difference := by
    have h := hs.trans hsv.symm
    unfold total at h
    linarith
  have hprod : w column * w difference = v column * v difference := by
    have h := he.trans hev.symm
    unfold energy at h
    rw [hrow] at h
    linear_combination (v column + v difference + w column + w difference) * hsum / 2 - h / 2
  rcases pair_match hsum hprod with h | h
  · exact ⟨σ, funext fun k => by
      cases k
      · exact hrow
      · exact h.1
      exact h.2⟩
  exact ⟨(Equiv.swap column difference).trans σ, funext fun k => by
    cases k
    · exact hrow
    · exact h.1
    exact h.2⟩

/-- A row edge and a column edge give the two classes of single repetitions. -/
def rowEdge : Edge 2 := .inr (0, 0)

/-- A marked edge of the sixfold colour. -/
def columnEdge : Edge 2 := .inr (1, 0)

/-- A difference edge, distinct from the row edge. -/
def differenceEdge : Edge 2 := .inr (3, 0)

theorem original_row : original rowEdge = row := rfl
theorem original_column : original columnEdge = column := rfl
theorem original_difference : original differenceEdge = difference := rfl

variable (H : Type*) [Fintype H] [Nonempty H]

/-- Base, column repetition and row repetition, in that order. -/
def singleReadings (w : Colour → ℚ) : ℚ × ℚ × ℚ :=
  (gap wiring H w, gap (double wiring columnEdge) H w, gap (double wiring rowEdge) H w)

/-- The three observations are the weighted sum, energy and pair sum. -/
theorem singleReadings_eq :
    singleReadings H w = (84 * triple w ^ 5 * total w,
      4116 * triple w ^ 5 * energy w, 4116 * triple w ^ 5 * pairs w) := by
  simp [singleReadings, gap_eq, double_eq, original_column, original_row]

private theorem scalar_eq {x y u v : ℚ} (h : 0 ≠ x)
    (h₁ : u * x = v * y) (h₂ : u * x ^ 2 = v * y ^ 2) (hu : u ≠ 0) :
    x = y ∧ u = v := by
  have hxy : (u * x) * x = (u * x) * y := by
    rw [show u * x * x = u * x ^ 2 by ring, h₂, h₁]
    ring
  have hxy := mul_left_cancel₀ (mul_ne_zero hu (Ne.symm h)) hxy
  exact ⟨hxy, mul_right_cancel₀ (Ne.symm h) (h₁.trans (by rw [hxy]))⟩

/-- Exact equality criterion for all the single-repetition data.
At zero sum the entire data reduce to one signed scalar. -/
theorem singleReadings_iff (hw : triple w ≠ 0) (hz : triple z ≠ 0) :
    singleReadings H w = singleReadings H z ↔
      if total w = 0 then total z = 0 ∧ triple w ^ 5 * energy w = triple z ^ 5 * energy z
      else SameWeights w z := by
  have h84 : (84 : ℚ) ≠ 0 := by norm_num
  have h4116 : (4116 : ℚ) ≠ 0 := by norm_num
  rw [singleReadings_eq, singleReadings_eq]
  simp only [Prod.mk.injEq, mul_assoc (84 : ℚ), mul_assoc (4116 : ℚ), mul_right_inj' h84,
    mul_right_inj' h4116]
  have hw₁ := pow_ne_zero 5 hw
  have hz₁ := pow_ne_zero 5 hz
  by_cases hs : total w = 0
  · rw [ite_eq_left hs]
    simp only [hs, mul_zero, zero_eq_mul, hz₁, false_or]
    constructor
    · exact fun h => ⟨h.1, h.2.1⟩
    rintro ⟨ht, he⟩
    have h₁ := energy_add_pairs w
    have h₂ := energy_add_pairs z
    rw [hs, zero_pow (by decide)] at h₁
    rw [ht, zero_pow (by decide)] at h₂
    refine ⟨ht, he, ?_⟩
    linear_combination he / (-2) + triple w ^ 5 * h₁ / 2 - triple z ^ 5 * h₂ / 2
  rw [ite_eq_right hs, sameWeights_iff]
  constructor
  · rintro ⟨hs₁, he, hp⟩
    have h₂ : triple w ^ 5 * total w ^ 2 = triple z ^ 5 * total z ^ 2 := by
      rw [← energy_add_pairs, ← energy_add_pairs]
      linear_combination he + 2 * hp
    obtain ⟨ht, hm⟩ := scalar_eq (Ne.symm hs) hs₁ h₂ hw₁
    exact ⟨ht, mul_left_cancel₀ hw₁ (he.trans (by rw [hm])),
      (show Odd (5 : ℕ) by decide).pow_injective hm⟩
  rintro ⟨ht, he, hp⟩
  have h₁ := energy_add_pairs w
  have h₂ := energy_add_pairs z
  rw [ht, he] at h₁
  have h : pairs w = pairs z := by linarith
  rw [ht, he, hp, h]
  exact ⟨rfl, rfl, rfl⟩

/-- Measuring every single repetition adds no information beyond these two positions. -/
theorem all_single_eq_iff :
    (gap wiring H w = gap wiring H z ∧
      ∀ j, gap (double wiring j) H w = gap (double wiring j) H z) ↔
      singleReadings H w = singleReadings H z := by
  simp only [singleReadings, Prod.mk.injEq]
  constructor
  · exact fun h => ⟨h.1, h.2 columnEdge, h.2 rowEdge⟩
  rintro ⟨h₀, hc, hr⟩
  refine ⟨h₀, fun j => ?_⟩
  simp only [double_eq, original_column, ↓reduceIte] at hc
  simp only [double_eq, original_row, reduceCtorEq, ↓reduceIte] at hr
  rw [double_eq, double_eq]
  split
  · exact hc
  exact hr

end TDCSG.Physics.MixtureRecovery

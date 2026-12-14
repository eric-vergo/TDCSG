/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.RecordRadiusPhase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Three cyclic records with a complex overlap

The Fourier probabilities reconstruct the oriented record overlap `z`. Repeating
one letter replaces it by `z ^ k`; the heaviest Fourier probability determines
the sharp guaranteed fidelity. Its value can depend on the phase of `z`.
-/

@[expose] public noncomputable section

open scoped ComplexConjugate

namespace TDCSG.Physics.RecordRadius

/-- Three characters of the cyclic group of order three. -/
def triad (j i : Fin 3) : ℂ :=
  if j = 0 ∨ i = 0 then 1 else
    if j = i then ⟨-1 / 2, √3 / 2⟩ else ⟨-1 / 2, -(√3 / 2)⟩

theorem triad_norm (j i : Fin 3) : ‖triad j i‖ = 1 := by
  have h : ‖triad j i‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    unfold triad
    split
    · simp
    split <;> dsimp <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  nlinarith [norm_nonneg (triad j i)]

theorem triad_orthogonal (i k : Fin 3) :
    ∑ j, conj (triad j i) * triad j k = if i = k then (Fintype.card (Fin 3) : ℂ) else 0 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  fin_cases i <;> fin_cases k <;> apply Complex.ext <;>
    norm_num [Fin.sum_univ_three, triad, Complex.mul_re, Complex.mul_im] <;> nlinarith

/-- Fourier weights parametrized by the oriented overlap. -/
def triadWeight (z : ℂ) (j : Fin 3) : ℝ := (1 + 2 * (conj (triad j 1) * z).re) / 3

theorem triadWeight_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (j : Fin 3) :
    0 ≤ triadWeight z j := by
  have h := (Complex.abs_re_le_norm (conj (triad j 1) * z)).trans
    (show ‖conj (triad j 1) * z‖ ≤ 1 / 2 by simpa [triad_norm] using hz)
  unfold triadWeight
  linarith [(abs_le.mp h).1]

theorem triadWeight_sum (z : ℂ) : ∑ j, triadWeight z j = 1 := by
  norm_num [triadWeight, Fin.sum_univ_three, triad, Complex.mul_re]
  ring

theorem triadWeight_moment (z : ℂ) : ∑ j, (triadWeight z j : ℂ) * triad j 1 = z := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  apply Complex.ext <;>
    norm_num [triadWeight, Fin.sum_univ_three, triad, Complex.mul_re, Complex.mul_im]
  · ring
  · linear_combination z.im / 3 * h

/-- Worst-input optimum for the three-letter family with overlap `z ^ k`. -/
theorem triad_optimal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) {k : ℕ} (hk : 0 < k) (a : Fin 3)
    (ha : ∀ j, triadWeight (z ^ k) j ≤ triadWeight (z ^ k) a) {e : H} (he : ‖e‖ = 1) :
    IsGreatest {s : ℝ | ∃ v : Fin 3 → H, (∀ i, ‖v i‖ ≤ 1) ∧
      ∀ p : Fin 3 → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
        s ≤ phaseFidelity triad (triadWeight (z ^ k)) v p} (triadWeight (z ^ k) a) := by
  have h : ‖z ^ k‖ ≤ 1 / 2 := by
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) (by linarith : ‖z‖ ≤ 1) hk.ne').trans hz
  exact phase_optimal _ _ a triad_norm triad_orthogonal (triadWeight_nonneg h) ha he

private theorem triad_entry (j i k : Fin 3) :
    conj (triad j i) * triad j k =
      if i = k then 1 else if k = i + 1 then triad j 1 else conj (triad j 1) := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  fin_cases i <;> fin_cases k <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [triad, Complex.mul_re, Complex.mul_im] <;> nlinarith

/-- The record Gram matrix is circulant with first row `(1, z, conj z)`. -/
theorem triad_gram (z : ℂ) (i k : Fin 3) :
    ∑ j, (triadWeight z j : ℂ) * (conj (triad j i) * triad j k) =
      if i = k then 1 else if k = i + 1 then z else conj z := by
  simp_rw [triad_entry]
  split
  · simp [*, ← Complex.ofReal_sum, triadWeight_sum]
  split
  · simpa [*] using triadWeight_moment z
  simpa [*, map_sum] using congrArg (conj : ℂ → ℂ) (triadWeight_moment z)

/-- The weights at `z ^ n` give the entrywise powers of the original Gram matrix. -/
theorem triad_repeat (z : ℂ) (i k : Fin 3) (n : ℕ) :
    ∑ j, (triadWeight (z ^ n) j : ℂ) * (conj (triad j i) * triad j k) =
      (∑ j, (triadWeight z j : ℂ) * (conj (triad j i) * triad j k)) ^ n := by
  rw [triad_gram, triad_gram]
  split_ifs <;> simp

/-- On the real diameter the dominant mode switches at zero. -/
theorem triad_real (x : ℝ) : IsGreatest (Set.range (triadWeight x))
    (max ((1 + 2 * x) / 3) ((1 - x) / 3)) := by
  have h (j : Fin 3) :
      triadWeight x j = if j = 0 then (1 + 2 * x) / 3 else (1 - x) / 3 := by
    fin_cases j <;> norm_num [triadWeight, triad, Complex.mul_re] <;> ring
  constructor
  · rcases le_total ((1 + 2 * x) / 3) ((1 - x) / 3) with ha | ha
    · exact ⟨1, by simp [h, max_eq_right ha]⟩
    exact ⟨0, by simp [h, max_eq_left ha]⟩
  · rintro _ ⟨j, rfl⟩
    rw [h]
    split
    · exact le_max_left _ _
    exact le_max_right _ _

/-- The three repeated pairs of trine letters retain fidelity one half. -/
theorem trine_two {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : H} (he : ‖e‖ = 1) :
    IsGreatest {s : ℝ | ∃ v : Fin 3 → H, (∀ i, ‖v i‖ ≤ 1) ∧
      ∀ p : Fin 3 → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
        s ≤ phaseFidelity triad (triadWeight ((-1 / 2) ^ 2)) v p} (1 / 2) := by
  have hz : ‖(-1 / 2 : ℂ)‖ ≤ 1 / 2 := by norm_num
  have hm (j : Fin 3) : triadWeight ((-1 / 2) ^ 2) j ≤ triadWeight ((-1 / 2) ^ 2) 0 := by
    fin_cases j <;> norm_num [triadWeight, triad, Complex.mul_re, pow_two]
  have h := triad_optimal hz (by decide : 0 < 2) 0 hm he
  rwa [show triadWeight ((-1 / 2) ^ 2) 0 = 1 / 2 by
    norm_num [triadWeight, triad, Complex.mul_re, pow_two]] at h

/-- Allowing all nine independent pairs of trine letters gives one quarter. -/
theorem trine_joint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : H} (he : ‖e‖ = 1) :
    let q := triadWeight (-1 / 2)
    IsGreatest {s : ℝ | ∃ v : Fin 3 × Fin 3 → H, (∀ i, ‖v i‖ ≤ 1) ∧
      ∀ p : Fin 3 × Fin 3 → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
        s ≤ phaseFidelity (fun (j : Fin 3 × Fin 3) i ↦ triad j.1 i.1 * triad j.2 i.2)
          (fun j ↦ q j.1 * q j.2) v p} (1 / 4) := by
  have hz : ‖(-1 / 2 : ℂ)‖ ≤ 1 / 2 := by norm_num
  have hm (j : Fin 3) : triadWeight (-1 / 2) j ≤ triadWeight (-1 / 2) 1 := by
    fin_cases j <;> norm_num [triadWeight, triad, Complex.mul_re]
  have h := phase_product triad triad _ _ 1 1 triad_norm triad_norm triad_orthogonal
    triad_orthogonal (triadWeight_nonneg hz) (triadWeight_nonneg hz) hm hm he
  rwa [show triadWeight (-1 / 2) 1 * triadWeight (-1 / 2) 1 = 1 / 4 by
    norm_num [triadWeight, triad, Complex.mul_re]] at h

end TDCSG.Physics.RecordRadius

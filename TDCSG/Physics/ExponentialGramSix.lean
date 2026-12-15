/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ExponentialGram
import TDCSG.Continuation.FiniteClockZeros

/-! # Six real exponentials, irrationality version

The two frequency lists can differ. The finite clock zero bound extends a
vanishing signed sum from sufficiently many columns to all real arguments.
Gram positivity then tests the original locations.
-/

@[expose] public noncomputable section

open TDCSG.Continuation.FiniteClock

namespace TDCSG.Physics.ExponentialGram

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ} {T : ℝ}

/-- More than twice as many distinct columns as rows detect every nonzero integer vector. -/
theorem columns_separate (hT : 0 < T) (hi : Function.Injective x) (hj : Function.Injective y)
    (hc : 2 * Fintype.card ι < Fintype.card κ) (a : ι → ℤ)
    (ha : ∀ j, ∑ i, (a i : ℝ) * Real.exp (T * x i * y j) = 0) : a = 0 := by
  classical
  have hp : 2 * (Finset.univ : Finset ι).card < (Finset.univ.image y).card := by
    simpa only [Finset.card_image_of_injective _ hj, Finset.card_univ] using hc
  have hz (r : ℝ) :
      expSum ∅ (fun _ : ι ↦ 0) x r =
        expSum Finset.univ (fun i ↦ (a i : ℝ)) (fun i ↦ T * x i) r := by
    refine expSum_eq (fun _ _ ↦ le_rfl) hp ?_ r
    intro u hu
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
    simpa [expSum] using (ha j).symm
  apply symmetric_columns_separate hT hi
  intro j
  simpa [expSum] using (hz (x j)).symm

/-- The rectangular height bound uses only distinct locations on both sides. -/
theorem card_le_rect {t D : ℕ} (ht : 0 < t) (hD : 0 < D) (hd : D ≤ 2 ^ t)
    (hT : 0 < T) (he : Real.exp T ≤ 2 ^ t)
    (hi : Function.Injective x) (hj : Function.Injective y)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ j, |y j| ≤ 1)
    (hc : 2 * Fintype.card ι < Fintype.card κ)
    (hz : ∀ i j, ∃ z : ℤ, (D : ℝ) * Real.exp (T * x i * y j) = z) :
    Fintype.card ι ≤ 56 * t := by
  by_cases h : ∃ j, y j ≠ 0
  · exact card_le_of_separates ht hD hd hT he hi hx hy h hz (columns_separate hT hi hj hc)
  · push Not at h
    have := Fintype.card_le_one_iff.mpr fun i j ↦ hj ((h i).trans (h j).symm)
    omega

/-- Real six exponentials, with an irrationality conclusion. The two lists need
only be rationally independent separately. -/
theorem six_exponentials {v : Fin 3 → ℝ} {w : Fin 2 → ℝ} {t : ℝ} (ht : 0 < t)
    (hv : LinearIndependent ℚ v) (hw : LinearIndependent ℚ w) :
    ∃ i j, Irrational (Real.exp (t * v i * w j)) := by
  by_contra! hr
  obtain ⟨K, hK, h⟩ := grid_heights ht hr
  let N := 112 * K + 1
  have hN : 0 < N := by unfold N; omega
  have hm : 0 < N ^ 2 := by positivity
  have hn : 0 < 2 * N ^ 3 := by positivity
  obtain ⟨D, T, hD, hd, hT, he, hz⟩ := h _ _ hm hn
  have hc : 2 * Fintype.card (Fin 3 → Fin (N ^ 2)) <
      Fintype.card (Fin 2 → Fin (2 * N ^ 3)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    nlinarith [show 0 < N ^ 6 by positivity]
  have hb := card_le_rect (by positivity) hD hd hT he (grid_injective hv hm)
    (grid_injective hw hn) (grid_le v hm) (grid_le w hn) hc hz
  simp only [Fintype.card_fun, Fintype.card_fin] at hb
  have hlt : 112 * K < N := by unfold N; omega
  exact hb.not_gt (by nlinarith [mul_lt_mul_of_pos_right hlt (by positivity : 0 < N ^ 5)])

/-- For a geometric progression, the first four values suffice. -/
theorem irrational_pow_le_three {u t : ℝ} (ht : 0 < t)
    (hu : LinearIndependent ℚ ![(1 : ℝ), u, u ^ 2]) :
    ∃ j : ℕ, j ≤ 3 ∧ Irrational (Real.exp (t * u ^ j)) := by
  obtain ⟨i, j, hij⟩ := six_exponentials ht hu (hu.comp _ (Fin.castSucc_injective 2))
  have h (k : Fin 3) : ![(1 : ℝ), u, u ^ 2] k = u ^ k.val := by fin_cases k <;> simp
  refine ⟨i.val + j.val, by omega, ?_⟩
  rwa [Function.comp_apply, h, h, Fin.val_castSucc, mul_assoc, ← pow_add] at hij

end TDCSG.Physics.ExponentialGram

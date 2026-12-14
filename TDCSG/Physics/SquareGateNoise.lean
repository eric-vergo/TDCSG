/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareGateCounts
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith

/-!
# Sharp raw noise bounds for square linear systems
-/

@[expose] public section

namespace TDCSG.Physics.RadialScan.SquareGate

open Finset

noncomputable section

variable {n : ℕ}

/-- Any list of raw gate readings. Period indices start at zero. -/
def readings {k : ℕ} (b p : Fin k → ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun w j := gatedCount (b j) w (p j)
  map_add' u v := by
    ext j
    simp only [gatedCount, Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' a w := by
    ext j
    simp only [gatedCount, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_assoc]

/-- Dimension lower bound for any injective list of linear readings. -/
theorem min_readings {M k : ℕ} (T : (Fin M → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (h : Function.Injective T) : M ≤ k := by
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
    T.finrank_le_finrank_of_injective h

/-- A linear decoder attains the bound for every raw noise radius.
Arbitrary decoders face the same unit-noise bound even at the zero observation,
or with nonnegative inputs if the observation is allowed to vary. -/
structure Sharp (A : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) (K : ℝ) : Prop where
  upper : ∃ D : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ), Function.LeftInverse D A ∧
    ∀ (w data : Fin (n + 1) → ℝ) (ε : ℝ), (∀ j, |data j - A w j| ≤ ε) →
      ∀ i, |D data i - w i| ≤ K * ε
  lower : ∀ (D : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (B : ℝ),
    (∀ w, (∀ j, |A w j| ≤ 1) → ∀ i, |D 0 i - w i| ≤ B) → K ≤ B
  lower_nonneg : ∀ (D : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (B : ℝ),
    (∀ w data, (∀ i, 0 ≤ w i) → (∀ j, |data j - A w j| ≤ 1) →
      ∀ i, |D data i - w i| ≤ B) → K ≤ B

/-- For a square system an estimate on profiles suffices. Surjectivity
then realizes a prescribed sharp data vector as actual counts. -/
theorem sharp_of_witness (A : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) (K : ℝ)
    (hbound : ∀ w ε, (∀ j, |A w j| ≤ ε) → ∀ i, |w i| ≤ K * ε)
    (y : Fin (n + 1) → ℝ) (hy : ∀ j, |y j| ≤ 1)
    (hsharp : ∀ w, A w = y → |w (Fin.last n)| = K) : Sharp A K := by
  have hinj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    ext i
    simpa using hbound w 0 (by simp [hw]) i
  let E := LinearEquiv.ofInjectiveEndo A hinj
  have hinv (z : Fin (n + 1) → ℝ) : A (E.symm z) = z := E.apply_symm_apply z
  let w := E.symm y
  have hw (j) : |A w j| ≤ 1 := by rw [show A w = y from hinv y]; exact hy j
  have hpair (u : Fin (n + 1) → ℝ) (B x : ℝ)
      (hp : |x - (u + w) (Fin.last n)| ≤ B)
      (hm : |x - (u - w) (Fin.last n)| ≤ B) : K ≤ B := by
    rw [← hsharp w (hinv y)]
    simp only [Pi.add_apply, Pi.sub_apply, abs_le] at hp hm ⊢
    constructor <;> linarith
  constructor
  · refine ⟨E.symm, E.symm_apply_apply, ?_⟩
    intro v data ε h i
    exact hbound (E.symm data - v) ε (by rw [map_sub, hinv]; exact h) i
  · intro D B h
    apply hpair 0 B (D 0 (Fin.last n))
    · rw [zero_add]
      exact h w hw _
    · rw [zero_sub]
      exact h (-w) (by simpa [map_neg] using hw) _
  · intro D B h
    let u := fun i ↦ |w i|
    apply hpair u B (D (A u) (Fin.last n))
    · apply h
      · intro i
        exact neg_le_iff_add_nonneg.mp (neg_le_abs (w i))
      · intro j
        simpa [map_add] using hw j
    · apply h
      · exact fun i ↦ sub_nonneg.mpr (le_abs_self (w i))
      · intro j
        simpa [map_sub] using hw j

end

end TDCSG.Physics.RadialScan.SquareGate

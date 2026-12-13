/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CommonRadiusField
public import TDCSG.Family.SpinDegree

/-!
# A common extension for all encoded orders at a fixed radius

Every positive integer order gives the same extension of the common radius field.
For a nonnegative transcendental radius a single automorphism rotates all these
parameters by a quarter turn, and its square preserves all their disk permutations.
-/

public section

namespace TDCSG.Family

open Complex IntermediateField
open TDCSG.CriticalRadius
open scoped Real

variable {n : ℕ} {r : ℝ}

/-- The common radius field with the square root of the radius adjoined. -/
@[expose] noncomputable def commonSpinField (r : ℝ) :
    IntermediateField (commonRadiusField r) ℂ :=
  (commonRadiusField r)⟮(√r : ℂ)⟯

private theorem halfAngle_mem_commonRadiusField (r : ℝ) (hn : n ≠ 0) :
    exp (-(π * I / n)) ∈ commonRadiusField r := by
  have h := isAlgebraic_encode hn (r := 1) zero_le_one isAlgebraic_one
  have he : encode n 1 ∈ commonRadiusField r :=
    (commonRadiusField r).algebraMap_mem ⟨_, mem_algebraicClosure_iff.mpr h⟩
  simpa [encode] using he

/-- Each encoded parameter belongs to the common spin field. -/
theorem encode_mem_commonSpinField (r : ℝ) (hn : n ≠ 0) : encode n r ∈ commonSpinField r := by
  exact mul_mem (mem_adjoin_simple_self _ _) ((commonSpinField r).algebraMap_mem
    ⟨_, halfAngle_mem_commonRadiusField r hn⟩)

/-- The common spin field contains the radius itself. -/
theorem radius_mem_commonSpinField (hr : 0 ≤ r) : (r : ℂ) ∈ commonSpinField r := by
  have h : (√r : ℂ) ^ 2 ∈ commonSpinField r := pow_mem (mem_adjoin_simple_self _ _) 2
  rwa [← ofReal_pow, Real.sq_sqrt hr] at h

/-- Every positive order generates the entire common spin field. -/
theorem adjoin_encode_eq_commonSpinField (r : ℝ) (hn : n ≠ 0) :
    (commonRadiusField r)⟮encode n r⟯ = commonSpinField r := by
  let F := commonRadiusField r
  let E := F⟮encode n r⟯
  refine le_antisymm (adjoin_simple_le_iff.mpr (encode_mem_commonSpinField r hn))
    (adjoin_simple_le_iff.mpr ?_)
  have hq : exp (-(π * I / n)) ∈ E := E.algebraMap_mem ⟨_, halfAngle_mem_commonRadiusField r hn⟩
  have h := E.div_mem (mem_adjoin_simple_self F (encode n r)) hq
  rwa [encode, mul_div_cancel_right₀ _ (exp_ne_zero _)] at h

/-- The encoded parameter has degree four over the common field exactly at
transcendental nonnegative radii. -/
theorem natDegree_minpoly_encode_commonRadiusField_eq_four_iff (hn : n ≠ 0) (hr : 0 ≤ r) :
    (minpoly (commonRadiusField r) (encode n r)).natDegree = 4 ↔ Transcendental ℚ r := by
  constructor
  · intro hd h
    have h₁ := natDegree_minpoly_encode_of_isAlgebraic (commonRadiusField r) hn hr h
    exact absurd (h₁.symm.trans hd) (by decide)
  · intro ht
    exact (encode_quartic (F := commonRadiusField r) hn hr
      (by rw [← ofReal_pow]; exact sq_mem_commonRadiusField r)
      (fun h ↦ ht ((mem_commonRadiusField_iff_isAlgebraic r).mp h))).1

/-- Degree one over the common field is equivalent to algebraicity of the radius. -/
theorem natDegree_minpoly_encode_commonRadiusField_eq_one_iff (hn : n ≠ 0) (hr : 0 ≤ r) :
    (minpoly (commonRadiusField r) (encode n r)).natDegree = 1 ↔ IsAlgebraic ℚ r := by
  refine ⟨fun h ↦ ?_, natDegree_minpoly_encode_of_isAlgebraic _ hn hr⟩
  by_contra ht
  have hd := (natDegree_minpoly_encode_commonRadiusField_eq_four_iff hn hr).mpr ht
  exact absurd (h.symm.trans hd) (by decide)

/-- At a transcendental radius a single automorphism of the common spin field
multiplies every encoded parameter by the imaginary unit. Its square negates
the parameters and preserves the corresponding disk permutations. -/
theorem exists_commonSpinField_aut (hr : 0 ≤ r) (ht : Transcendental ℚ r) :
    let F := commonRadiusField r
    let E := commonSpinField r
    let R : E := ⟨r, radius_mem_commonSpinField hr⟩
    Module.finrank F E = 4 ∧ IsGalois F E ∧
      ∃ σ : E ≃ₐ[F] E, orderOf σ = 4 ∧ σ ^ 4 = 1 ∧ σ R = -R ∧ ∀ (n : ℕ) (hn : n ≠ 0),
        let z : E := ⟨encode n r, encode_mem_commonSpinField r hn⟩
        (σ z : ℂ) = I * encode n r ∧ (σ ^ 2) z = -z ∧
          ∀ c, spinPerm c ((σ ^ 2) z) = diskPerm n c r := by
  unfold commonSpinField
  let F := commonRadiusField r
  let E := F⟮(√r : ℂ)⟯
  let g := AdjoinSimple.gen F (√r : ℂ)
  let R : E := ⟨r, radius_mem_commonSpinField hr⟩
  have h₂ : (√r : ℂ) ^ 2 ∉ F := by
    rw [← ofReal_pow, Real.sq_sqrt hr]
    exact fun h ↦ ht ((mem_commonRadiusField_iff_isAlgebraic r).mp h)
  have h₄ : (√r : ℂ) ^ 4 ∈ F := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, ← ofReal_pow, Real.sq_sqrt hr, ← ofReal_pow]
    exact sq_mem_commonRadiusField r
  obtain ⟨hd, hgal, σ, ho, hσ, hσ₂, hσ₄⟩ := quartic_of_sq_notMem h₄ h₂
  have hint : IsIntegral F (√r : ℂ) := IsIntegral.of_pow (n := 4) (by decide)
    (isIntegral_algebraMap (x := (⟨_, h₄⟩ : F)))
  refine ⟨(adjoin.finrank hint).trans hd, hgal, σ, ho, hσ₄, ?_, ?_⟩
  · have he : R = g ^ 2 := Subtype.ext (by
      change (r : ℂ) = (√r : ℂ) ^ 2
      rw [← ofReal_pow, Real.sq_sqrt hr])
    change σ R = -R
    rw [he, map_pow]
    apply Subtype.ext
    change (σ g : ℂ) ^ 2 = -((√r : ℂ) ^ 2)
    rw [hσ, mul_pow, I_sq, neg_one_mul]
  · intro n hn z
    let q : F := ⟨_, halfAngle_mem_commonRadiusField r hn⟩
    have hz : z = g * algebraMap F E q := rfl
    have hneg : (σ ^ 2) z = -z := by
      rw [hz, map_mul, AlgEquiv.commutes, hσ₂, neg_mul]
    refine ⟨?_, hneg, fun c ↦ ?_⟩
    · rw [hz, map_mul, σ.commutes]
      change (σ g : ℂ) * exp (-(π * I / n)) = _
      rw [hσ, mul_assoc]
      rfl
    · rw [hneg]
      exact (spinPerm_neg c (encode n r)).trans (spinPerm_encode c n hr)

end TDCSG.Family

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.BranchDetector
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TDCSG.Continuation.ResidueExamples

/-!
# Square-root branch detectors

The scalar lift changes sign without changing the ray. With a fixed first
coordinate, the lift instead gives distinct rays. Their transition probability
vanishes along a circle, but cannot be constant throughout a neighbourhood.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace TDCSG.Continuation.AnalyticPath.BranchDetector

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {x : ℂ} {γ : Path x x} {a b : ℂ → ℂ}

theorem along_affine (v w : E) (h : Lift γ a b) :
    Along γ (fun z ↦ v + a z • w) (fun z ↦ v + b z • w) := by
  intro L
  simp only [Function.comp_def, map_add, map_smul, smul_eq_mul]
  exact (entire γ (f := fun _ ↦ L v) fun _ ↦ analyticAt_const).add
    (h.mul (entire γ (f := fun _ ↦ L w) fun _ ↦ analyticAt_const))

/-- A constant reference coordinate paired with the scalar signal. -/
def pair (z : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single 0 1 + z • EuclideanSpace.single 1 1

theorem pair_ne_zero (z : ℂ) : pair z ≠ 0 := by
  intro hz
  have he := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hz
  simp [pair] at he

/-- On any square-root sheet, the overlap at the two opposite branches is
exactly one minus the radius. -/
theorem pair_overlap {u z : ℂ} (hu : u ^ 2 = z) :
    ⟪pair u, pair (-u)⟫_ℂ = 1 - (‖z‖ : ℂ) := by
  subst z
  rw [norm_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp [pair, inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left,
    sub_eq_add_neg, mul_comm]

private theorem pair_norm (u : ℂ) : ‖pair u‖ ^ 2 = 1 + ‖u‖ ^ 2 := by
  have he : ⟪pair u, pair u⟫_ℂ = 1 + ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    unfold pair
    rw [inner_add_left, inner_smul_left]
    simp [EuclideanSpace.inner_single_left, mul_comm]
  rw [inner_self_eq_norm_sq_to_K] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one]
  exact he

/-- Exact transition probability between the two paired square-root readings. -/
theorem pair_fidelity {u z : ℂ} (hu : u ^ 2 = z) :
    ‖⟪pair u, pair (-u)⟫_ℂ‖ ^ 2 / (‖pair u‖ * ‖pair (-u)‖) ^ 2 =
      ((1 - ‖z‖) / (1 + ‖z‖)) ^ 2 := by
  rw [pair_overlap hu, mul_pow, pair_norm, pair_norm, norm_neg,
    ← norm_pow u, hu,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, div_pow, sq (1 + ‖z‖)]

/-- A true loop with orthogonality at the marked point and along the nearby
unit circle. There is no constant fidelity on any neighbourhood. -/
theorem squareRoot_pair :
    ∃ (γ : Path (1 : ℂ) 1) (a : ℂ → ℂ), (∀ t, γ t ≠ 0) ∧ a 1 = 1 ∧
      (∀ᶠ z in 𝓝 (1 : ℂ), a z ^ 2 = z) ∧ Along γ (pair ∘ a) (pair ∘ (-a)) ∧
      (∀ᶠ z in 𝓝 (1 : ℂ), ⟪pair (a z), pair (-a z)⟫_ℂ = 1 - (‖z‖ : ℂ)) ∧
      ∀ c : ℝ, ¬ ∀ᶠ z in 𝓝 (1 : ℂ), ‖⟪pair (a z), pair (-a z)⟫_ℂ‖ ^ 2 =
        c * (‖pair (a z)‖ * ‖pair (-a z)‖) ^ 2 := by
  obtain ⟨γ, a, hp, ha, hv, hs, hj, _⟩ := squareRoot_jetTransport
  have h := (lift_iff_jetTransport ha ha.neg).mpr hj
  have hl : Along γ (pair ∘ a) (pair ∘ (-a)) := along_affine _ _ h
  refine ⟨γ, a, hp, hv, hs, hl, hs.mono (fun _ hz ↦ pair_overlap hz), ?_⟩
  intro c hc
  have h1 := (rigidity hl (pair_ne_zero _) (pair_ne_zero _) hc).1
  have he := hc.self_of_nhds
  rw [pair_overlap hs.self_of_nhds, norm_one, Complex.ofReal_one, sub_self, norm_zero,
    h1, one_mul] at he
  exact (ne_of_lt (show (0 : ℝ) ^ 2 < (‖pair (a 1)‖ * ‖pair (-a 1)‖) ^ 2 by
    rw [zero_pow (by decide : 2 ≠ 0)]
    exact pow_pos (mul_pos (norm_pos_iff.mpr (pair_ne_zero _))
      (norm_pos_iff.mpr (pair_ne_zero _))) _)) he

/-- Sign change alone achieves the allowed constant fidelity, with distinct germs. -/
theorem squareRoot_scalar :
    ∃ (γ : Path (1 : ℂ) 1) (a : ℂ → ℂ), Along γ a (-a) ∧ a 1 ≠ (-a) 1 ∧
      (∀ᶠ z in 𝓝 (1 : ℂ), a z ^ 2 = z) ∧
      ∀ᶠ z in 𝓝 (1 : ℂ), ‖⟪a z, -a z⟫_ℂ‖ ^ 2 = 1 * (‖a z‖ * ‖-a z‖) ^ 2 := by
  obtain ⟨γ, a, _, ha, hv, hs, hj, _⟩ := squareRoot_jetTransport
  have h := (lift_iff_jetTransport ha ha.neg).mpr hj
  have hl : Along γ a (-a) := by
    simpa only [smul_eq_mul, mul_one, zero_add] using along_affine (0 : ℂ) 1 h
  refine ⟨γ, a, hl, by norm_num [hv], hs, Eventually.of_forall fun z ↦ ?_⟩
  simp [RCLike.inner_apply]

end

end TDCSG.Continuation.AnalyticPath.BranchDetector

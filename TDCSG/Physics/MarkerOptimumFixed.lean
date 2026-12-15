/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.MarkerOptimumJoint
public import TDCSG.Physics.MarkerOptimumRay
import Mathlib.Tactic

/-! # Minimum error on the fixed ten-column encoder -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix ComplexConjugate InnerProductSpace

namespace TDCSG.Physics.MarkerOptimum

open MarkerRate PairedLoss.Examples

universe u
variable {Z : Type u} [Fintype Z] [DecidableEq Z]

/-- Entanglement infidelities of all complete joint decoders on the specified encoder. -/
def costs (a : Bool → ℂ) (v : Bool → Z → ℂ) (A : Matrix (Fin 27) (Fin 10) ℂ) : Set ℝ :=
  {e | ∃ (D : Type u) (_ : Fintype D) (d : D → Matrix (Fin 10) (Z × Fin 27) ℂ),
    (∑ i, (d i)ᴴ * d i = 1) ∧ e = infidelity lost kept a v A d}

variable (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
  (v : Bool → Z → ℂ) (hv : ∀ r, ∑ z, conj (v r z) * v r z = 1)

include ha hv

/-- The minimum over all joint decoders is attained by a marker-first test. -/
theorem isLeast : IsLeast (costs a v encoder) (9 / 100 * (1 - bias a v)) := by
  constructor
  · obtain ⟨w, t, hw, he⟩ := optimal_ray a ha v hv
    refine ⟨_, inferInstance, _, guess_complete (ray_frame w hw) (guess t), ?_⟩
    rw [guess_infidelity (ray_frame w hw) _ a ha v hv, he]
    ring
  · rintro _ ⟨D, _, d, hd, rfl⟩
    exact joint_lower a ha v hv d hd

/-- The joint converse also gives the binary pure-state discrimination converse
for any finite rank-one measurement and any binary decision rule. -/
theorem guess_lower {S : Type*} [Fintype S] {w : S → Z → ℂ} (hw : Frame w) (g : S → Bool) :
    (1 - bias a v) / 2 ≤ ∑ r, ‖a r‖ ^ 2 * miss w g v r := by
  have h := joint_lower a ha v hv _ (guess_complete hw g)
  rw [guess_infidelity hw g a ha v hv] at h
  linarith only [h]

omit [DecidableEq Z] in
theorem bias_sq : bias a v ^ 2 = 1 - 4 * ‖a false‖ ^ 2 * ‖a true‖ ^ 2 * overlap v ^ 2 := by
  apply Real.sq_sqrt
  have h := mul_le_mul_of_nonneg_left (overlap_sq_le v hv)
    (show 0 ≤ 4 * ‖a false‖ ^ 2 * ‖a true‖ ^ 2 by positivity)
  have he := congrArg (fun x : ℝ ↦ x ^ 2) (prob_sum a ha)
  nlinarith only [h, he, sq_nonneg (‖a false‖ ^ 2 - ‖a true‖ ^ 2)]

omit [DecidableEq Z] in
theorem bias_mem : bias a v ∈ Set.Icc (0 : ℝ) 1 := by
  have h := bias_sq a ha v hv
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  nlinarith only [h, show 0 ≤ 4 * ‖a false‖ ^ 2 * ‖a true‖ ^ 2 * overlap v ^ 2 by positivity]

omit [DecidableEq Z] in
/-- Both the one-mode tilt and the original optimum have the same quadratic
coefficient in overlap. Their difference is bounded by a quartic remainder. -/
theorem leading :
    let c := ‖a false‖ ^ 2 * ‖a true‖ ^ 2 * overlap v ^ 2
    let q := (1 - bias a v) / 2
    9 / 50 * c ≤ MarkerTilt.loss q ∧ MarkerTilt.loss q ≤ 9 / 50 * q ∧
      q = c + q ^ 2 ∧ q ^ 2 ≤ 4 * c ^ 2 := by
  intro c q
  have hs := bias_sq a ha v hv
  have he : q = c + q ^ 2 := by
    unfold q c
    linarith only [hs]
  have hb := bias_mem a ha v hv
  have hq : 0 ≤ q := by unfold q; linarith only [hb.2]
  have hq' : q ≤ 1 / 2 := by unfold q; linarith only [hb.1]
  have ht := Real.sq_sqrt (show 0 ≤ (1 + (1 - 2 * q) ^ 2) / 2 by positivity)
  refine ⟨?_, ?_, he, ?_⟩
  · unfold MarkerTilt.loss
    nlinarith only [he, ht, sq_nonneg (1 - Real.sqrt ((1 + (1 - 2 * q) ^ 2) / 2))]
  · rcases hq.eq_or_lt with h | h
    · rw [← h]
      norm_num [MarkerTilt.loss]
    exact (MarkerTilt.loss_lt q h).le
  · have h : q ≤ 2 * c := by nlinarith only [he, mul_le_mul_of_nonneg_left hq' hq]
    nlinarith only [pow_le_pow_left₀ hq h 2]

/-- With both routes and any nonzero overlap, changing one mode improves on
every joint decoder at fixed encoding. Changing both yields a further strict gain. -/
theorem improvement (present : ∀ r, a r ≠ 0) (h : overlap v ≠ 0) :
    let q := (1 - bias a v) / 2
    MarkerTilt.loss q ∈ errors a v ∧ MarkerTilt.loss q < 9 / 100 * (1 - bias a v) ∧
      ∃ e ∈ errors a v, e < MarkerTilt.loss q := by
  intro q
  obtain ⟨w, t, hw, he⟩ := optimal_ray a ha v hv
  have hf := ray_frame _ hw
  have hg : MarkerTilt.guessError a v (ray w) (guess t) = q := he
  have hp : 0 < q := by
    have hs := bias_sq a ha v hv
    have h₀ := norm_pos_iff.mpr (present false)
    have h₁ := norm_pos_iff.mpr (present true)
    have hx := sq_pos_of_ne_zero h
    have hk : 0 < 4 * ‖a false‖ ^ 2 * ‖a true‖ ^ 2 * overlap v ^ 2 := by positivity
    unfold q
    nlinarith only [hs, hk]
  have hq : q < 1 := by unfold q; linarith only [(bias_mem a ha v hv).1]
  have hm := MarkerTilt.both_improve hf (guess t) a ha v hv
  dsimp only at hm
  rw [hg] at hm
  obtain ⟨b, c, hiso, hlt⟩ := hm hp hq
  refine ⟨hg ▸ MarkerTilt.loss_mem hf (guess t) a ha v hv, ?_,
    _, ⟨_, hiso, _, inferInstance, _, guess_complete hf (guess t), rfl⟩, hlt⟩
  exact (MarkerTilt.loss_lt q hp).trans_eq (by unfold q; ring)

end TDCSG.Physics.MarkerOptimum

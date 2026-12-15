/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG
import Mathlib.Tactic

/-! # Independent controls for pure markers and the signed two-mode optimum -/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexConjugate

namespace TDCSG.Physics.MarkerControlReview

open MarkerOptimum MarkerRate MarkerTilt ModeControl PairedLoss.Examples

universe u v

variable {Z : Type u} [Fintype Z] [DecidableEq Z]
variable (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
variable (z : Bool → Z → ℂ) (hz : ∀ r, ∑ i, conj (z r i) * z r i = 1)

include ha hz in
omit [DecidableEq Z] in
/-- Either an absent route or orthogonality makes the optimal marker error zero. -/
theorem zero_error_iff :
    (1 - bias a z) / 2 = 0 ↔ a false = 0 ∨ a true = 0 ∨ overlap z = 0 := by
  have hsq := bias_sq a ha z hz
  have hb := (bias_mem a ha z hz).1
  constructor
  · intro h
    have hb' : bias a z = 1 := by linarith only [h]
    have hp : 4 * ‖a false‖ ^ 2 * ‖a true‖ ^ 2 * overlap z ^ 2 = 0 := by
      rw [hb'] at hsq
      linarith only [hsq]
    simpa [mul_eq_zero, pow_eq_zero_iff, norm_eq_zero, or_assoc] using hp
  · intro h
    rcases h with h | h | h <;>
      simp only [h, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul,
        sub_zero] at hsq <;>
      nlinarith only [hsq, hb]

include ha hz in
omit [DecidableEq Z] in
/-- The largest physical marker error requires equal probabilities and coincident rays. -/
theorem half_error_iff :
    (1 - bias a z) / 2 = 1 / 2 ↔
      ‖a false‖ ^ 2 = 1 / 2 ∧ ‖a true‖ ^ 2 = 1 / 2 ∧ overlap z = 1 := by
  have hsq := bias_sq a ha z hz
  have hs := prob_sum a ha
  have ho := overlap_sq_le z hz
  have hn : 0 ≤ overlap z := norm_nonneg _
  constructor
  · intro h
    have hb : bias a z = 0 := by linarith only [h]
    rw [hb] at hsq
    have hp : 1 ≤ 4 * ‖a false‖ ^ 2 * ‖a true‖ ^ 2 := by
      nlinarith only [hsq, mul_le_mul_of_nonneg_left ho
        (show 0 ≤ 4 * ‖a false‖ ^ 2 * ‖a true‖ ^ 2 by positivity)]
    have he : (‖a false‖ ^ 2 - ‖a true‖ ^ 2) ^ 2 = 0 := by
      nlinarith only [hp, congrArg (· ^ 2) hs, sq_nonneg (‖a false‖ ^ 2 - ‖a true‖ ^ 2)]
    have he' := sub_eq_zero.mp (sq_eq_zero_iff.mp he)
    have hf : ‖a false‖ ^ 2 = 1 / 2 := by linarith only [he', hs]
    have ht : ‖a true‖ ^ 2 = 1 / 2 := by linarith only [he', hs]
    rw [hf, ht] at hsq
    exact ⟨hf, ht, by nlinarith only [hsq, hn]⟩
  · rintro ⟨hf, ht, ho⟩
    rw [hf, ht, ho] at hsq
    have hb : bias a z = 0 := sq_eq_zero_iff.mp (by linarith only [hsq])
    rw [hb]
    norm_num

/-- A finite decoder with indices in any universe gives a value in `costs`. -/
theorem arbitrary_universe_decoder_mem {D : Type v} [Fintype D]
    (A : Matrix (Fin 27) (Fin 10) ℂ) (d : D → Matrix (Fin 10) (Z × Fin 27) ℂ)
    (hd : ∑ i, (d i)ᴴ * d i = 1) : infidelity lost kept a z A d ∈ costs a z A := by
  let e : D ≃ ULift.{u} (Fin (Fintype.card D)) := (Fintype.equivFin D).trans Equiv.ulift.symm
  refine ⟨_, inferInstance, fun i ↦ d (e.symm i), ?_, ?_⟩
  · exact (e.symm.sum_comp (fun i ↦ (d i)ᴴ * d i)).trans hd
  · have h (r b : Bool) :
        (∑ i, ‖(blocks (fun j ↦ d (e.symm j)) (z r)
          (LossCirculation.lossBranch (lost r) (kept r) b * A) i).trace‖ ^ 2) =
          ∑ i, ‖(blocks d (z r)
            (LossCirculation.lossBranch (lost r) (kept r) b * A) i).trace‖ ^ 2 :=
      e.symm.sum_comp (fun i ↦ ‖(blocks d (z r)
        (LossCirculation.lossBranch (lost r) (kept r) b * A) i).trace‖ ^ 2)
    simp only [infidelity, h]

omit [DecidableEq Z] in
private theorem double_decoder {D : Type u} [Fintype D]
    (d : D → Matrix (Fin 10) (Z × Fin 27) ℂ) :
    infidelity lost kept a z encoder (fun i ↦ (2 : ℂ) • d i) =
      4 * infidelity lost kept a z encoder d - 3 := by
  have h (r b : Bool) (i : D) :
      ‖(blocks (fun j ↦ (2 : ℂ) • d j) (z r) (LossCirculation.lossBranch (lost r) (kept r) b *
        encoder) i).trace‖ ^ 2 =
      4 * ‖(blocks d (z r)
        (LossCirculation.lossBranch (lost r) (kept r) b * encoder) i).trace‖ ^ 2 := by
    norm_num [blocks, Matrix.smul_mul, trace_smul, norm_mul, mul_pow]
  simp only [infidelity, h, ← Finset.mul_sum, Fintype.sum_bool]
  ring

include ha hz in
/-- Dropping completeness permits a finite family of matrices with negative formal infidelity. -/
theorem incomplete_can_beat_fixed :
    ∃ (D : Type u) (_ : Fintype D) (d : D → Matrix (Fin 10) (Z × Fin 27) ℂ),
      (∑ i, (d i)ᴴ * d i) ≠ 1 ∧ infidelity lost kept a z encoder d < 0 := by
  obtain ⟨D, hD, d, _, he⟩ := (MarkerOptimum.isLeast a ha z hz).1
  have hd := double_decoder a z d
  rw [← he] at hd
  have hpos : 0 ≤ 9 / 100 * (1 - bias a z) := by linarith only [(bias_mem a ha z hz).2]
  have hlt : infidelity lost kept a z encoder (fun i ↦ (2 : ℂ) • d i) < 0 :=
    by linarith only [hd, (bias_mem a ha z hz).1]
  refine ⟨D, hD, _, fun h ↦ (not_le_of_gt hlt) (hpos.trans ?_), hlt⟩
  exact joint_lower a ha z hz _ h

/-- A physical isometry using the vacant reflection-fixed row lies outside the two-mode family. -/
theorem vacant_row_encoder :
    reflect (4 : Fin 27) = 4 ∧
      ∃ A : Matrix (Fin 27) (Fin 10) ℂ, Aᴴ * A = 1 ∧
        ∀ u v b c : ℝ, A ≠ both u v b c := by
  let p := Equiv.swap (4 : Fin 27) 9
  let A := RouteOverlap.write p * encoder
  have hp : p 9 = 4 := by decide
  have hrow (i : Fin 27) : RouteOverlap.write p 4 i = if i = 9 then 1 else 0 := by
    rw [RouteOverlap.write_apply]
    simp only [← hp, p.injective.eq_iff]
  have ho : owner (9 : Fin 27) = some 0 := by decide
  have hl : lost false (9 : Fin 27) = false := by decide
  have hquarters : quarters (9 : Fin 27) = 2 := by decide
  have he : encoder 9 0 = amplitude := by
    norm_num [encoder, sector, ho, hl, hquarters]
  have hentry : A 4 0 = amplitude := by
    simp [A, Matrix.mul_apply, hrow, he]
  refine ⟨by decide, A, ?_, ?_⟩
  · change (RouteOverlap.write p * encoder)ᴴ * (RouteOverlap.write p * encoder) = 1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (RouteOverlap.write p)ᴴ,
      RouteOverlap.write_gram p p.injective, Matrix.one_mul, encoder_isometry]
  · intro u v b c h
    have hvacant : owner (4 : Fin 27) = none := by decide
    have hzero : both u v b c 4 0 = 0 := by
      simp [both, Matrix.mul_apply, sector, hvacant]
    have hnonzero : amplitude ≠ 0 := by simp [amplitude]
    have hequal := congrArg (fun M : Matrix (Fin 27) (Fin 10) ℂ ↦ M 4 0) h
    exact hnonzero (hentry.symm.trans (hequal.trans hzero))

/-- The scalar maximizer zeros the second antisymmetric amplitude exactly at a physical tie. -/
theorem antisymmetric_zero_iff {q u v b c : ℝ} (h : Best q u v b c)
    (hq : q ∈ Set.Icc 0 (1 / 2)) : v = 0 ↔ q = 1 / 2 := by
  have hc := (h.nonneg hq).2.2.2
  obtain ⟨-, -, μ, _, hm, -, -, hv, -, -⟩ := h
  have hK : 0 < K + c := by linarith only [two_lt_K, hc]
  have hμ : 0 < μ := by linarith only [two_lt_K, hm]
  constructor
  · intro hz
    rw [hz, mul_zero] at hv
    have he := (mul_eq_zero.mp hv.symm).resolve_right hK.ne'
    linarith only [he]
  · intro he
    rw [he, show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num, zero_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_left hμ.ne'

include ha hz in
/-- The gain over the one-mode optimum is bounded by positive multiples of the fourth
power of overlap, with the product of route probabilities kept explicit. -/
theorem physical_quartic_gain :
    let s := ‖a false‖ ^ 2 * ‖a true‖ ^ 2 * overlap z ^ 2
    ∃ e : ℝ, IsLeast (family a z) e ∧
      s ^ 2 / 1000 ≤ loss ((1 - bias a z) / 2) - e ∧
      loss ((1 - bias a z) / 2) - e ≤ 23 / 25 * s ^ 2 := by
  intro s
  let q := (1 - bias a z) / 2
  have hq : q ∈ Set.Icc (0 : ℝ) (1 / 2) := error_mem a ha z hz
  obtain ⟨⟨u, v, b, c⟩, h, -⟩ := existsUnique_best (q := q)
    ⟨hq.1, hq.2.trans (by norm_num)⟩
  change Best q u v b c at h
  obtain ⟨-, -, he, hu⟩ := MarkerOptimum.leading a ha z hz
  change q = s + q ^ 2 at he
  change q ^ 2 ≤ 4 * s ^ 2 at hu
  have hs : 0 ≤ s := by unfold s; positivity
  have hlo : s ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hs (by linarith only [he, sq_nonneg q]) 2
  have hg := h.single_gap hq
  exact ⟨_, isLeast_family a ha z hz h, by linarith only [hlo, hg.1], by linarith only [hu, hg.2]⟩

#print axioms zero_error_iff
#print axioms half_error_iff
#print axioms arbitrary_universe_decoder_mem
#print axioms incomplete_can_beat_fixed
#print axioms vacant_row_encoder
#print axioms antisymmetric_zero_iff
#print axioms physical_quartic_gain

end TDCSG.Physics.MarkerControlReview

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SwapTranscript
public import TDCSG.Walls.PricedEdge
import all TDCSG.Walls.SwapTranscriptBasic
import TDCSG.Physics.Exterior
import TDCSG.Walls.StarLowerAffine

/-!
# A disk test cutting the central translation patch
-/

@[expose] public section

open Filter Metric TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Scan.SwapTranscript TDCSG.Family TDCSG.Five.EdgeTranscript
open scoped Topology

namespace TDCSG.Scan.JointProbe

local notation "r₅" => (5 / 2 : ℝ)

/-- An unrestricted translation landing gives a translation branch on all
inputs matching the physical record, at no surcharge in depth. -/
theorem net_translation {a : Label} {n : ℕ} (ha : weight a = 0)
    (hx : 2 * proj a ∈ depthImage r₅ n) :
    ∃ w : List Letter, w.length ≤ n ∧ applyWord 5 r₅ w 0 = 2 * proj a ∧
      ∀ y, bits 5 r₅ w 0 = bits 5 r₅ w y → applyWord 5 r₅ w y = 2 * proj a + y := by
  obtain ⟨w, hw, he⟩ := hx
  obtain ⟨t, ht, hp⟩ := proj_eq_pointE_mul ha
  obtain ⟨v, hv⟩ := exists_globalWord_form 0 ht
  have htrans (x : ℂ) : globalWord 5 v x = 2 * proj a + x := by rw [hv, hp, pow_zero]; ring
  refine ⟨w, hw, he, fun y hy ↦ ?_⟩
  let u := active 5 r₅ w 0
  have hu : globalWord 5 u 0 = 2 * proj a := (applyWord_eq_global_active w 0).symm.trans he
  have hfix : globalWord 5 (u ++ undo v) 0 = 0 := by
    rw [globalWord_append, hu, ← show globalWord 5 v 0 = 2 * proj a by rw [htrans, add_zero]]
    exact globalWord_reverse_inverse ..
  have h := starNonresonant_zero _ hfix y
  rw [globalWord_append] at h
  rw [applyWord_eq_global_active, ← active_eq hy, ← htrans]
  apply (Exterior.isometry_global 5 (undo v)).injective
  exact h.trans (globalWord_reverse_inverse 5 v y).symm

private theorem first_split {ρ : ℝ} {x : ℂ} (hx : ‖x‖ < ρ) (w : List Letter)
    (h : bits 5 r₅ w 0 ≠ bits 5 r₅ w x) :
    ∃ (u : List Letter) (l : Letter) (z : ℂ), ‖z‖ < ρ ∧
      (∀ y : ℂ, ‖y‖ < ρ → bits 5 r₅ u 0 = bits 5 r₅ u y) ∧
      bits 5 r₅ (u ++ [l]) 0 ≠ bits 5 r₅ (u ++ [l]) z := by
  induction w using List.reverseRecOn generalizing x with
  | nil => exact (h rfl).elim
  | append_singleton w l ih =>
    by_cases he : ∀ y : ℂ, ‖y‖ < ρ → bits 5 r₅ w 0 = bits 5 r₅ w y
    · exact ⟨w, l, x, hx, he, h⟩
    push Not at he
    obtain ⟨z, hz, hn⟩ := he
    exact ih hz hn

/-- Inside any central neighborhood a fixed diagnostic first splits its
inputs by an ordinary disk test. A matching record forces the second input
to replay this test even when it lies outside the neighborhood. -/
theorem cutting_disk {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ < r₅ - criticalRadius 5) :
    ∃ (q : List Letter) (c : ℂ), |‖c‖ - r₅| < ρ ∧
      ∀ x : ℂ, ‖x‖ < ρ → ∀ y, bits 5 r₅ q x = bits 5 r₅ q y →
        (dist x c ≤ r₅ ↔ dist y c ≤ r₅) := by
  obtain ⟨j, hj⟩ := (tendsto_chordScale.norm.eventually_lt_const (by simpa using hρ)).exists
  have ho : chordScale j ∈ orbit 5 5 r₅ r₅ 0 := by
    apply (mem_orbit_zero_iff_cyclotomic (hj.trans hr)).mpr
    open scoped goldenRatio in
      refine ⟨0, ((φ : ℂ) - 1) ^ j, pow_mem ?_ _, ?_⟩
    · rw [← zeta_add_zeta_pow_four]
      exact add_mem (Algebra.subset_adjoin (Set.mem_singleton _))
        (pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _)
    simp [chordScale]
    ring
  obtain ⟨w, hw⟩ := exists_distinguishing_word (by norm_num) (mem_orbit_self ..)
    ho (chordScale_ne_zero j).symm
  obtain ⟨u, l, z, hz, hpre, hsplit⟩ := first_split hj w hw
  let v := active 5 r₅ u 0
  let c := globalWord 5 (undo v) l.center
  have hdist (x : ℂ) (hx : bits 5 r₅ u 0 = bits 5 r₅ u x) :
      dist (applyWord 5 r₅ u x) l.center = dist x c := by
    rw [applyWord_eq_global_active, ← active_eq hx,
      ← (Exterior.isometry_global 5 (undo v)).dist_eq]
    exact congrArg (dist · c) (globalWord_reverse_inverse 5 v x)
  have hne : ¬(‖c‖ ≤ r₅ ↔ dist z c ≤ r₅) := by
    intro hh
    apply hsplit
    rw [bits_append, bits_append, hpre z hz]
    apply congrArg (_ ++ ·)
    refine bits_cons_eq.mpr ⟨?_, rfl⟩
    rwa [mem_closedBall, mem_closedBall, hdist 0 rfl, hdist z (hpre z hz), dist_zero_left]
  refine ⟨u ++ [l], c, ?_, fun x hx y he ↦ ?_⟩
  · have hclose := (abs_dist_sub_le (0 : ℂ) z c)
    rw [dist_zero_left, dist_zero_left] at hclose
    have hd := abs_lt.mp (hclose.trans_lt hz)
    by_cases hc : ‖c‖ ≤ r₅
    · have ht := lt_of_not_ge fun ht ↦ hne (iff_of_true hc ht)
      exact abs_lt.mpr (by constructor <;> linarith)
    · have ht : dist z c ≤ r₅ := by_contra fun ht ↦ hne (iff_of_false hc ht)
      exact abs_lt.mpr (by constructor <;> linarith)
  · obtain ⟨hp, ht⟩ := bits_append_eq he
    have hs := (bits_cons_eq.mp ht).1
    rwa [mem_closedBall, mem_closedBall, hdist x (hpre x hx),
      hdist y ((hpre x hx).trans hp)] at hs

end TDCSG.Scan.JointProbe

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.LineReturnMotion
import TDCSG.CriticalRadius.Strip

/-!
# Return covers on a disk

At a transcendental radius, each phase can be perturbed away from every contact with an
algebraic centre. A finite family of returns from a disk to a smaller concentric disk
therefore persists at a smaller test radius on an intermediate disk.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace TDCSG.CriticalRadius

/-- A disk return cover persists at a smaller test radius if every phase can be perturbed
away from the contacts of all its active choices of centres. -/
theorem exists_lt_radius_of_disk_return_cover_of_avoiding_contacts {ι : Type*} [Finite ι]
    {F : ι → Finset ℂ} {d : ι → ℂ} {p : ℂ} {a b r : ℝ}
    (ha : 0 ≤ a) (hab : a < b)
    (havoid : ∀ x ∈ closedBall p b, ∀ ε > 0, ∃ w ∈ ball x ε, ∀ i,
      (∀ c ∈ F i, dist x c ≤ r) → ∀ c ∈ F i, dist x c = r → r < dist w c)
    (hcover : ∀ x ∈ closedBall p b, ∃ i, (∀ c ∈ F i, dist x c ≤ r) ∧
      x + d i ∈ closedBall p a) :
    ∃ s < r, ∃ R ∈ Ioo a b, 0 < R ∧
      ∀ x ∈ closedBall p R, ∃ i, (∀ c ∈ F i, dist x c ≤ s) ∧ x + d i ∈ closedBall p R := by
  let R := (a + b) / 2
  have haR : a < R := by dsimp [R]; linarith only [hab]
  have hRb : R < b := by dsimp [R]; linarith only [hab]
  have hR : 0 < R := ha.trans_lt haR
  let K := closedBall p R
  let U (i : ι) := (fun x : ℂ ↦ x + d i) ⁻¹' ball p R
  have hU (i : ι) : IsOpen (U i) := isOpen_ball.preimage (continuous_id.add continuous_const)
  have hstrict (x : ℂ) (hx : x ∈ K) :
      ∃ i, (∀ c ∈ F i, dist x c < r) ∧ x ∈ U i := by
    have hxp : dist x p ≤ R := mem_closedBall.1 hx
    have hxlarge : x ∈ closedBall p b := mem_closedBall.2 (hxp.trans hRb.le)
    have hnear : ∀ᶠ w in 𝓝 x, ∀ i, (∀ c ∈ F i, dist w c ≤ r) → ∀ c ∈ F i, dist x c ≤ r := by
      refine eventually_all.2 fun i ↦ ?_
      by_cases h : ∀ c ∈ F i, dist x c ≤ r
      · exact Eventually.of_forall fun _ _ ↦ h
      · push Not at h
        obtain ⟨c, hc, hdist⟩ := h
        have hcont : ContinuousAt (fun w ↦ dist w c) x := continuousAt_id.dist continuousAt_const
        exact (continuousAt_const.eventually_lt hcont hdist).mono
          fun _ hw hi ↦ (hw.not_ge (hi c hc)).elim
    obtain ⟨δ, hδ, hδnear⟩ := Metric.eventually_nhds_iff_ball.1 hnear
    let ε := min δ (min (b - R) (R - a))
    have hε : 0 < ε := lt_min hδ (lt_min (sub_pos.2 hRb) (sub_pos.2 haR))
    obtain ⟨w, hw, haway⟩ := havoid x hxlarge ε hε
    have hwδ : w ∈ ball x δ := mem_ball.2 ((mem_ball.1 hw).trans_le (min_le_left _ _))
    have hwb : dist w x < b - R :=
      (mem_ball.1 hw).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hwa : dist w x < R - a :=
      (mem_ball.1 hw).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hwlarge : w ∈ closedBall p b :=
      mem_closedBall.2 (by linarith only [dist_triangle w x p, hwb, hxp])
    obtain ⟨i, hi, hwi⟩ := hcover w hwlarge
    have hvalid := hδnear w hwδ i hi
    refine ⟨i, ?_, mem_ball.2 ?_⟩
    · intro c hc
      exact (hvalid c hc).lt_of_ne fun heq ↦ (haway i hvalid c hc heq).not_ge (hi c hc)
    · have hdist : dist (x + d i) p ≤ dist w x + dist (w + d i) p := by
        simpa only [dist_add_right, dist_comm x w] using dist_triangle (x + d i) (w + d i) p
      exact lt_of_le_of_lt hdist (by linarith only [hwa, mem_closedBall.1 hwi])
  obtain ⟨s, hs, h⟩ := exists_lt_radius_of_strict_activity_cover
    (isCompact_closedBall p R) continuous_id hU hstrict
  refine ⟨s, hs, R, ⟨haR, hRb⟩, hR, fun x hx ↦ ?_⟩
  obtain ⟨i, hi, hxi⟩ := h x hx
  exact ⟨i, hi, ball_subset_closedBall hxi⟩

/-- At a transcendental test radius, a finite family of returns on a disk sending each
phase to a smaller concentric disk gives a return cover at a strictly smaller test radius. -/
theorem exists_lt_radius_of_disk_return_cover {ι : Type*} [Finite ι]
    {F : ι → Finset ℂ} {d : ι → ℂ} {p : ℂ} {a b r : ℝ}
    (hr : ¬ IsAlgebraic ℚ r) (halg : ∀ i c, c ∈ F i → IsAlgebraic ℚ c)
    (ha : 0 ≤ a) (hab : a < b)
    (hcover : ∀ x ∈ closedBall p b, ∃ i, (∀ c ∈ F i, dist x c ≤ r) ∧
      x + d i ∈ closedBall p a) :
    ∃ s < r, ∃ R ∈ Ioo a b, 0 < R ∧
      ∀ x ∈ closedBall p R, ∃ i, (∀ c ∈ F i, dist x c ≤ s) ∧ x + d i ∈ closedBall p R := by
  refine exists_lt_radius_of_disk_return_cover_of_avoiding_contacts ha hab ?_ hcover
  intro x _ ε hε
  let S : Set ℂ := (⋃ i, (F i : Set ℂ)) ∩ sphere x r
  have hAlg (c : ℂ) (hc : c ∈ S) : IsAlgebraic ℚ c := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hc.1
    exact halg i c hi
  have hthree : ¬ ∃ c₁ ∈ S, ∃ c₂ ∈ S, ∃ c₃ ∈ S, c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ := by
    rintro ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, h₁₂, h₁₃, h₂₃⟩
    exact hr (isAlgebraic_radius_of_three_points (hAlg c₁ hc₁) (hAlg c₂ hc₂) (hAlg c₃ hc₃)
      h₁₂ h₁₃ h₂₃ hc₁.2 hc₂.2 hc₃.2)
  obtain ⟨w, hw, haway⟩ :=
    StripGraph.exists_nearby_avoiding_contacts_of_not_exists_three inter_subset_right hthree hε
  exact ⟨w, hw, fun i _ c hc hcontact ↦ haway c
    ⟨mem_iUnion_of_mem i hc, mem_sphere'.2 hcontact⟩⟩

end TDCSG.CriticalRadius

end

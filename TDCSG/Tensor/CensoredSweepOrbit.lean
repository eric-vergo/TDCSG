/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.CensoredSweep
public import TDCSG.Walls.OrbitMeterBase
import all TDCSG.CriticalRadius.RestrictedLines
import all TDCSG.CriticalRadius.LineDichotomy

/-! # Censoring by lines and by nowhere dense sets -/

@[expose] public noncomputable section

open Set Metric TDCSG.CriticalRadius TDCSG.Walls.OrbitMeter

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

variable {S T D : Set ℂ} {r ρ : ℝ} {x : ℂ}

private lemma line_cover (l : ℂ × ℂ) : CoveredByLines (realAffineLine l) := by
  refine ⟨{l}, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact ⟨l, Finset.mem_singleton_self _, t, rfl⟩

private lemma finite_cover (h : S.Finite) : CoveredByLines S := by
  classical
  exact ⟨h.toFinset.image fun z ↦ (z, 1), fun z hz ↦
    ⟨(z, 1), Finset.mem_image_of_mem _ (h.mem_toFinset.mpr hz), 0, by simp⟩⟩

private lemma cover_of_subset (hst : S ⊆ T) (ht : CoveredByLines T) : CoveredByLines S := by
  obtain ⟨F, hf⟩ := ht
  exact ⟨F, fun z hz ↦ hf z (hst hz)⟩

/-- Deleting any subset of finitely many lines preserves unbounded capacity
exactly when the original set has no finite line cover. -/
theorem unlimited_sdiff_iff_not_covered :
    (∀ T, CoveredByLines T → Unlimited (S \ T)) ↔ ¬ CoveredByLines S := by
  constructor
  · intro h hs
    have hi := (h S hs).infinite
    rw [sdiff_self] at hi
    exact hi finite_empty
  · intro hs T ht
    refine unlimited_iff_offLine.mpr fun l hf ↦ hs (cover_of_subset ?_
      (ht.union ((line_cover l).union (finite_cover hf))))
    intro z hz
    by_cases hzt : z ∈ T
    · exact Or.inl hzt
    by_cases hzl : z ∈ realAffineLine l
    · exact Or.inr (Or.inl hzl)
    exact Or.inr (Or.inr ⟨⟨hz, hzt⟩, hzl⟩)

theorem nowhereDense_of_covered (h : CoveredByLines S) : IsNowhereDense S := by
  obtain ⟨F, hf⟩ := h
  have hn : IsNowhereDense (⋃ l ∈ F, realAffineLine l) :=
    IsNowhereDense.biUnion fun l _ ↦
      (isClosed_realAffineLine l).isNowhereDense_iff.mpr (interior_realAffineLine l)
  refine hn.mono fun z hz ↦ ?_
  obtain ⟨l, hl, t, ht⟩ := hf z hz
  exact mem_iUnion₂.mpr ⟨l, hl, t, ht.symm⟩

/-- Any censor leaving an open piece of the original closure undisturbed
allows unbounded capacity. The retained points may still be countable. -/
theorem unlimited_of_interior (h : (interior (closure S) \ closure D).Nonempty) :
    Unlimited (S \ D) := by
  have ho : IsOpen (interior (closure S) \ closure D) := isOpen_interior.sdiff isClosed_closure
  have hi : (interior (closure (S \ D))).Nonempty := by
    refine h.mono (interior_maximal ?_ ho)
    intro z hz
    refine closure_mono (s := (closure D)ᶜ ∩ S) ?_
      (isClosed_closure.isOpen_compl.inter_closure ⟨hz.2, interior_subset hz.1⟩)
    exact fun _ hw ↦ ⟨hw.2, fun hd ↦ hw.1 (subset_closure hd)⟩
  apply unlimited_iff_offLine.mpr
  intro l hf
  have hc := (line_cover l).union (finite_cover hf)
  have hn := nowhereDense_of_covered (cover_of_subset (S := S \ D) (by
    intro z hz
    by_cases hl : z ∈ realAffineLine l
    · exact Or.inl hl
    · exact Or.inr ⟨hz, hl⟩) hc)
  exact hi.ne_empty hn

/-- The central radius can be arbitrarily small. The equivalence includes
seeds whose threshold equals the motion radius. -/
theorem five_crop_iff (hr : criticalRadius 5 < r) (hρ : 0 < ρ) (hd : IsNowhereDense D) :
    Unlimited ((orbit 5 5 r r x ∩ ball 0 ρ) \ D) ↔ (orbit 5 5 r r x).Infinite := by
  refine ⟨fun h ↦ h.infinite.mono (sdiff_subset.trans inter_subset_left), fun hi ↦ ?_⟩
  have hball := (closedBall_subset_strictSublevelClosure hr
    (zero_mem_closedSublevel le_rfl)).trans (strictSublevelClosure_subset_closure_orbit hi)
  let U := ball (0 : ℂ) ρ ∩ ball 0 (r - criticalRadius 5)
  have hu : IsOpen U := isOpen_ball.inter isOpen_ball
  have hz : (0 : ℂ) ∈ U := ⟨mem_ball_self hρ, mem_ball_self (sub_pos.mpr hr)⟩
  have hsub : U ⊆ interior (closure (orbit 5 5 r r x ∩ ball 0 ρ)) := by
    refine interior_maximal ?_ hu
    rw [inter_comm]
    exact fun z h ↦ isOpen_ball.inter_closure ⟨h.1, hball (ball_subset_closedBall h.2)⟩
  apply unlimited_of_interior
  by_contra he
  have hs : U ⊆ closure D := fun z h ↦ by
    by_contra hn
    exact he ⟨z, hsub h, hn⟩
  exact (show (interior (closure D)).Nonempty from ⟨0, interior_maximal hs hu hz⟩).ne_empty hd

/-- In particular every infinite orbit above onset escapes any finite line cover,
even within every positive central crop. -/
theorem five_crop_not_covered (hr : criticalRadius 5 < r) (hρ : 0 < ρ)
    (hi : (orbit 5 5 r r x).Infinite) :
    ¬ CoveredByLines (orbit 5 5 r r x ∩ ball 0 ρ) :=
  unlimited_sdiff_iff_not_covered.mp fun _ ht ↦ (five_crop_iff hr hρ
    (nowhereDense_of_covered ht)).mpr hi

theorem five_sdiff_iff (hr : criticalRadius 5 < r) (hd : IsNowhereDense D) :
    Unlimited (orbit 5 5 r r x \ D) ↔ (orbit 5 5 r r x).Infinite := by
  refine ⟨fun h ↦ h.infinite.mono sdiff_subset, fun hi ↦ unlimited_iff_offLine.mpr fun l ↦ ?_⟩
  refine (((five_crop_iff hr zero_lt_one hd).mpr hi).offLine l).mono ?_
  exact fun _ h ↦ ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩

/-- Countably many parallel lines can erase the entire orbit, at any radius. -/
theorem countable_parallel_cover (a b : ℕ) (r s : ℝ) (x : ℂ) :
    ∃ T : Set ℂ, T.Countable ∧ orbit a b r s x ⊆ ⋃ z ∈ T, realAffineLine (z, 1) :=
  ⟨_, Supercritical.orbit_countable a b r s x, fun z hz ↦
    mem_iUnion₂.mpr ⟨z, hz, 0, by simp⟩⟩

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

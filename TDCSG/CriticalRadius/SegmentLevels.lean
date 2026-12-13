/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.LineDichotomy
public import TDCSG.CriticalRadius.SegmentChart
public import TDCSG.Family.ApproximateSpinReturn
import Mathlib.Topology.Separation.CompletelyRegular
import TDCSG.CriticalRadius.SegmentAction
import TDCSG.CriticalRadius.SmallFrameRank
import TDCSG.Family.SegmentLine

/-!
# Height levels and short returns in a segment chart

Each level of the transverse height lies on at most one line per label pair.
The chart separates distinct limiting factors and gives a uniform direction
constraint on short shifts. The critical infinite orbits occupy only countably
many levels, so each connected subset of their seeds lies on one line.
-/

public section

open Complex Filter Metric Set TDCSG.Family
open scoped Topology

namespace TDCSG.CriticalRadius.IsSegmentChart

variable {n : ℕ} {s t : ℝ} {U C : Set ℂ} {f : ℂ → ℂ} {g : ℂ → ℝ} {V x y : ℂ}
    (h : IsSegmentChart n s U f g V)
include h

/-- The labelled direction has unit length at every point of the chart. -/
theorem norm_direction (hn : n ≠ 0) (hx : x ∈ U) : ‖f x * V‖ = 1 := by
  rw [norm_mul, norm_eq_one_of_pow_eq_one (h.pow _ hx) hn, h.norm, one_mul]

private theorem continuousOn_labels : ContinuousOn (fun y ↦ (f y, g y)) U := by
  obtain ⟨ε, hε, hu⟩ := h.uniform
  intro x hx
  refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hε)]
    with y hy hyx
  exact Prod.ext (hu _ hy _ hx hyx).1 (hu _ hy _ hx hyx).2

/-- The local affine descriptions give a continuous transverse height. -/
theorem continuousOn : ContinuousOn (segmentHeight f g V) U := by
  obtain ⟨ε, hε, hu⟩ := h.uniform
  intro x hx
  have hc : Continuous (fun y : ℂ ↦ (y / (f x * V)).im - g x) :=
    (continuous_im.comp (continuous_id.div_const _)).sub continuous_const
  refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ rfl
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hε)]
    with y hy hyx
  obtain ⟨hf, hg⟩ := hu _ hy _ hx hyx
  rw [segmentHeight, hf, hg]

/-- Every orbit remains in the level of its seed at every radius up to `s`. -/
theorem orbit_subset_level (hn : n ≠ 0) (ht : t ≤ s) (hx : x ∈ U) :
    orbit n n t t x ⊆ {y ∈ U | segmentHeight f g V y = segmentHeight f g V x} := by
  rw [← image_reachableFrames_eq_orbit hn]
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨hy, -, he⟩ := (h.mono ht).transport_frame hn x hx a ha
  exact ⟨hy, he⟩

/-- The closure of each level is covered by at most one line per label pair. -/
theorem exists_card_le_cover_level (hn : n ≠ 0) (c : ℝ) :
    ∃ T : Finset (ℂ × ℂ), T.card ≤ ((fun x ↦ (f x, g x)) '' U).ncard ∧
      ∀ y ∈ closure {y ∈ U | segmentHeight f g V y = c},
        ∃ l ∈ T, ∃ a : ℝ, y = l.1 + (a : ℂ) * l.2 := by
  classical
  let line (p : ℂ × ℝ) : ℂ × ℂ :=
    (((c + p.2 : ℝ) : ℂ) * I * (p.1 * V), p.1 * V)
  let T := h.finite.toFinset.image line
  refine ⟨T, by rw [ncard_eq_toFinset_card _ h.finite]; exact Finset.card_image_le, ?_⟩
  have hcover : {y ∈ U | segmentHeight f g V y = c} ⊆ ⋃ l ∈ T, realAffineLine l := by
    rintro y ⟨hy, he⟩
    have hmem : line (f y, g y) ∈ T :=
      Finset.mem_image_of_mem _ (h.finite.mem_toFinset.mpr ⟨y, hy, rfl⟩)
    let w := y / (f y * V)
    have him : w.im = c + g y := sub_eq_iff_eq_add.mp he
    have hne := norm_ne_zero_iff.mp ((h.norm_direction hn hy).trans_ne one_ne_zero)
    refine mem_iUnion₂.mpr ⟨_, hmem, w.re, ?_⟩
    dsimp only [line]
    rw [← him, add_comm, ← add_mul, re_add_im]
    exact div_mul_cancel₀ _ hne
  have hclosed : IsClosed (⋃ l ∈ T, realAffineLine l) :=
    isClosed_biUnion_finset fun _ _ ↦ isClosed_realAffineLine _
  intro y hy
  obtain ⟨l, hl, a, ha⟩ := mem_iUnion₂.mp (closure_minimal hcover hclosed hy)
  exact ⟨l, hl, a, ha.symm⟩

/-- The number of covering lines is uniform in the seed. For each seed the
same lines work for every radius up to `s`. -/
theorem exists_card_le_cover (hn : n ≠ 0) :
    ∃ N : ℕ, ∀ x ∈ U, ∃ T : Finset (ℂ × ℂ), T.card ≤ N ∧
      ∀ t ≤ s, ∀ y ∈ closure (orbit n n t t x), ∃ l ∈ T, ∃ a : ℝ, y = l.1 + (a : ℂ) * l.2 := by
  refine ⟨((fun x ↦ (f x, g x)) '' U).ncard, fun x hx ↦ ?_⟩
  obtain ⟨T, hT, hcover⟩ := h.exists_card_le_cover_level hn (segmentHeight f g V x)
  exact ⟨T, hT, fun _ ht _ hy ↦ hcover _ (closure_mono (h.orbit_subset_level hn ht hx) hy)⟩

/-- Each orbit closure in the chart admits a finite line cover. -/
theorem coveredByLines_closure_orbit (hn : n ≠ 0) (ht : t ≤ s) (hx : x ∈ U) :
    CoveredByLines (closure (orbit n n t t x)) := by
  obtain ⟨_, hcover⟩ := h.exists_card_le_cover hn
  obtain ⟨T, -, hT⟩ := hcover x hx
  exact ⟨T, hT t ht⟩

/-- Endpoints with different frame factors stay uniformly separated, even
after taking closures. -/
theorem exists_frame_separation (hn : n ≠ 0) :
    ∃ η > 0, ∀ t ≤ s, ∀ x ∈ U, ∀ α β, α ≠ β →
      ∀ y ∈ closure (frameEndpoints n t x α), ∀ z ∈ closure (frameEndpoints n t x β),
        η ≤ dist y z := by
  obtain ⟨η, hη, hu⟩ := h.uniform
  refine ⟨η, hη, fun t ht x hx α β hne y hy z hz ↦ ?_⟩
  have hclosed : IsClosed {q | η ≤ dist y q} :=
    isClosed_le continuous_const (continuous_const.dist continuous_id)
  refine closure_minimal ?_ hclosed hz
  intro q hq
  have hclosed' : IsClosed {p | η ≤ dist p q} :=
    isClosed_le continuous_const (continuous_id.dist continuous_const)
  refine closure_minimal ?_ hclosed' hy
  intro p hp
  obtain ⟨hpU, hfp, -⟩ := (h.mono ht).transport x hx _ _ hp
  obtain ⟨hqU, hfq, -⟩ := (h.mono ht).transport x hx _ _ hq
  have hfx := norm_ne_zero_iff.mp ((norm_eq_one_of_pow_eq_one (h.pow x hx) hn).trans_ne
    one_ne_zero)
  exact le_of_not_gt fun hd ↦ hne (mul_right_cancel₀ hfx
    (hfp.symm.trans ((hu _ hpU _ hqU hd).1.trans hfq)))

/-- Every sufficiently close return in the chart has identity linear factor. -/
theorem exists_near_frame_eq_one (hn : n ≠ 0) :
    ∃ η > 0, ∀ t ≤ s, ∀ x ∈ U, ∀ α y, y ∈ frameEndpoints n t x α → dist x y < η → α = 1 := by
  obtain ⟨η, hη, hsep⟩ := h.exists_frame_separation hn
  refine ⟨η, hη, fun t ht x hx α y hy hxy ↦ ?_⟩
  by_contra hne
  exact hxy.not_ge (hsep t ht x hx 1 α (Ne.symm hne) x
    (subset_closure (mem_frameEndpoints_self n t x)) y (subset_closure hy))

/-- An infinite orbit in the chart has precisely the two signs as approximate
spin return phases. -/
theorem hasApproximateSpinReturn_iff (ht : t ≤ s) (hx : x ∈ U)
    (hinf : (orbit n n t t x).Infinite) (a : ℂ) :
    HasApproximateSpinReturn n t x a ↔ a = 1 ∨ a = -1 := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hinf⟩
  have ht₀ := zero_lt_one.trans (one_lt_of_infinite hinf)
  rw [← sq_eq_one_iff]
  constructor
  · intro ha
    obtain ⟨η, hη, hnear⟩ := h.exists_near_frame_eq_one hn
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp
      (ha.mem_closure_frameEndpoints hn ht₀) η hη
    exact hnear t ht x hx _ y hy hd
  · exact hasApproximateSpinReturn_of_mem_closure_frameEndpoints hn ht₀
      (setOf_infinite_orbit_subset_diskUnion _ _ hinf)
      (subset_closure (mem_frameEndpoints_self n t x))

/-- All sufficiently short shifts are parallel to the labelled direction.
A single length cutoff works throughout the chart. -/
theorem exists_direction (hn : n ≠ 0) :
    ∃ δ > 0, ∀ t ≤ s, ∀ x ∈ U, ∀ v, FrameShift n t x v → ‖v‖ < δ →
      (v / (f x * V)).im = 0 := by
  obtain ⟨δ, hδ, hu⟩ := h.uniform
  refine ⟨δ, hδ, ?_⟩
  rintro t ht x hx v ⟨α, b, ha, hb⟩ hv
  have hα : ‖α‖ = 1 := norm_eq_one_of_pow_eq_one (ha.pow_fst_eq_one hn) hn
  obtain ⟨hy, hfy, hHy⟩ := (h.mono ht).transport_frame hn x hx _ ha
  obtain ⟨hz, hfz, hHz⟩ := (h.mono ht).transport_frame hn x hx _ hb
  dsimp only at hy hfy hHy hz hfz hHz
  have hd : dist (α * x + (b + α * v)) (α * x + b) < δ := by
    rwa [dist_eq_norm, add_sub_add_left_eq_sub, add_sub_cancel_left, norm_mul,
      hα, one_mul]
  have he := hHz.trans hHy.symm
  rw [segmentHeight, segmentHeight, hfz, hfy, (hu _ hz _ hy hd).2, sub_left_inj,
    ← sub_eq_zero, ← sub_im, ← sub_div, add_sub_add_left_eq_sub, add_sub_cancel_left,
    mul_assoc, mul_div_mul_left _ _ (norm_ne_zero_iff.mp (hα.trans_ne one_ne_zero))] at he
  exact he

/-- Independent arbitrarily short shifts are impossible even at the chart radius. -/
theorem not_hasSmallFrameBasis (hn : n ≠ 0) (ht : t ≤ s) (hx : x ∈ U) :
    ¬ HasSmallFrameBasis n t x := by
  obtain ⟨δ, hδ, hdir⟩ := h.exists_direction hn
  exact not_hasSmallFrameBasis_of_direction (h.norm_direction hn hx) hδ (hdir t ht x hx)

/-- The infinite critical orbits in a chart occupy only countably many levels. -/
theorem countable_image_critical (hs : criticalRadius n ≤ s) :
    (segmentHeight f g V ''
      {x ∈ U | (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite}).Countable := by
  by_cases hn : n = 0
  · refine countable_empty.mono ?_
    rintro _ ⟨x, ⟨-, hinf⟩, rfl⟩
    exact (order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hinf⟩ hn).elim
  obtain ⟨H, hH, hheight⟩ := exists_countable_set_of_critical_slice_heights hn
  obtain ⟨δ, hδ, hdir⟩ := h.exists_direction hn
  have hP : ({leftCenter, rightCenter} : Set ℂ).Countable := (countable_singleton _).insert _
  let level (v : (ℂ × ℝ) × ℂ × ℝ) := (v.2.1 / (v.1.1 * V)).im - v.2.2 - v.1.2
  refine ((h.finite.countable.prod (hP.prod hH)).image level).mono ?_
  rintro _ ⟨x, ⟨hx, hinf⟩, rfl⟩
  obtain ⟨a, c, hzero, ha, hc, hactive, hstep, -⟩ :=
    exists_infinite_switch_walk_of_infinite_orbit hn hinf
  have hfin := finite_switch_heights hδ (hdir _ hs x hx) hc hactive
    (reachableFrame_of_normalized_switch_walk hn hzero hc hactive hstep)
  have hmem := hheight (h.norm_direction hn hx) ha hc hactive hstep hfin 0
  rw [hzero] at hmem
  refine ⟨((f x, g x), c 0, ((c 0 - x) / (f x * V)).im), ⟨⟨x, hx, rfl⟩, hc 0, hmem⟩, ?_⟩
  simp only [level, sub_div, sub_im, sub_sub_cancel, segmentHeight]

/-- On any connected subset of critical infinite seeds, both labels and the
transverse height are constant. -/
theorem eq_of_isPreconnected (hs : criticalRadius n ≤ s) (hC : IsPreconnected C)
    (hsub : C ⊆ {x ∈ U | (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite})
    (hx : x ∈ C) (hy : y ∈ C) :
    f x = f y ∧ g x = g y ∧ segmentHeight f g V x = segmentHeight f g V y := by
  have hU : C ⊆ U := fun _ hz ↦ (hsub hz).1
  let L (z : ℂ) := ((f z, g z), segmentHeight f g V z)
  have hc := hC.image L ((h.continuousOn_labels.prodMk h.continuousOn).mono hU)
  have hcount := h.finite.countable.prod (h.countable_image_critical hs)
  have hsingle : (L '' C).Subsingleton := by
    refine hcount.isTotallyDisconnected _ ?_ hc
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, hU hz, rfl⟩, z, hsub hz, rfl⟩
  have he : L x = L y := hsingle (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  simpa only [L, Prod.mk.injEq, and_assoc] using he

/-- Every connected subset of critical infinite seeds in the chart lies on the
line through any of its points in that point's labelled direction. -/
theorem subset_realAffineLine (hs : criticalRadius n ≤ s) (hC : IsPreconnected C)
    (hsub : C ⊆ {x ∈ U | (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite})
    (hx : x ∈ C) : C ⊆ realAffineLine (x, f x * V) := by
  intro y hy
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit (hsub hx).2⟩
  have hne := norm_ne_zero_iff.mp ((h.norm_direction hn (hsub hx).1).trans_ne one_ne_zero)
  obtain ⟨hf, hg, he⟩ := h.eq_of_isPreconnected hs hC hsub hy hx
  rw [segmentHeight, segmentHeight, hf, hg, sub_left_inj, ← sub_eq_zero, ← sub_im,
    ← sub_div] at he
  let w := (y - x) / (f x * V)
  have hw : (w.re : ℂ) = w := by
    simpa only [show w.im = 0 from he, ofReal_zero, zero_mul, add_zero] using re_add_im w
  refine ⟨w.re, ?_⟩
  change x + (w.re : ℂ) * (f x * V) = y
  rw [hw, show w = (y - x) / (f x * V) from rfl, div_mul_cancel₀ _ hne, add_sub_cancel]

end TDCSG.CriticalRadius.IsSegmentChart

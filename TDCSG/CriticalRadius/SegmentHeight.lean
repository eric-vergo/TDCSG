/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SegmentChart
public import TDCSG.CriticalRadius.SegmentSeed
import TDCSG.Family.FrameReturnTube
import TDCSG.Family.SegmentLine

/-!
# Transverse height near a finite union of labelled segments

Both the frame label and the height of its line are constant on each segment.
Extend this pair of labels to a neighborhood. Thicken an invariant segment collar
inside it, leaving enough room to transfer every frame back to the collar at a
larger radius. The displacement from the collar rotates by the frame factor,
so its transverse component in the labelled coordinates stays fixed.
-/

public section

open Complex Metric Set TDCSG.Family

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r δ ε : ℝ} {K : Set ℂ} {p V : ℂ} {f : ℂ → ℂ}

private theorem finite_uniform_of_segments {T : Finset (ℂ × ℂ)}
    (hT : K = ⋃ e ∈ T, segment ℝ e.1 e.2) (c : ℂ → ℂ × ℝ)
    (he : ∀ e ∈ T, ∀ x ∈ segment ℝ e.1 e.2, c e.1 = c x) :
    (c '' K).Finite ∧ ∃ η > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < η → c x = c y := by
  classical
  have hcompact (e : ℂ × ℂ) : IsCompact (segment ℝ e.1 e.2) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  have hK : IsCompact K := by
    rw [hT]
    exact T.finite_toSet.isCompact_biUnion fun e _ ↦ hcompact e
  constructor
  · refine (T.finite_toSet.image fun e ↦ c e.1).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨e, het, hxe⟩ := mem_iUnion₂.mp (hT.subset hx)
    exact ⟨e, het, he e het x hxe⟩
  let W (l : ℂ × ℝ) := (⋃ e ∈ T.filter (fun e ↦ c e.1 ≠ l), segment ℝ e.1 e.2)ᶜ
  have hopen (l : ℂ × ℝ) : IsOpen (W l) :=
    (isClosed_biUnion_finset fun e _ ↦ (hcompact e).isClosed).isOpen_compl
  have hcover : K ⊆ ⋃ l, W l := by
    intro x _
    refine mem_iUnion.mpr ⟨c x, fun h ↦ ?_⟩
    obtain ⟨e, het, hxe⟩ := mem_iUnion₂.mp h
    obtain ⟨heT, hne⟩ := Finset.mem_filter.mp het
    exact hne (he e heT x hxe)
  have hlabel {x : ℂ} {l : ℂ × ℝ} (hx : x ∈ K) (hw : x ∈ W l) : c x = l := by
    obtain ⟨e, het, hxe⟩ := mem_iUnion₂.mp (hT.subset hx)
    rw [← he e het x hxe]
    by_contra h
    exact hw (mem_iUnion₂.mpr ⟨e, Finset.mem_filter.mpr ⟨het, h⟩, hxe⟩)
  obtain ⟨η, hη, hball⟩ := lebesgue_number_lemma_of_metric hK hopen hcover
  refine ⟨η, hη, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨l, hl⟩ := hball y hy
  exact (hlabel hx (hl hxy)).trans (hlabel hy (hl (mem_ball_self hη))).symm

private theorem IsLabelledSegmentUnion.exists_near_labels (hF : IsLabelledSegmentUnion n r K f V) :
    ∃ ρ > 0, ∃ (F : ℂ → ℂ) (G : ℂ → ℝ),
      ((fun y ↦ (F y, G y)) '' thickening ρ K).Finite ∧
      (∀ y ∈ thickening ρ K, ∀ z ∈ thickening ρ K,
        dist y z < ρ → F y = F z ∧ G y = G z) ∧
      (∀ y ∈ thickening ρ K, F y ^ n = 1) ∧
      ∀ x ∈ K, ∀ y, dist y x < ρ → F y = f x ∧ G y = (x / (f x * V)).im := by
  let c (x : ℂ) := (f x, (x / (f x * V)).im)
  obtain ⟨T, hT, hpar⟩ := hF.pieces
  have hc (e : ℂ × ℂ) (he : e ∈ T) (x : ℂ) (hx : x ∈ segment ℝ e.1 e.2) : c e.1 = c x := by
    have hs : segment ℝ e.1 e.2 ⊆ K :=
      fun _ h ↦ hT.symm.subset (mem_iUnion₂.mpr ⟨e, he, h⟩)
    have hl := hF.eq_of_segment (((convex_segment e.1 e.2).segment_subset
      (left_mem_segment ℝ _ _) hx).trans hs)
    have him : ((x - e.1) / (f e.1 * V)).im = 0 := by
      rw [segment_eq_image'] at hx
      obtain ⟨t, -, rfl⟩ := hx
      rw [add_sub_cancel_left, real_smul, mul_div_assoc, mul_im, hpar e he, ofReal_im]
      ring
    rw [sub_div, sub_im, sub_eq_zero] at him
    simp only [c, ← hl, him]
  obtain ⟨hfin, η, hη, hnear⟩ := finite_uniform_of_segments hT c hc
  let ρ := η / 3
  have hρ : 0 < ρ := by positivity
  have hbase : ∀ y ∈ thickening ρ K, ∃ x ∈ K, dist y x < ρ :=
    fun _ hy ↦ mem_thickening_iff.mp hy
  choose! a ha hd using hbase
  refine ⟨ρ, hρ, fun y ↦ f (a y), fun y ↦ (c (a y)).2, hfin.subset ?_, ?_,
    fun y hy ↦ hF.pow _ (ha y hy), ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨a y, ha y hy, rfl⟩
  · intro y hy z hz hyz
    apply Prod.mk.inj (hnear _ (ha y hy) _ (ha z hz) ?_)
    apply (dist_triangle4 (a y) y z (a z)).trans_lt
    rw [dist_comm (a y)]
    linarith only [hd y hy, hd z hz, hyz, show 3 * ρ = η by unfold ρ; ring]
  · intro x hx y hyx
    have hy := mem_thickening_iff.mpr ⟨x, hx, hyx⟩
    apply Prod.mk.inj (hnear _ (ha y hy) _ hx ?_)
    apply (dist_triangle (a y) y x).trans_lt
    rw [dist_comm (a y)]
    linarith only [hd y hy, hyx, hρ, show 3 * ρ = η by unfold ρ; ring]

private theorem exists_transferred_endpoint {s : ℝ} {y z w α : ℂ} (hn : n ≠ 0)
    (hz : z ∈ frameEndpoints n r y α) (hd : dist y w ≤ s - r) :
    ∃ v ∈ frameEndpoints n s w α, dist z v = dist y w ∧ z - v = α * (y - w) := by
  have hf := (mem_frameEndpoints_iff_reachableFrame hn).mp hz
  have hα : ‖α‖ = 1 := norm_eq_one_of_pow_eq_one (hf.pow_fst_eq_one hn) hn
  let v := α * w + (z - α * y)
  have hdiff : z - v = α * (y - w) := by unfold v; ring
  refine ⟨v, (mem_frameEndpoints_iff_reachableFrame hn).mpr ?_, ?_, hdiff⟩
  · rw [show v - α * w = z - α * y from add_sub_cancel_left _ _]
    exact hf.of_dist_le (by rwa [dist_comm])
  · rw [dist_eq_norm, hdiff, norm_mul, hα, one_mul, dist_eq_norm]

/-- At a slightly larger radius a thin open neighborhood of the labelled segments
carries the same frame labels and a conserved transverse displacement. -/
theorem IsLabelledSegmentUnion.exists_segmentChart (hF : IsLabelledSegmentUnion n r K f V)
    (hn : n ≠ 0) (hV : ‖V‖ = 1) (hVa : IsAlgebraic ℚ V) (hε : 0 < ε) :
    ∃ s > r, ∃ U F G, K ⊆ U ∧ U ⊆ thickening ε K ∧
      IsSegmentChart n s U F G V ∧ ∀ x ∈ K, segmentHeight F G V x = 0 := by
  obtain ⟨ρ, hρ, F, G, hfin, hunif, hpow, hlabel⟩ := hF.exists_near_labels
  obtain ⟨b₀, hb₀, hcollar⟩ := hF.exists_pos_transport_segmentCollar hn hV
  obtain ⟨b, hb, hsmall⟩ := exists_between (lt_min hb₀ (half_pos (lt_min hε hρ)))
  obtain ⟨hb', hb''⟩ := lt_min_iff.mp hsmall
  obtain ⟨t, hrt, hit⟩ := hcollar b ⟨hb, hb'⟩
  obtain ⟨s, hrs, hst⟩ := exists_between hrt
  let d := min b (t - s)
  have hd : 0 < d := lt_min hb (sub_pos.mpr hst)
  let U := thickening d (segmentCollar K f V b)
  have hlocal (x : ℂ) (hx : x ∈ K) (u : ℝ) (hu : |u| ≤ b) (y : ℂ)
      (hy : dist y (x + u • (f x * V)) < d) :
      dist y x < min ε ρ ∧ F y = f x ∧
        segmentHeight F G V y = ((y - (x + u • (f x * V))) / (f x * V)).im := by
    have hunit := hF.norm_direction hn hV hx
    have hdist : dist y x < min ε ρ := by
      apply (dist_triangle y (x + u • (f x * V)) x).trans_lt
      rw [dist_eq_norm (x + _), add_sub_cancel_left, norm_smul, hunit, mul_one, Real.norm_eq_abs]
      linarith only [hy.trans_le (min_le_left ..), hu, hb'']
    obtain ⟨hfy, hgy⟩ := hlabel x hx y (hdist.trans_le (min_le_right ..))
    refine ⟨hdist, hfy, ?_⟩
    have hne := norm_ne_zero_iff.mp (hunit.trans_ne one_ne_zero)
    rw [segmentHeight, hfy, hgy, sub_div, add_div, real_smul, mul_div_cancel_right₀ _ hne,
      sub_im, add_im, ofReal_im, add_zero]
  have hsub : U ⊆ thickening (min ε ρ) K := by
    intro y hy
    obtain ⟨_, ⟨x, hx, u, hu, rfl⟩, hd⟩ := mem_thickening_iff.mp hy
    exact mem_thickening_iff.mpr ⟨x, hx, (hlocal x hx u hu y hd).1⟩
  have hnear := hsub.trans (thickening_mono (min_le_right ..) K)
  refine ⟨s, hrs, U, F, G, ?_, hsub.trans (thickening_mono (min_le_left ..) K),
    ⟨isOpen_thickening, hfin.subset (image_mono hnear),
      ⟨ρ, hρ, fun y hy z hz ↦ hunif y (hnear hy) z (hnear hz)⟩,
      fun y hy ↦ hpow y (hnear hy), hV, hVa, ?_⟩, ?_⟩
  · exact fun x hx ↦ self_subset_thickening hd _
      ⟨x, hx, 0, by simpa using hb.le, by simp⟩
  · intro y hy α z hz
    obtain ⟨_, ⟨x, hx, u, hu, rfl⟩, hyw⟩ := mem_thickening_iff.mp hy
    obtain ⟨v, hv, hdist, heq⟩ :=
      exists_transferred_endpoint hn hz (hyw.le.trans (min_le_right ..))
    obtain ⟨x', hx', hf', u', hu', rfl⟩ := hit x hx u hu α v hv
    have hzv := hdist.trans_lt hyw
    obtain ⟨-, hfy, hgy⟩ := hlocal x hx u hu y hyw
    obtain ⟨-, hfz, hgz⟩ := hlocal x' hx' u' hu' z hzv
    refine ⟨mem_thickening_iff.mpr ⟨_, ⟨x', hx', u', hu', rfl⟩, hzv⟩,
      by rw [hfz, hf', hfy], ?_⟩
    have hα := norm_eq_one_of_pow_eq_one (pow_eq_one_of_mem_closure_frameEndpoints hn
      (subset_closure hz)) hn
    rw [hgz, hgy, heq, hf', mul_assoc,
      mul_div_mul_left _ _ (norm_ne_zero_iff.mp (hα.trans_ne one_ne_zero))]
  · intro x hx
    obtain ⟨hfx, hgx⟩ := hlabel x hx x (by simpa using hρ)
    rw [segmentHeight, hfx, hgx, sub_self]

/-- Orbit limits from a point in a labelled segment union that occur at every
larger radius still belong to the union. -/
theorem IsLabelledSegmentUnion.iInter_closure_orbit_subset
    (hF : IsLabelledSegmentUnion n r K f V) (hn : n ≠ 0)
    (hV : ‖V‖ = 1) (hVa : IsAlgebraic ℚ V) (hp : p ∈ K) :
    (⋂ t > r, closure (orbit n n t t p)) ⊆ K := by
  have hclosed : IsClosed K := by
    obtain ⟨T, hT, -⟩ := hF.pieces
    rw [hT]
    refine isClosed_biUnion_finset fun e _ ↦ ?_
    rw [segment_eq_image']
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  calc
    (⋂ t > r, closure (orbit n n t t p)) ⊆ ⋂ ε > (0 : ℝ), cthickening ε K := by
      refine subset_iInter₂ fun ε hε z hz ↦ ?_
      obtain ⟨s, hs, U, F, G, hKU, hU, hchart, -⟩ := hF.exists_segmentChart hn hV hVa hε
      have hsub : orbit n n s s p ⊆ U := by
        rw [← image_reachableFrames_eq_orbit hn]
        rintro _ ⟨a, ha, rfl⟩
        exact (hchart.transport_frame hn p (hKU hp) a ha).1
      exact closure_minimal (hsub.trans (hU.trans (thickening_subset_cthickening ε K)))
        isClosed_cthickening (mem_iInter₂.mp hz s hs)
    _ = K := (closure_eq_iInter_cthickening K).symm.trans hclosed.closure_eq

/-- A frame label on a minimal strict set covered by lines extends to a chart
in any algebraic unit direction shared by the short shifts of the seed. -/
theorem IsSegmentFrameLabel.exists_segmentChart (hF : IsSegmentFrameLabel n r K p f)
    (hK : IsMinimalStrictSet n r K) (hline : CoveredByLines K)
    (hV : ‖V‖ = 1) (hVa : IsAlgebraic ℚ V) (hδ : 0 < δ)
    (hdir : ∀ v : ℂ, FrameShift n r p v → ‖v‖ < δ → (v / V).im = 0) (hε : 0 < ε) :
    ∃ s > r, ∃ U F G, K ⊆ U ∧ U ⊆ thickening ε K ∧
      IsSegmentChart n s U F G V ∧ ∀ x ∈ K, segmentHeight F G V x = 0 :=
  (hF.isLabelledSegmentUnion hK hline hδ hdir).exists_segmentChart
    hK.order_ne_zero hV hVa hε

/-- A rigid minimal strict set has arbitrarily small open neighborhoods carrying
a transverse height which vanishes on the set and is conserved at a radius
strictly above the critical radius. -/
theorem HasSegmentRigidity.exists_segmentChart (h : HasSegmentRigidity n K)
    (hK : IsMinimalStrictSet n (criticalRadius n) K) (hε : 0 < ε) :
    ∃ s > criticalRadius n, ∃ U f g V, K ⊆ U ∧ U ⊆ thickening ε K ∧
      IsSegmentChart n s U f g V ∧ ∀ x ∈ K, segmentHeight f g V x = 0 := by
  obtain ⟨p, hp, f, hF⟩ := h.label
  obtain ⟨s, hs, ⟨T, hT⟩, hbase⟩ := h.exists_gt_not_hasSmallFrameBasis hK
  have hline : CoveredByLines K := ⟨T, fun x hx ↦ hT x
    (mem_iUnion₂.mpr ⟨x, hx, subset_closure (mem_orbit_self _ _ _ _ _)⟩)⟩
  have hinf := hK.infinite p hp
  obtain ⟨V, δ, hV, hδ, hdir⟩ := exists_direction_of_not_hasSmallFrameBasis hK.order_ne_zero
    hinf (fun hb ↦ hbase p hp (hb.mono hs.le))
  have hVa := (isAlgebraic_criticalRadius_iff_isAlgebraic_frame_height hinf hV hδ hdir).1
  obtain ⟨s, hs, U, F, G, hU, hsub, hchart, hzero⟩ :=
    hF.exists_segmentChart hK hline hV hVa hδ hdir hε
  exact ⟨s, hs, U, F, G, V, hU, hsub, hchart, hzero⟩

end TDCSG.CriticalRadius

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SegmentCollar
public import TDCSG.CriticalRadius.SegmentFrameLabel
public import TDCSG.Family.ApproximateSpinReturn
import TDCSG.Family.SegmentCrossing

/-!
# Invariant extensions of labelled segments

The label rotates the short-shift direction into the direction of each segment.
Extending every segment by the same small amount gives a set invariant under
all disk moves at some larger radius. Keeping track of the labels during this
extension rules out nearby returns with nonidentity factor even at that radius.
-/

@[expose] public section

open Complex Filter Metric Set TDCSG.Family
open scoped Topology

namespace TDCSG.CriticalRadius

/-- Extend each point along its labelled direction by at most `ε` on either side. -/
noncomputable def segmentCollar (K : Set ℂ) (f : ℂ → ℂ) (V : ℂ) (ε : ℝ) : Set ℂ :=
  {y | ∃ x ∈ K, ∃ u : ℝ, |u| ≤ ε ∧ y = x + u • (f x * V)}

/-- A finite union of closed segments with transported root labels. On each
piece the labelled direction is parallel to the segment. Degenerate pieces
allow points which lie on no nontrivial segment. -/
structure IsLabelledSegmentUnion (n : ℕ) (r : ℝ) (K : Set ℂ) (f : ℂ → ℂ) (V : ℂ) : Prop where
  pieces : ∃ T : Finset (ℂ × ℂ), K = (⋃ e ∈ T, segment ℝ e.1 e.2) ∧
    ∀ e ∈ T, ((e.2 - e.1) / (f e.1 * V)).im = 0
  uniform : ∃ ε > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < ε → f x = f y
  pow : ∀ x ∈ K, f x ^ n = 1
  transport : ∀ z ∈ K, ∀ β y, y ∈ frameEndpoints n r z β → y ∈ K ∧ f y = β * f z

variable {n : ℕ} {r δ : ℝ} {K : Set ℂ} {p V a b : ℂ} {f : ℂ → ℂ}

private theorem eq_of_uniform_of_segment
    (hunif : ∃ ε > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < ε → f x = f y)
    (hab : segment ℝ a b ⊆ K) : f a = f b := by
  obtain ⟨η, hη, hnear⟩ := hunif
  refine (convex_segment (𝕜 := ℝ) a b).isPreconnected.induction₂ (fun x y ↦ f x = f y) ?_
    (fun _ _ _ _ _ _ h h' ↦ h.trans h') (fun _ _ _ _ h ↦ h.symm)
    (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
  intro x hx
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hη)]
    with y hy hyx
  exact (hnear y (hab hy) x (hab hx) hyx).symm

namespace IsSegmentFrameLabel

variable (hF : IsSegmentFrameLabel n r K p f)
include hF

/-- Each segment carries one label, including its endpoints. -/
theorem eq_of_segment (hab : segment ℝ a b ⊆ K) : f a = f b :=
  eq_of_uniform_of_segment hF.uniform hab

private theorem norm_direction (hn : n ≠ 0) (hV : ‖V‖ = 1) (ha : a ∈ K) :
    ‖f a * V‖ = 1 := by
  rw [norm_mul, norm_eq_one_of_pow_eq_one (hF.pow _ ha) hn, hV, one_mul]

/-- The labelled direction is parallel to every segment through the point. -/
theorem im_div_eq_zero_of_segment (hn : n ≠ 0) (hδ : 0 < δ)
    (hdir : ∀ v : ℂ, FrameShift n r p v → ‖v‖ < δ → (v / V).im = 0)
    (hab : segment ℝ a b ⊆ K) : ((b - a) / (f a * V)).im = 0 := by
  have hsub : K ⊆ closure (orbit n n r r p) :=
    fun x hx ↦ closure_mono (frameEndpoints_subset_orbit hn) ((hF.eq_iff x hx (f x)).mp rfl)
  obtain ⟨α, -, ha, h⟩ := exists_frame_direction_of_segment hn hδ hdir (hab.trans hsub)
  rwa [(hF.eq_iff _ (hab (left_mem_segment ℝ a b)) α).mpr ha]

private theorem dist_shift (hn : n ≠ 0) (hV : ‖V‖ = 1) (hx : a ∈ K) (t : ℝ) :
    dist (a + t • (f a * V)) a = |t| := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hF.norm_direction hn hV hx,
    mul_one, Real.norm_eq_abs]

variable (hK : IsMinimalStrictSet n r K) (hline : CoveredByLines K)
    (hV : ‖V‖ = 1) (hδ : 0 < δ)
    (hdir : ∀ v : ℂ, FrameShift n r p v → ‖v‖ < δ → (v / V).im = 0)

include hK hline hδ hdir in
/-- A frame-labelled minimal set covered by lines splits into labelled segments
in any common direction of the short shifts at its seed. -/
theorem isLabelledSegmentUnion : IsLabelledSegmentUnion n r K f V := by
  obtain ⟨T, hT⟩ := hK.exists_segmentUnion_of_coveredByLines hline
  refine ⟨⟨T, hT, fun e he ↦ ?_⟩, hF.uniform, hF.pow, hF.transport⟩
  exact hF.im_div_eq_zero_of_segment hK.order_ne_zero hδ hdir
    (fun _ h ↦ hT.symm.subset (mem_iUnion₂.mpr ⟨e, he, h⟩))

include hK hline hV hδ hdir

/-- The extensions lie in a fixed finite family of lines for all widths. -/
theorem coveredByLines_segmentCollar (ε : ℝ) : CoveredByLines (segmentCollar K f V ε) := by
  classical
  obtain ⟨T, hT⟩ := hK.exists_segmentUnion_of_coveredByLines hline
  let L (e : ℂ × ℂ) := (e.1, f e.1 * V)
  refine ⟨T.image L, ?_⟩
  rintro _ ⟨x, hx, t, -, rfl⟩
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp (hT.subset hx)
  have hs : segment ℝ e.1 e.2 ⊆ K := fun _ h ↦ hT.symm.subset (mem_iUnion₂.mpr ⟨e, he, h⟩)
  have hseg := ((convex_segment e.1 e.2).segment_subset (left_mem_segment ℝ _ _) hxe).trans hs
  have him := hF.im_div_eq_zero_of_segment hK.order_ne_zero hδ hdir hseg
  have hd := norm_ne_zero_iff.mp ((hF.norm_direction hK.order_ne_zero hV
    (hs (left_mem_segment ℝ _ _))).trans_ne one_ne_zero)
  let u := (x - e.1) / (f e.1 * V)
  have hu : (u.re : ℂ) = u := by simpa [u, him] using re_add_im u
  refine ⟨L e, Finset.mem_image_of_mem _ he, u.re + t, ?_⟩
  simp only [L, ← hF.eq_of_segment hseg, ofReal_add, hu, add_mul, real_smul]
  rw [show u * (f e.1 * V) = x - e.1 from div_mul_cancel₀ _ hd]
  abel

end IsSegmentFrameLabel

namespace IsLabelledSegmentUnion

variable (hF : IsLabelledSegmentUnion n r K f V)
include hF

/-- The label is constant even across the joins of a segment in the union. -/
theorem eq_of_segment (hab : segment ℝ a b ⊆ K) : f a = f b :=
  eq_of_uniform_of_segment hF.uniform hab

/-- The labelled directions are unit vectors. -/
theorem norm_direction (hn : n ≠ 0) (hV : ‖V‖ = 1) (ha : a ∈ K) :
    ‖f a * V‖ = 1 := by
  rw [norm_mul, norm_eq_one_of_pow_eq_one (hF.pow _ ha) hn, hV, one_mul]

variable (hn : n ≠ 0) (hV : ‖V‖ = 1)
include hn hV

private theorem eventually_segment_disks :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ s in 𝓝[>] r,
      ∀ x ∈ K, ∀ t : ℝ, |t| ≤ ε → ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ),
        dist (x + t • (f x * V)) c ≤ s →
        ∃ z ∈ K, f z = f x ∧ dist z c ≤ r ∧
          ∃ u : ℝ, |u| ≤ ε ∧ x + t • (f x * V) = z + u • (f z * V) := by
  obtain ⟨T, hT, hpar⟩ := hF.pieces
  have hs (e : ℂ × ℂ) (he : e ∈ T) : segment ℝ e.1 e.2 ⊆ K :=
    fun _ h ↦ hT.symm.subset (mem_iUnion₂.mpr ⟨e, he, h⟩)
  let C : Set ℂ := {leftCenter, rightCenter}
  have hC : C.Finite := (finite_singleton _).insert _
  let d (e : ℂ × ℂ) := f e.1 * V
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ s in 𝓝[>] r, ∀ e ∈ T, ∀ c ∈ C,
      ∀ x ∈ segment ℝ e.1 e.2, ∀ t : ℝ, |t| ≤ ε → dist (x + t • d e) c ≤ s →
      ∃ z ∈ segment ℝ e.1 e.2, dist z c ≤ r ∧ ∃ u : ℝ, |u| ≤ ε ∧ x + t • d e = z + u • d e := by
    simp_rw [eventually_all_finset, eventually_all_finite hC]
    intro e he c _
    have hd : d e ≠ 0 := norm_ne_zero_iff.mp ((hF.norm_direction hn hV
      (hs e he (left_mem_segment ℝ _ _))).trans_ne one_ne_zero)
    obtain ⟨ε₀, hε₀, h⟩ := exists_pos_segment_contact_of_le (R := r) (c := c) hd
      (hpar e he)
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    obtain ⟨s, hrs, hit⟩ := h ε hε
    filter_upwards [Ioo_mem_nhdsGT hrs] with s' hs' x hx t ht hle
    exact hit x hx t ht (hle.trans hs'.2.le)
  filter_upwards [hall] with ε hε
  filter_upwards [hε] with s h x hx t ht c hc hle
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp (hT.subset hx)
  have hl {y : ℂ} (hy : y ∈ segment ℝ e.1 e.2) : f y = f e.1 :=
    (hF.eq_of_segment (((convex_segment e.1 e.2).segment_subset
      (left_mem_segment ℝ _ _) hy).trans (hs e he))).symm
  rw [hl hxe] at hle
  obtain ⟨z, hz, hzc, u, hu, heq⟩ := h e he c hc x hxe t ht hle
  exact ⟨z, hs e he hz, (hl hz).trans (hl hxe).symm, hzc, u, hu, by rw [hl hxe, hl hz]; exact heq⟩

/-- Frames at a slightly larger radius preserve the extension and transport the
label of its base point by their linear part. -/
theorem exists_pos_transport_segmentCollar :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀, ∃ s > r, ∀ x ∈ K, ∀ t : ℝ, |t| ≤ ε →
      ∀ α y, y ∈ frameEndpoints n s (x + t • (f x * V)) α →
        ∃ z ∈ K, f z = α * f x ∧ ∃ u : ℝ, |u| ≤ ε ∧ y = z + u • (f z * V) := by
  obtain ⟨ε₀, hε₀, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hF.eventually_segment_disks hn hV)
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨s, hs, hit⟩ := (eventually_mem_nhdsWithin.and (h hε)).exists
  refine ⟨s, hs, fun x hx t ht ↦ ?_⟩
  let w := x + t • (f x * V)
  have hframe {g : ℂ × ℂ} (hg : ReachableFrame n s w g) :
      ∃ z ∈ K, f z = g.1 * f x ∧ ∃ u : ℝ, |u| ≤ ε ∧
        g.1 * w + g.2 = z + u • (f z * V) := by
    induction hg with
    | one => exact ⟨x, hx, (one_mul _).symm, t, ht, by rw [one_mul, add_zero]⟩
    | @step α b c _ hc hmem ih =>
      obtain ⟨y, hy, hfy, v, hv, hyw⟩ := ih
      have hle : dist (y + v • (f y * V)) c ≤ s := hyw ▸ mem_closedBall.mp hmem
      obtain ⟨z, hz, hfz, hzc, u, hu, hzu⟩ := hit y hy v hv c hc hle
      let q := Letter.factor n .a
      have hrot : rotation n c z ∈ frameEndpoints n r z q := by
        rw [mem_frameEndpoints_iff_reachableFrame hn]
        have hstep := ReachableFrame.step (n := n) (p := z) (r := r) .one hc
          (by simpa only [one_mul, add_zero] using (mem_closedBall.mpr hzc))
        convert hstep using 1
        refine Prod.ext (mul_one q).symm ?_
        simp only [q, rotation, Letter.factor]
        ring
      obtain ⟨hz', hf'⟩ := hF.transport z hz q _ hrot
      have hw : α * w + b = z + u • (f z * V) := hyw.trans hzu
      refine ⟨_, hz', ?_, u, hu, ?_⟩
      · rw [hf', hfz, hfy]
        exact (mul_assoc _ _ _).symm
      · rw [hf']
        change q * α * w + (c + q * (b - c)) = c + q * (z - c) + u • (q * f z * V)
        simp only [real_smul] at hw ⊢
        linear_combination q * hw
  intro α y hy
  simpa only [w, add_sub_cancel] using hframe ((mem_frameEndpoints_iff_reachableFrame hn).mp hy)

end IsLabelledSegmentUnion

namespace IsSegmentFrameLabel

variable (hF : IsSegmentFrameLabel n r K p f)
    (hK : IsMinimalStrictSet n r K) (hline : CoveredByLines K)
    (hV : ‖V‖ = 1) (hδ : 0 < δ)
    (hdir : ∀ v : ℂ, FrameShift n r p v → ‖v‖ < δ → (v / V).im = 0)

include hF hK hline hV hδ hdir

/-- Frames at a slightly larger radius preserve the extension and transport the
label of its base point by their linear part. -/
theorem exists_pos_transport_segmentCollar :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀, ∃ s > r, ∀ x ∈ K, ∀ t : ℝ, |t| ≤ ε →
      ∀ α y, y ∈ frameEndpoints n s (x + t • (f x * V)) α →
        ∃ z ∈ K, f z = α * f x ∧ ∃ u : ℝ, |u| ≤ ε ∧ y = z + u • (f z * V) :=
  (hF.isLabelledSegmentUnion hK hline hδ hdir).exists_pos_transport_segmentCollar
    hK.order_ne_zero hV

/-- Every sufficiently small extension along the labelled directions is invariant
under the full action at some larger radius, and still covered by finitely many lines. -/
theorem exists_pos_invariant_segmentCollar_of_label :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀, CoveredByLines (segmentCollar K f V ε) ∧
      K ⊆ segmentCollar K f V ε ∧ segmentCollar K f V ε ⊆ cthickening ε K ∧
      ∃ s > r, ∀ z ∈ segmentCollar K f V ε, orbit n n s s z ⊆ segmentCollar K f V ε := by
  obtain ⟨ε₀, hε₀, hall⟩ := hF.exists_pos_transport_segmentCollar hK hline hV hδ hdir
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨s, hs, hit⟩ := hall ε hε
  have hn := hK.order_ne_zero
  refine ⟨hF.coveredByLines_segmentCollar hK hline hV hδ hdir ε, ?_, ?_, s, hs, ?_⟩
  · exact fun x hx ↦ ⟨x, hx, 0, by simpa using hε.1.le, by simp⟩
  · rintro _ ⟨x, hx, u, hu, rfl⟩
    exact closedBall_subset_cthickening hx ε
      (mem_closedBall.mpr ((hF.dist_shift hn hV hx u).trans_le hu))
  · rintro _ ⟨x, hx, t, ht, rfl⟩
    rw [← image_reachableFrames_eq_orbit hn]
    rintro _ ⟨⟨α, b⟩, hg, rfl⟩
    obtain ⟨z, hz, -, hu⟩ := hit x hx t ht α (α * (x + t • (f x * V)) + b)
      ((mem_frameEndpoints_iff_reachableFrame hn).mpr (by rw [add_sub_cancel_left]; exact hg))
    exact ⟨z, hz, hu⟩

/-- At some larger radius, every sufficiently near return from any point of the
minimal strict set has identity linear factor. -/
theorem exists_gt_near_frame_eq_one :
    ∃ s > r, ∃ η > 0, ∀ x ∈ K, ∀ α y, y ∈ frameEndpoints n s x α → dist x y < η → α = 1 := by
  obtain ⟨ε₀, hε₀, hall⟩ := hF.exists_pos_transport_segmentCollar hK hline hV hδ hdir
  obtain ⟨δ', hδ', hnear⟩ := hF.uniform
  obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min hε₀ (half_pos hδ'))
  obtain ⟨s, hs, hit⟩ := hall ε ⟨hε, (lt_min_iff.mp hε').1⟩
  refine ⟨s, hs, ε, hε, fun x hx α y hy hxy ↦ ?_⟩
  obtain ⟨z, hz, hfz, u, hu, hyz⟩ := hit x hx 0 (by simpa using hε.le) α y (by simpa using hy)
  have hd : dist y z ≤ ε := hyz.symm ▸ (hF.dist_shift hK.order_ne_zero hV hz u).trans_le hu
  have he := hnear x hx z hz (by linarith only [dist_triangle x y z, hxy, hd,
    (lt_min_iff.mp hε').2])
  exact mul_right_cancel₀ (norm_ne_zero_iff.mp
    ((norm_eq_one_of_pow_eq_one (hF.pow _ hx) hK.order_ne_zero).trans_ne one_ne_zero))
    (hfz.symm.trans (he.symm.trans (one_mul _).symm))

/-- The only approximate spin return phases are the two signs, throughout
an interval extending strictly above the original radius. -/
theorem exists_gt_hasApproximateSpinReturn_iff :
    ∃ s > r, ∀ t ∈ Icc r s, ∀ x ∈ K, ∀ a, HasApproximateSpinReturn n t x a ↔ a = 1 ∨ a = -1 := by
  obtain ⟨s, hs, η, hη, hnear⟩ := hF.exists_gt_near_frame_eq_one hK hline hV hδ hdir
  refine ⟨s, hs, fun t ht x hx a ↦ ?_⟩
  have hn := hK.order_ne_zero
  have hinf := (hK.infinite x hx).mono (orbit_mono n n ht.1 ht.1 x)
  have ht₀ := zero_lt_one.trans (one_lt_of_infinite hinf)
  rw [← sq_eq_one_iff]
  constructor
  · intro ha
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp
      (ha.mem_closure_frameEndpoints hn ht₀) η hη
    exact hnear x hx _ y ((mem_frameEndpoints_iff_reachableFrame hn).mpr
      (((mem_frameEndpoints_iff_reachableFrame hn).mp hy).mono ht.2)) hxy
  · exact hasApproximateSpinReturn_of_mem_closure_frameEndpoints hn ht₀
      (setOf_infinite_orbit_subset_diskUnion _ _ hinf)
      (subset_closure (mem_frameEndpoints_self n t x))

end IsSegmentFrameLabel

end TDCSG.CriticalRadius

end

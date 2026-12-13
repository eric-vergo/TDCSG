/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.FrameReturnTube
import TDCSG.Family.FrameOverlap
import TDCSG.Family.SegmentLine

/-!
# Crossings of segments in orbit closures

Two nonparallel segments through the same point of a line-covered orbit closure
give two limiting frames with nonparallel directions.
-/

@[expose] public section

open Complex Metric Polynomial Set TDCSG.CriticalRadius

namespace TDCSG.Family

variable {n : ℕ} {R δ : ℝ} {p z x y V : ℂ}

private theorem im_div_sub_eq_zero_of_mem_closure_frameEndpoints {α u : ℂ}
    (hn : n ≠ 0) (hδ : 0 < δ)
    (hdir : ∀ v : ℂ, FrameShift n R p v → ‖v‖ < δ → (v / V).im = 0)
    (hz : z ∈ closure (frameEndpoints n R p α))
    (hu : u ∈ closure (frameEndpoints n R p α)) (huz : dist u z < δ / 2) :
    ((u - z) / (α * V)).im = 0 := by
  obtain ⟨a, ha, hza⟩ := Metric.mem_closure_iff.mp hz (δ / 2) (half_pos hδ)
  have hα := norm_eq_one_of_pow_eq_one
    (((mem_frameEndpoints_iff_reachableFrame hn).mp ha).pow_fst_eq_one hn) hn
  let A := {w : ℂ | ((w - a) / (α * V)).im = 0}
  have hA : IsClosed A := isClosed_eq (by fun_prop) continuous_const
  have hsub : ball a δ ∩ frameEndpoints n R p α ⊆ A := by
    rintro w ⟨hw, hw'⟩
    change ((w - a) / (α * V)).im = 0
    rw [← div_div]
    apply hdir _ (frameShift_of_mem_frameEndpoints hn ha hw')
    rwa [norm_div, hα, div_one, ← dist_eq_norm]
  have hheight {w : ℂ} (hw : dist w a < δ) (hw' : w ∈ closure (frameEndpoints n R p α)) :
      ((w - a) / (α * V)).im = 0 :=
    closure_minimal hsub hA (isOpen_ball.inter_closure ⟨hw, hw'⟩)
  have hzu := hheight (by linarith : dist z a < δ) hz
  have huu := hheight (by linarith [dist_triangle u z a] : dist u a < δ) hu
  simpa only [← sub_im, ← sub_div, sub_sub_sub_cancel_right, sub_zero] using sub_eq_zero.mpr
    (huu.trans hzu.symm)

/-- A segment in the orbit closure starts in a limiting frame whose image of the
short-shift direction is parallel to the segment. -/
theorem exists_frame_direction_of_segment (hn : n ≠ 0) (hδ : 0 < δ)
    (hdir : ∀ v : ℂ, FrameShift n R p v → ‖v‖ < δ → (v / V).im = 0)
    (hx : segment ℝ z x ⊆ closure (orbit n n R R p)) :
    ∃ α : ℂ, α ^ n = 1 ∧ z ∈ closure (frameEndpoints n R p α) ∧
      ((x - z) / (α * V)).im = 0 := by
  classical
  let U := nthRootsFinset n (1 : ℂ)
  let C (α : ℂ) := closure (frameEndpoints n R p α)
  have hroot (α : ℂ) : α ∈ U ↔ α ^ n = 1 := mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _
  have hcover : closure (orbit n n R R p) ⊆ ⋃ α ∈ U, C α := by
    refine closure_minimal ?_ (isClosed_biUnion_finset fun _ _ ↦ isClosed_closure)
    rw [← image_reachableFrames_eq_orbit hn]
    rintro _ ⟨⟨α, b⟩, hf, rfl⟩
    refine mem_iUnion₂.mpr ⟨α, (hroot α).mpr (hf.pow_fst_eq_one hn), subset_closure
      ((mem_frameEndpoints_iff_reachableFrame hn).mpr ?_)⟩
    simpa only [add_sub_cancel_left] using (show ReachableFrame n R p (α, b) from hf)
  let D := ⋃ α ∈ U.filter (fun α ↦ z ∉ C α), C α
  have hD : IsClosed D := isClosed_biUnion_finset fun _ _ ↦ isClosed_closure
  have hz : z ∈ Dᶜ := by
    intro h
    obtain ⟨α, hα, hz⟩ := mem_iUnion₂.mp h
    exact (Finset.mem_filter.mp hα).2 hz
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD.isOpen_compl z hz
  let f (t : ℝ) := z + t • (x - z)
  have hf : Continuous f := by fun_prop
  let N := f ⁻¹' ball z (min ε (δ / 2))
  have hN : IsOpen N := isOpen_ball.preimage hf
  have hzN : 0 ∈ N := by
    change dist (f 0) z < _
    simpa [f] using lt_min hε (half_pos hδ)
  obtain ⟨η, hη, hnear⟩ := Metric.isOpen_iff.mp hN 0 hzN
  let t := min (η / 2) 1
  have ht : 0 < t := lt_min (half_pos hη) zero_lt_one
  have htball : t ∈ ball 0 η := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (half_lt_self hη)
  have hft : f t ∈ segment ℝ z x := by
    rw [segment_eq_image']
    exact ⟨t, ⟨ht.le, min_le_right _ _⟩, rfl⟩
  obtain ⟨α, hα, hftC⟩ := mem_iUnion₂.mp (hcover (hx hft))
  have hdist : dist (f t) z < min ε (δ / 2) := hnear htball
  have hzC : z ∈ C α := by
    by_contra hzC
    exact hball (lt_of_lt_of_le hdist (min_le_left _ _))
      (mem_iUnion₂.mpr ⟨α, Finset.mem_filter.mpr ⟨hα, hzC⟩, hftC⟩)
  have h := im_div_sub_eq_zero_of_mem_closure_frameEndpoints hn hδ hdir hzC hftC
    (hdist.trans_le (min_le_right _ _))
  refine ⟨α, (hroot α).mp hα, hzC, ?_⟩
  rw [show f t - z = t • (x - z) from add_sub_cancel_left _ _, real_smul, mul_div_assoc,
    mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left ht.ne'

/-- Two nonparallel segments give two limiting frames that carry the seed direction
to nonparallel directions. -/
theorem exists_transverse_frame_overlap_of_segments (hn : n ≠ 0)
    (hV : ‖V‖ = 1) (hδ : 0 < δ)
    (hdir : ∀ v : ℂ, FrameShift n R p v → ‖v‖ < δ → (v / V).im = 0)
    (hx : segment ℝ z x ⊆ closure (orbit n n R R p))
    (hy : segment ℝ z y ⊆ closure (orbit n n R R p))
    (hcross : determinant (x - z) (y - z) ≠ 0) :
    ∃ α β : ℂ, z ∈ closure (frameEndpoints n R p α) ∧
      z ∈ closure (frameEndpoints n R p β) ∧ determinant (α * V) (β * V) ≠ 0 := by
  obtain ⟨α, hα, ha, hax⟩ := exists_frame_direction_of_segment hn hδ hdir hx
  obtain ⟨β, hβ, hb, hby⟩ := exists_frame_direction_of_segment hn hδ hdir hy
  refine ⟨α, β, ha, hb, fun h ↦ hcross ?_⟩
  have hV₀ := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
  have hreal {W u : ℂ} (hW : W ≠ 0) (hu : (u / W).im = 0) :
      ((u / W).re : ℂ) * W = u := by
    have he : ((u / W).re : ℂ) = u / W := by simpa [hu] using re_add_im (u / W)
    rw [he, div_mul_cancel₀ _ hW]
  have hx' := hreal (mul_ne_zero (by
    intro hα₀
    simp [hα₀, hn] at hα) hV₀) hax
  have hy' := hreal (mul_ne_zero (by
    intro hβ₀
    simp [hβ₀, hn] at hβ) hV₀) hby
  rw [← hx', ← hy']
  calc
    _ = ((x - z) / (α * V)).re * ((y - z) / (β * V)).re * determinant (α * V) (β * V) := by
      simp only [determinant, mul_re, mul_im, ofReal_re, ofReal_im]
      ring
    _ = 0 := by rw [h, mul_zero]

/-- A crossing in the closure of an infinite orbit with collinear short shifts
belongs to the closures of the endpoints of two distinct linear factors. -/
theorem exists_frame_overlap_of_segments
    (hp : (orbit n n R R p).Infinite) (hbase : ¬ HasSmallFrameBasis n R p)
    (hx : segment ℝ z x ⊆ closure (orbit n n R R p))
    (hy : segment ℝ z y ⊆ closure (orbit n n R R p))
    (hcross : determinant (x - z) (y - z) ≠ 0) :
    ∃ α β : ℂ, z ∈ closure (frameEndpoints n R p α) ∧
      z ∈ closure (frameEndpoints n R p β) ∧ α ≠ β := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hp⟩
  obtain ⟨V, δ, hV, hδ, hdir⟩ := exists_direction_of_not_hasSmallFrameBasis hn hp hbase
  obtain ⟨α, β, ha, hb, h⟩ :=
    exists_transverse_frame_overlap_of_segments hn hV hδ hdir hx hy hcross
  refine ⟨α, β, ha, hb, ?_⟩
  rintro rfl
  exact h (by simp only [determinant]; ring)

/-- A crossing in the closure of an infinite orbit with collinear short shifts has a
finite strict orbit. -/
theorem finite_strictOrbit_of_segments
    (hp : (orbit n n R R p).Infinite) (hbase : ¬ HasSmallFrameBasis n R p)
    (hx : segment ℝ z x ⊆ closure (orbit n n R R p))
    (hy : segment ℝ z y ⊆ closure (orbit n n R R p))
    (hcross : determinant (x - z) (y - z) ≠ 0) :
    (strictOrbit n R z).Finite := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hp⟩
  obtain ⟨V, δ, hV, hδ, hdir⟩ := exists_direction_of_not_hasSmallFrameBasis hn hp hbase
  obtain ⟨α, β, ha, hb, h⟩ :=
    exists_transverse_frame_overlap_of_segments hn hV hδ hdir hx hy hcross
  refine not_infinite.mp fun hstrict ↦ h ?_
  rcases eq_or_eq_neg_of_frame_overlap_of_infinite_strictOrbit hn hV hδ hdir ha hb hstrict with
    rfl | rfl <;> simp only [determinant, neg_mul, neg_re, neg_im] <;> ring

end TDCSG.Family

end

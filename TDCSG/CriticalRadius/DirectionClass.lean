/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SegmentDirection
import TDCSG.CriticalRadius.SegmentDecomposition
import TDCSG.CriticalRadius.WidthContacts
import TDCSG.Family.FrameOverlap
import TDCSG.Family.FrameReturnTube
import TDCSG.Family.SegmentLine

/-!
# Direction classes of infinite critical orbits

A direction class records the short-shift direction up to frame factors
and the transverse height up to algebraic differences. The height removes
the sign ambiguity at a transcendental critical radius. Provided independent
short shifts are absent, the class and its labels extend to orbit limits.
-/

public section

open Complex Filter Metric Polynomial Set TDCSG.Family
open scoped Topology

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r h : ℝ} {x y V W α β : ℂ}

/-- Each limit of an infinite orbit without independent short shifts sees the
orbit closure locally along any direction of its own short shifts. -/
theorem exists_near_im_div_eq_zero_of_closure_orbit (hx : (orbit n n r r x).Infinite)
    (hb : ¬ HasSmallFrameBasis n r x) (y : ℂ) :
    ∃ ε > (0 : ℝ), ∀ z ∈ closure (orbit n n r r x), dist z y < ε →
      ∀ W, HasShiftDirection n r y W → ((z - y) / W).im = 0 := by
  obtain ⟨T, he, hT⟩ := exists_minimalStrictSet_decomposition_of_not_hasSmallFrameBasis hx hb
  have hnear : ∀ᶠ z in 𝓝 y, ∀ K ∈ T, z ∈ K → ∀ W, HasShiftDirection n r y W →
      ((z - y) / W).im = 0 := by
    refine T.eventually_all.mpr fun K hK ↦ ?_
    rcases hT K hK with h | ⟨h, hline⟩
    · by_cases hy : y ∈ K
      · exact Eventually.of_forall fun z hz _ _ ↦ by simp [h hz hy]
      · filter_upwards [h.isClosed.isOpen_compl.eventually_mem hy] with z hz
        exact fun hz' ↦ (hz hz').elim
    obtain ⟨ε, hε, hε'⟩ := h.exists_near_im_div_eq_zero hline y
    exact Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun z hd hz W hw ↦ hε' W hw z hz hd⟩
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨ε, hε, fun z hz hd ↦ ?_⟩
  obtain ⟨K, hK, hzK⟩ := mem_iUnion₂.mp (he.subset hz)
  exact hε' hd K hK hzK

/-- A limiting frame transports the direction as soon as the endpoint also
has a direction of short shifts. -/
theorem HasShiftDirection.transport_closure (hV : HasShiftDirection n r x V)
    (hx : (orbit n n r r x).Infinite) (hy : y ∈ closure (frameEndpoints n r x β))
    (hb : ¬ HasSmallFrameBasis n r y) : HasShiftDirection n r y (β * V) := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx⟩
  by_cases hactual : y ∈ frameEndpoints n r x β
  · exact hV.transport hn hactual
  have hiy := infinite_orbit_of_mem_closure_orbit hx
    (closure_mono (frameEndpoints_subset_orbit hn) hy)
  obtain ⟨W, η, hW, hη, hdir⟩ := exists_direction_of_not_hasSmallFrameBasis hn hiy hb
  obtain ⟨ε, hε, hnear⟩ := exists_near_im_div_eq_zero_of_closure_orbit hx
    hV.not_hasSmallFrameBasis y
  obtain ⟨δ, hδ, hshift⟩ := hV.2
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp hy _ (lt_min hε hδ)
  have hne : z - y ≠ 0 := sub_ne_zero.mpr fun he ↦ hactual (he ▸ hz)
  have hzy := hnear z (subset_closure (frameEndpoints_subset_orbit hn hz))
    (by rw [dist_comm]; exact (lt_min_iff.mp hd).1) W ⟨hW, η, hη, hdir⟩
  -- The close endpoint also lies on the line through y given by the frame factor.
  have hβ := norm_eq_one_of_pow_eq_one (pow_eq_one_of_mem_closure_frameEndpoints hn hy) hn
  have hline : ball z δ ∩ frameEndpoints n r x β ⊆
      {w | ((z - w) / (β * V)).im = 0} := by
    rintro w ⟨hw, hw'⟩
    rw [mem_ofPred_eq, div_mul_eq_div_div]
    apply hshift _ (frameShift_of_mem_frameEndpoints hn hw' hz)
    rw [norm_div, hβ, div_one, ← dist_eq_norm, dist_comm]
    exact hw
  have hclosed : IsClosed {w : ℂ | ((z - w) / (β * V)).im = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have hpar : ((z - y) / (β * V)).im = 0 :=
    closure_minimal hline hclosed (isOpen_ball.inter_closure ⟨(lt_min_iff.mp hd).2, hy⟩)
  have hnorm : ‖β * V‖ = 1 := by rw [norm_mul, hβ, hV.1, one_mul]
  refine ⟨hnorm, η, hη, fun v hv hdv ↦ ?_⟩
  rcases eq_or_eq_neg_of_im_div_eq_zero hnorm hW hne hpar hzy with he | he <;>
    simp only [he, div_neg, neg_im, hdir v hv hdv, neg_zero]

/-- Every orbit limit has at least one limiting frame factor. -/
theorem exists_factor_of_mem_closure_orbit (hn : n ≠ 0)
    (hy : y ∈ closure (orbit n n r r x)) :
    ∃ β, y ∈ closure (frameEndpoints n r x β) := by
  classical
  let T := nthRootsFinset n (1 : ℂ)
  have hsub : orbit n n r r x ⊆ ⋃ β ∈ T, closure (frameEndpoints n r x β) := by
    rw [← image_reachableFrames_eq_orbit hn]
    rintro _ ⟨⟨β, b⟩, hf, rfl⟩
    have hβ : β ∈ T := (mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).mpr
      (ReachableFrame.pow_fst_eq_one hf hn)
    refine mem_iUnion₂.mpr ⟨β, hβ,
      subset_closure ((mem_frameEndpoints_iff_reachableFrame hn).mpr ?_)⟩
    rw [add_sub_cancel_left]
    exact hf
  obtain ⟨β, -, hβ⟩ := mem_iUnion₂.mp (closure_minimal hsub
    (isClosed_biUnion_finset fun _ _ ↦ isClosed_closure) hy)
  exact ⟨β, hβ⟩

/-- An infinite critical seed whose short shifts point along `α * V` and
whose transverse height differs from `h` by an algebraic number. -/
structure InDirectionClass (n : ℕ) (V : ℂ) (h : ℝ) (x α : ℂ) : Prop where
  pow : α ^ n = 1
  infinite : (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite
  dir : HasShiftDirection n (criticalRadius n) x (α * V)
  height : IsAlgebraic ℚ ((x / (α * V)).im - h)

/-- The seeds with some frame label in the given direction and height class. -/
@[expose] def directionClass (n : ℕ) (V : ℂ) (h : ℝ) : Set ℂ :=
  {x | ∃ α, InDirectionClass n V h x α}

/-- A direction class containing a seed has nonzero order. -/
theorem InDirectionClass.order_ne_zero (hx : InDirectionClass n V h x α) : n ≠ 0 := by
  exact order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx.infinite⟩

/-- The reference direction of a nonempty class has unit length. -/
theorem InDirectionClass.norm (hx : InDirectionClass n V h x α) : ‖V‖ = 1 := by
  simpa only [norm_mul, norm_eq_one_of_pow_eq_one hx.pow hx.order_ne_zero, one_mul]
    using hx.dir.1

/-- The reference direction of a nonempty class is algebraic. -/
theorem InDirectionClass.algebraic (hx : InDirectionClass n V h x α) : IsAlgebraic ℚ V := by
  obtain ⟨hV, δ, hδ, hdir⟩ := hx.dir
  have ha := (isAlgebraic_criticalRadius_iff_isAlgebraic_frame_height hx.infinite hV hδ hdir).1
  have hn := hx.order_ne_zero
  have hα := norm_ne_zero_iff.mp ((norm_eq_one_of_pow_eq_one hx.pow hn).trans_ne one_ne_zero)
  simpa only [← mul_assoc, inv_mul_cancel₀ hα, one_mul] using
    (isAlgebraic_of_pow_eq_one hn hx.pow).inv.mul ha

/-- At a transcendental critical radius the signed label is unique. -/
theorem InDirectionClass.unique (hx : InDirectionClass n V h x α)
    (htr : Transcendental ℚ (criticalRadius n)) (hx' : InDirectionClass n V h x β) : α = β := by
  rcases hx.dir.eq_or_eq_neg hx'.dir hx.infinite with he | he
  · exact mul_right_cancel₀ (norm_ne_zero_iff.mp (hx.norm.trans_ne one_ne_zero)) he
  obtain ⟨hV, δ, hδ, hdir⟩ := hx'.dir
  apply (htr ((isAlgebraic_criticalRadius_iff_isAlgebraic_frame_height
    hx'.infinite hV hδ hdir).2.mpr ?_)).elim
  have hh := hx.height
  rw [he, div_neg, neg_im] at hh
  convert (hx'.height.sub hh).mul (isAlgebraic_natCast 2).inv using 1
  norm_num
  ring

/-- Transport of a label by a limiting frame only requires the absence
of independent short shifts at the particular limit. -/
theorem InDirectionClass.transport_closure_of_not_hasSmallFrameBasis
    (hx : InDirectionClass n V h x α)
    (hy : y ∈ closure (frameEndpoints n (criticalRadius n) x β))
    (hb : ¬ HasSmallFrameBasis n (criticalRadius n) y) :
    InDirectionClass n V h y (β * α) := by
  have hn := hx.order_ne_zero
  refine ⟨by rw [mul_pow, hx.pow, pow_eq_one_of_mem_closure_frameEndpoints hn hy, one_mul],
    infinite_orbit_of_mem_closure_orbit hx.infinite
      (closure_mono (frameEndpoints_subset_orbit hn) hy), ?_, ?_⟩
  · rw [mul_assoc]
    exact hx.dir.transport_closure hx.infinite hy hb
  obtain ⟨δ, hδ, hdir⟩ := hx.dir.2
  have ha := (isAlgebraic_of_pow_eq_one hn hx.pow).mul hx.algebraic
  have he := isAlgebraic_im_sub_of_mem_closure_frameEndpoints hn ha hδ hdir hy
  rw [mul_assoc]
  simpa only [sub_add_sub_cancel] using he.add hx.height

/-- Every actual frame transports the label within its class. -/
theorem InDirectionClass.transport (hx : InDirectionClass n V h x α)
    (hy : y ∈ frameEndpoints n (criticalRadius n) x β) :
    InDirectionClass n V h y (β * α) := by
  exact hx.transport_closure_of_not_hasSmallFrameBasis (subset_closure hy)
    (hx.dir.transport hx.order_ne_zero hy).not_hasSmallFrameBasis

variable (htr : Transcendental ℚ (criticalRadius n))
    (hlocal : ∀ z ∈ closure (orbit n n (criticalRadius n) (criticalRadius n) x),
      ¬ HasSmallFrameBasis n (criticalRadius n) z)
include hlocal

/-- If independent short shifts are absent, limiting frames transport the label. -/
theorem InDirectionClass.transport_closure (hx : InDirectionClass n V h x α)
    (hy : y ∈ closure (frameEndpoints n (criticalRadius n) x β)) :
    InDirectionClass n V h y (β * α) := by
  exact hx.transport_closure_of_not_hasSmallFrameBasis hy (hlocal y
    (closure_mono (frameEndpoints_subset_orbit hx.order_ne_zero) hy))

/-- Each class contains the entire orbit closure of each of its seeds. -/
theorem closure_orbit_subset_directionClass (hx : x ∈ directionClass n V h) :
    closure (orbit n n (criticalRadius n) (criticalRadius n) x) ⊆ directionClass n V h := by
  obtain ⟨α, hα⟩ := hx
  intro y hy
  obtain ⟨β, hβ⟩ := exists_factor_of_mem_closure_orbit hα.order_ne_zero hy
  exact ⟨β * α, hα.transport_closure hlocal hβ⟩

include htr

/-- At a transcendental critical radius the fibre of a label in an orbit
closure consists exactly of the limits with the corresponding factor. -/
theorem InDirectionClass.inter_eq_closure_frameEndpoints (hx : InDirectionClass n V h x α)
    (β : ℂ) :
    closure (orbit n n (criticalRadius n) (criticalRadius n) x) ∩
      {y | InDirectionClass n V h y β} =
    closure (frameEndpoints n (criticalRadius n) x (β / α)) := by
  have hn := hx.order_ne_zero
  have hα := norm_ne_zero_iff.mp ((norm_eq_one_of_pow_eq_one hx.pow hn).trans_ne one_ne_zero)
  ext y
  constructor
  · rintro ⟨hy, hβ⟩
    obtain ⟨γ, hγ⟩ := exists_factor_of_mem_closure_orbit hn hy
    have he := (hx.transport_closure hlocal hγ).unique htr hβ
    rwa [← (eq_div_iff hα).mpr he]
  · intro hy
    refine ⟨closure_mono (frameEndpoints_subset_orbit hn) hy, ?_⟩
    change InDirectionClass n V h y β
    simpa only [div_mul_cancel₀ _ hα] using hx.transport_closure hlocal hy

/-- Every label cuts out a closed subset of each orbit closure in its class. -/
theorem isClosed_closure_orbit_inter_inDirectionClass (hx : x ∈ directionClass n V h) (α : ℂ) :
    IsClosed (closure (orbit n n (criticalRadius n) (criticalRadius n) x) ∩
      {y | InDirectionClass n V h y α}) := by
  obtain ⟨β, hβ⟩ := hx
  rw [hβ.inter_eq_closure_frameEndpoints htr hlocal α]
  exact isClosed_closure

end TDCSG.CriticalRadius

end

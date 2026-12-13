/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.ShiftLines
public import TDCSG.Family.FrameReturn
import TDCSG.CriticalRadius.MinimalAvoidance
import TDCSG.CriticalRadius.SegmentAction
import TDCSG.CriticalRadius.StrictThickening
import TDCSG.Family.FrameOverlap
import TDCSG.Family.SegmentContacts
import TDCSG.Family.SegmentCrossing
import TDCSG.Family.SegmentLine

/-!
# Short shifts and the local direction of a minimal strict set

Short shifts along one direction force all nearby points of a line-covered
minimal strict set to lie in that direction. The argument pulls a segment patch
of infinite strict orbits back along bounded words, using full moves at the
boundary. In particular a bend forces independent short shifts at its vertex.
-/

public section

open Complex Filter Metric Set TDCSG.Family
open scoped Topology

namespace TDCSG.CriticalRadius

/-- A unit direction parallel to every sufficiently short frame shift at `x`. -/
@[expose] def HasShiftDirection (n : ℕ) (r : ℝ) (x V : ℂ) : Prop :=
  ‖V‖ = 1 ∧ ∃ δ > 0, ∀ v, FrameShift n r x v → ‖v‖ < δ → (v / V).im = 0

variable {n : ℕ} {r : ℝ} {K E F : Set ℂ} {x y z c p q V W α : ℂ}

/-- A common direction rules out independent arbitrarily short shifts. -/
theorem HasShiftDirection.not_hasSmallFrameBasis (h : HasShiftDirection n r x V) :
    ¬ HasSmallFrameBasis n r x := by
  obtain ⟨hV, δ, hδ, hdir⟩ := h
  exact not_hasSmallFrameBasis_of_direction hV hδ hdir

/-- A frame transports the direction by its linear factor. -/
theorem HasShiftDirection.transport (h : HasShiftDirection n r x V) (hn : n ≠ 0)
    (hy : y ∈ frameEndpoints n r x α) : HasShiftDirection n r y (α * V) := by
  obtain ⟨hV, δ, hδ, hdir⟩ := h
  have hf := (mem_frameEndpoints_iff_reachableFrame hn).mp hy
  have hα : ‖α‖ = 1 := norm_eq_one_of_pow_eq_one (hf.pow_fst_eq_one hn) hn
  refine ⟨by rw [norm_mul, hα, hV, one_mul], δ, hδ, fun v hv hd ↦ ?_⟩
  rw [div_mul_eq_div_div]
  exact hdir _ (hv.prepend hn hf (by simp)) (by rwa [norm_div, hα, div_one])

/-- Two unit directions parallel to the same nonzero displacement agree up to sign. -/
theorem eq_or_eq_neg_of_im_div_eq_zero (hV : ‖V‖ = 1) (hW : ‖W‖ = 1) (hx : x ≠ 0)
    (hv : (x / V).im = 0) (hw : (x / W).im = 0) : V = W ∨ V = -W := by
  have hsq (U : ℂ) (hU : ‖U‖ = 1) (hu : (x / U).im = 0) :
      (x / U) ^ 2 = (‖x‖ ^ 2 : ℝ) := by
    have he := mul_conj (x / U)
    rwa [conj_eq_iff_im.mpr hu, ← pow_two, normSq_eq_norm_sq, norm_div, hU, div_one] at he
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  apply inv_injective
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← div_pow, ← div_pow, hsq V hV hv, hsq W hW hw]

/-- At an infinite orbit the direction of short shifts is unique up to sign. -/
theorem HasShiftDirection.eq_or_eq_neg (h : HasShiftDirection n r x V)
    (h' : HasShiftDirection n r x W) (hx : (orbit n n r r x).Infinite) : V = W ∨ V = -W := by
  obtain ⟨hV, δ, hδ, hdir⟩ := h
  obtain ⟨hW, ε, hε, hdir'⟩ := h'
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx⟩
  obtain ⟨v, hv, hv₀, hvδ⟩ := exists_nonzero_frameShift_norm_lt hn hx (lt_min hδ hε)
  obtain ⟨hd, he⟩ := lt_min_iff.mp hvδ
  exact eq_or_eq_neg_of_im_div_eq_zero hV hW hv₀ (hdir v hv hd) (hdir' v hv he)

/-- A closed set of seeds whose local displacements follow each shift direction. -/
private def DirectionPatch (n : ℕ) (r : ℝ) (E : Set ℂ) : Prop :=
  IsClosed E ∧ ∀ z : ℂ, ∀ᶠ y in 𝓝 z, y ∈ E → ∀ V, HasShiftDirection n r z V →
    ((y - z) / V).im = 0

private theorem directionPatch_of_segment (hK : IsMinimalStrictSet n r K)
    (hE : IsClosed E) (hseg : segment ℝ p q ⊆ K) (hsub : E ⊆ segment ℝ p q)
    (hinf : ∀ z ∈ E, (strictOrbit n r z).Infinite) : DirectionPatch n r E := by
  refine ⟨hE, fun z ↦ ?_⟩
  by_cases hz : z ∈ E
  · refine Eventually.of_forall ?_
    rintro y hy V ⟨hV, δ, hδ, hdir⟩
    have hn := hK.order_ne_zero
    have hzy : segment ℝ z y ⊆ K :=
      ((convex_segment _ _).segment_subset (hsub hz) (hsub hy)).trans hseg
    obtain ⟨β, -, hb, hpar⟩ := exists_frame_direction_of_segment hn hδ hdir
      (hzy.trans (hK.subset_closure_orbit (hseg (hsub hz))))
    have hself := subset_closure (mem_frameEndpoints_self n r z)
    rcases eq_or_eq_neg_of_frame_overlap_of_infinite_strictOrbit hn hV hδ hdir
        hself hb (hinf z hz) with h | h <;>
      simpa only [h, neg_mul, one_mul, div_neg, neg_im, neg_eq_zero] using hpar
  · filter_upwards [hE.isOpen_compl.eventually_mem hz] with y hy
    exact fun h ↦ (hy h).elim

private theorem DirectionPatch.union (he : DirectionPatch n r E) (hf : DirectionPatch n r F) :
    DirectionPatch n r (E ∪ F) := by
  refine ⟨he.1.union hf.1, fun z ↦ ?_⟩
  filter_upwards [he.2 z, hf.2 z] with y hy hy'
  exact fun h ↦ h.elim hy hy'

private theorem DirectionPatch.preimage (he : DirectionPatch n r E) (hn : n ≠ 0)
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
    DirectionPatch n r (closedBall c r ∩ rotation n c ⁻¹' E) := by
  have hcont : Continuous (rotation n c) := by unfold rotation; fun_prop
  refine ⟨isClosed_closedBall.inter (he.1.preimage hcont), fun z ↦ ?_⟩
  by_cases hz : z ∈ closedBall c r
  · let u := Letter.factor n .a
    have hrot : rotation n c z ∈ frameEndpoints n r z u := by
      apply (mem_frameEndpoints_iff_reachableFrame hn).mpr
      convert (ReachableFrame.one : ReachableFrame n r z (1, 0)).step hc
        (by simpa using hz) using 1
      apply Prod.ext <;> simp only [u, Letter.factor, rotation] <;> ring
    have hu : u ≠ 0 := norm_ne_zero_iff.mp ((norm_exp_rotationAngle n).trans_ne one_ne_zero)
    filter_upwards [hcont.continuousAt.eventually (he.2 (rotation n c z))] with y hy
    intro hy' V hV
    have h := hy hy'.2 _ (hV.transport hn hrot)
    change ((rotation n c y - rotation n c z) / (u * V)).im = 0 at h
    rw [show rotation n c y - rotation n c z = u * (y - z) by
      simp only [rotation, u, Letter.factor]; ring, mul_div_mul_left _ _ hu] at h
    exact h
  · filter_upwards [isClosed_closedBall.isOpen_compl.eventually_mem hz] with y hy
    exact fun h ↦ (hy h.1).elim

private theorem DirectionPatch.exists_cover (he : DirectionPatch n r E) (hn : n ≠ 0) (j : ℕ) :
    ∃ F, DirectionPatch n r F ∧ ∀ x : ℂ, ∀ y ∈ orbitWordBall n r j x, y ∈ E → x ∈ F := by
  induction j generalizing E with
  | zero =>
    refine ⟨E, he, fun x y hy hyE ↦ ?_⟩
    exact (Finset.mem_singleton.mp hy : y = x) ▸ hyE
  | succ j ih =>
    have hpre := (he.union (he.preimage hn (c := leftCenter) (by simp))).union
      (he.preimage hn (c := rightCenter) (by simp))
    obtain ⟨F, hf, hcover⟩ := ih hpre
    refine ⟨F, hf, fun x y hy hyE ↦ ?_⟩
    rcases mem_orbitWordBall_succ_iff.mp hy with hy | ⟨w, hw, c, hc, hwc, rfl⟩
    · exact hcover x y hy (.inl (.inl hyE))
    apply hcover x w hw
    rcases hc with rfl | rfl
    · exact .inl (.inr ⟨hwc, hyE⟩)
    · exact .inr ⟨hwc, hyE⟩

/-- Near each point the minimal set lies in every direction of short shifts
at that point. The neighborhood is independent of the direction. -/
theorem IsMinimalStrictSet.exists_near_im_div_eq_zero
    (hK : IsMinimalStrictSet n r K) (hline : CoveredByLines K) (z : ℂ) :
    ∃ ε > (0 : ℝ), ∀ V, HasShiftDirection n r z V → ∀ y ∈ K, dist y z < ε →
      ((y - z) / V).im = 0 := by
  obtain ⟨p, q, -, hseg, U, hU, hne, hpatch⟩ :=
    hK.exists_segment_patch_of_coveredByLines hline
  obtain ⟨b, hb, hinf⟩ := hK.exists_infinite
  -- Shrink the patch around a point of the dense strict orbit, avoiding the
  -- finitely many points of finite strict orbit.
  rw [← hK.dense b hb hinf] at hne
  obtain ⟨a, ha, haU⟩ := (closure_inter_open_nonempty_iff hU).mp hne
  let B := {w ∈ K | (strictOrbit n r w).Finite}
  have hB : B.Finite := hK.finite_setOf_finite_strictOrbit_of_coveredByLines hline
  have haB : a ∉ B := fun h ↦ hinf ((strictOrbit_eq_of_mem ha) ▸ h.2)
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hU.inter hB.isClosed.isOpen_compl).mem_nhds ⟨haU, haB⟩)
  have he : DirectionPatch n r (K ∩ closedBall a δ) :=
    directionPatch_of_segment hK (hK.compact.isClosed.inter isClosed_closedBall) hseg
      (fun _ hw ↦ hpatch ⟨hw.1, (hball hw.2).1⟩)
      (fun _ hw hfin ↦ (hball hw.2).2 ⟨hw.1, hfin⟩)
  obtain ⟨j, hj⟩ := hK.exists_strictWordHits_of_infinite isOpen_ball
    (show (K ∩ ball a δ).Nonempty from ⟨a, hK.invariant _ hb ha, mem_ball_self hδ⟩)
  obtain ⟨F, hf, hcover⟩ := he.exists_cover hK.order_ne_zero j
  have hsub : K ⊆ F := by
    rw [← hK.dense b hb hinf]
    refine closure_minimal ?_ hf.1
    intro x hx
    have hxK := hK.invariant _ hb hx
    obtain ⟨s, hs, y, hy, hya⟩ := hj x hxK ((strictOrbit_eq_of_mem hx).symm ▸ hinf)
    have hyK := hK.invariant x hxK ⟨s, hs, orbitWordBall_subset_orbit n s j x hy⟩
    exact hcover x y (orbitWordBall_mono_radius hs.le hy) ⟨hyK, ball_subset_closedBall hya⟩
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp (hf.2 z)
  exact ⟨ε, hε, fun V hV _ hy hd ↦ hnear hd (hsub hy) V hV⟩

/-- A segment leaving `z` in the minimal set follows the direction of short shifts at `z`. -/
theorem IsMinimalStrictSet.im_div_eq_zero_of_segment
    (hK : IsMinimalStrictSet n r K) (hline : CoveredByLines K)
    (hz : HasShiftDirection n r z V) (hx : segment ℝ z x ⊆ K) : ((x - z) / V).im = 0 := by
  obtain ⟨ε, hε, hnear⟩ := hK.exists_near_im_div_eq_zero hline z
  have htend : Tendsto (fun t : ℝ ↦ z + t • (x - z)) (𝓝 0) (𝓝 z) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • (x - z) ∈ ball z ε :=
    (htend.eventually (ball_mem_nhds _ hε)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, hd⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and hev).exists
  have hy : z + t • (x - z) ∈ segment ℝ z x := by
    rw [segment_eq_image']
    exact ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩
  have h := hnear V hz _ (hx hy) hd
  rw [add_sub_cancel_left, smul_div_assoc, smul_im, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left ht.1.ne'

/-- A bend or crossing in a line-covered minimal strict set forces independent
arbitrarily short frame shifts at the common point. -/
theorem IsMinimalStrictSet.hasSmallFrameBasis_of_segments
    (hK : IsMinimalStrictSet n r K) (hline : CoveredByLines K)
    (hx : segment ℝ z x ⊆ K) (hy : segment ℝ z y ⊆ K)
    (hcross : determinant (x - z) (y - z) ≠ 0) : HasSmallFrameBasis n r z := by
  by_contra hb
  have hinf := hK.infinite _ (hx (left_mem_segment ℝ z x))
  obtain ⟨V, δ, hV, hδ, hdir⟩ :=
    exists_direction_of_not_hasSmallFrameBasis hK.order_ne_zero hinf hb
  have hz : HasShiftDirection n r z V := ⟨hV, δ, hδ, hdir⟩
  have hV₀ := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
  have he := congrArg (fun w : ℂ ↦ (w / V).im)
    (eq_smul_add_smul_of_determinant_ne_zero (z := I * V) hcross)
  simp only [mul_div_cancel_right₀ _ hV₀, I_im, add_div, smul_div_assoc, add_im, smul_im,
    hK.im_div_eq_zero_of_segment hline hz hx, hK.im_div_eq_zero_of_segment hline hz hy,
    smul_zero, add_zero, one_ne_zero] at he

end TDCSG.CriticalRadius

end

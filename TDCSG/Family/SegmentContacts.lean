/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.UniqueBoundary
public import TDCSG.Family.FramePair
public import TDCSG.Family.StrictInterior
import TDCSG.CriticalRadius.LineDichotomy
import TDCSG.CriticalRadius.SeedThreshold
import TDCSG.Family.SegmentCrossing

/-!
# Finite strict orbits on segments

Only finitely many points of a minimal strict set covered by lines have finite
strict orbit. At an interior point of a segment of infinite full orbits, finiteness
of the strict orbit forces two distinct algebraic centers at the given radius.
Three heights in the normalized width support preclude this at every limit of
the seed orbit when the critical radius is transcendental.
-/

public section

open Complex Metric Set
open scoped Real

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r : ℝ} {K : Set ℂ}

private theorem finite_realAffineLine_inter_sphere (l : ℂ × ℂ) (c : ℂ) (r : ℝ) :
    (realAffineLine l ∩ sphere c r).Finite := by
  by_cases h : l.2 = 0
  · refine (finite_singleton l.1).subset ?_
    rintro _ ⟨⟨t, rfl⟩, -⟩
    simp [h]
  let f (z : ℂ) := (z - c) / l.2
  have him {z : ℂ} (hz : z ∈ realAffineLine l) : (f z).im = (f l.1).im := by
    obtain ⟨t, rfl⟩ := hz
    unfold f
    rw [add_sub_right_comm, add_div, mul_div_cancel_right₀ _ h, add_im, ofReal_im, add_zero]
  have hsq {z : ℂ} (hz : z ∈ realAffineLine l ∩ sphere c r) :
      (f z).re ^ 2 = (r / ‖l.2‖) ^ 2 - (f l.1).im ^ 2 := by
    rw [← sq_norm_sub_sq_im, him hz.1]
    unfold f
    rw [norm_div, ← dist_eq_norm, mem_sphere.mp hz.2]
  rcases (realAffineLine l ∩ sphere c r).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · rw [he]
    exact finite_empty
  refine Set.Finite.of_injOn (f := fun z ↦ (f z).re) ?_ ?_
    ((finite_singleton (-(f x).re)).insert (f x).re)
  · intro z hz
    exact eq_or_eq_neg_of_sq_eq_sq _ _ ((hsq hz).trans (hsq hx).symm)
  · intro y hy z hz he
    exact sub_left_inj.mp ((div_left_inj₀ h).mp
      (show f y = f z from Complex.ext he ((him hy.1).trans (him hz.1).symm)))

/-- A set covered by finitely many lines meets each circle in finitely many points. -/
theorem CoveredByLines.finite_inter_sphere (hline : CoveredByLines K) (c : ℂ) (r : ℝ) :
    (K ∩ sphere c r).Finite := by
  obtain ⟨T, hT⟩ := hline
  refine (T.finite_toSet.biUnion fun l _ ↦ finite_realAffineLine_inter_sphere l c r).subset ?_
  rintro z ⟨hz, hzc⟩
  obtain ⟨l, hl, t, ht⟩ := hT z hz
  exact mem_iUnion₂.mpr ⟨l, hl, ⟨t, ht.symm⟩, hzc⟩

/-- In a minimal strict set covered by finitely many lines only finitely many
points have finite strict orbit. Each such orbit meets a disk boundary. -/
theorem IsMinimalStrictSet.finite_setOf_finite_strictOrbit_of_coveredByLines
    (hK : IsMinimalStrictSet n r K) (hline : CoveredByLines K) :
    {z ∈ K | (strictOrbit n r z).Finite}.Finite := by
  have hB : (K ∩ diskBoundary r).Finite := by
    rw [diskBoundary, inter_union_distrib_left]
    exact (hline.finite_inter_sphere _ _).union (hline.finite_inter_sphere _ _)
  let B := {z ∈ K ∩ diskBoundary r | (strictOrbit n r z).Finite}
  have hfin : B.Finite := hB.subset fun _ hz ↦ hz.1
  refine (hfin.biUnion (t := strictOrbit n r) fun _ hz ↦ hz.2).subset ?_
  rintro z ⟨hz, hzfin⟩
  obtain ⟨x, hx, hxb⟩ :=
    nonempty_strictOrbit_inter_diskBoundary_of_finite (hK.infinite _ hz) hzfin
  exact mem_iUnion₂.mpr ⟨x, ⟨⟨hK.invariant _ hz hx, hxb⟩, (strictOrbit_eq_of_mem hx).symm ▸ hzfin⟩,
    mem_strictOrbit_comm.mp hx⟩

end TDCSG.CriticalRadius

open TDCSG.CriticalRadius

namespace TDCSG.Family

variable {n : ℕ} {r δ : ℝ} {p z x y V : ℂ} {S : Finset ℝ} {q : ℝ → ℚ}

/-- A finite strict orbit at an interior point of a nondegenerate segment of
infinite full orbits forces two distinct algebraic centers at distance `r`. -/
theorem exists_two_algebraic_contacts_of_finite_strictOrbit_of_mem_openSegment
    (hn : n ≠ 0) (hzfin : (strictOrbit n r z).Finite) (hxy : x ≠ y)
    (hz : z ∈ openSegment ℝ x y)
    (hinf : ∀ w ∈ openSegment ℝ x y, (orbit n n r r w).Infinite) :
    ∃ c d : ℂ, IsAlgebraic ℚ c ∧ IsAlgebraic ℚ d ∧ dist z c = r ∧ dist z d = r ∧ c ≠ d := by
  obtain ⟨ε, hε, hcontact⟩ := exists_pos_algebraic_contact_of_finite_strictOrbit hn hzfin
  let f : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap x y
  rw [openSegment_eq_image_lineMap] at hz
  obtain ⟨t, ht, he⟩ := hz
  have hU : IsOpen (Ioo 0 1 ∩ f ⁻¹' ball z ε) :=
    isOpen_Ioo.inter (isOpen_ball.preimage AffineMap.lineMap_continuous)
  obtain ⟨η, hη, hnear⟩ := Metric.isOpen_iff.mp hU t ⟨ht,
    show f t ∈ ball z ε by rw [show f t = z from he]; exact mem_ball_self hε⟩
  have hget (s : ℝ) (hs : s ∈ ball t η) :
      ∃ c : ℂ, IsAlgebraic ℚ c ∧ dist z c = r ∧ dist (f s) c ≤ r :=
    hcontact _ (hnear hs).2 (hinf _ (lineMap_mem_openSegment ℝ x y (hnear hs).1))
  obtain ⟨c, hc, hzc, hleft⟩ := hget (t - η / 2) (by
    rw [mem_ball, Real.dist_eq, sub_right_comm, sub_self, zero_sub, abs_neg,
      abs_of_pos (half_pos hη)]
    exact half_lt_self hη)
  obtain ⟨d, hd, hzd, hright⟩ := hget (t + η / 2) (by
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hη)]
    exact half_lt_self hη)
  refine ⟨c, d, hc, hd, hzc, hzd, ?_⟩
  rintro rfl
  have hmem : z ∈ openSegment ℝ (f (t - η / 2)) (f (t + η / 2)) := by
    rw [← image_openSegment]
    exact ⟨t, mem_openSegment_sub_add _ _, he⟩
  have hne : f (t - η / 2) ≠ f (t + η / 2) :=
    (AffineMap.lineMap_injective ℝ hxy).ne (by linarith)
  have hinside := (strictConvex_closedBall ℝ c r).openSegment_subset
    (mem_closedBall.mpr hleft) (mem_closedBall.mpr hright) hne hmem
  rw [interior_closedBall' c r] at hinside
  exact (mem_ball.mp hinside).ne hzc

variable (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite)
    (hV : ‖V‖ = 1) (hδ : 0 < δ)
    (hdir : ∀ v : ℂ, FrameShift n (criticalRadius n) p v → ‖v‖ < δ → (v / V).im = 0)
    (hs : IsNormalizedWidthSupport (criticalRadius n) (-(p / V).im) S q)
    (hcard : 3 ≤ S.card) (htr : ¬ IsAlgebraic ℚ (criticalRadius n))
    (hz : z ∈ closure (orbit n n (criticalRadius n) (criticalRadius n) p))

include hp hV hδ hdir hs hcard htr hz

/-- With at least three supported heights and transcendental critical radius,
every limit of the full seed orbit has at most one algebraic contact center. -/
theorem subsingleton_algebraic_contacts_of_mem_closure_orbit_of_three_le_card :
    {c : ℂ | IsAlgebraic ℚ c ∧ dist z c = criticalRadius n}.Subsingleton := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hp⟩
  obtain ⟨a, b, -, hray, hf, hY⟩ := exists_switch_ray_of_frame_direction hp hV hδ hdir
  have hVa := (isAlgebraic_criticalRadius_iff_isAlgebraic_frame_height hp hV hδ hdir).1
  obtain ⟨α, hpow, hα, -⟩ := exists_frame_direction_of_segment hn hδ hdir
    (show segment ℝ z z ⊆ closure (orbit n n (criticalRadius n) (criticalRadius n) p) by
      rwa [segment_same, singleton_subset_iff])
  have hnorm := norm_eq_one_of_pow_eq_one hpow hn
  have hαa := isAlgebraic_of_pow_eq_one hn hpow
  have hheight := isAlgebraic_im_sub_of_mem_closure_frameEndpoints hn hVa hδ hdir hα
  rintro c ⟨hc, hzc⟩ d ⟨hd, hzd⟩
  have hx : ‖(z - c) / α‖ = criticalRadius n := by
    rw [norm_div, hnorm, div_one, ← dist_eq_norm, hzc]
  have hy : IsAlgebraic ℚ ((-((z - c) / α) / V).im - -(p / V).im) := by
    have hca := isAlgebraic_im (hc.mul (hαa.mul hVa).inv)
    rw [← div_eq_mul_inv] at hca
    rw [neg_div, ← div_mul_eq_div_div, neg_im, sub_div, sub_im]
    convert hca.sub hheight using 1
    ring
  have hdiff : IsAlgebraic ℚ ((c - d) / α) := by
    rw [div_eq_mul_inv]
    exact (hc.sub hd).mul hαa.inv
  have hzero := (IsNormalizedWidthSupport.norm_add_eq_iff_of_three_le_card
    hn hray hV hf hs htr 0 hY hcard hx hy hdiff).mp (by
      rw [← add_div, sub_add_sub_cancel, norm_div, hnorm, div_one, ← dist_eq_norm, hzd])
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hzero).resolve_right
    (norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)))

/-- In the three-height case, a point of the orbit closure lying inside a
nondegenerate segment of infinite full orbits has infinite strict orbit. -/
theorem infinite_strictOrbit_of_mem_openSegment_of_three_le_card (hxy : x ≠ y)
    (hseg : z ∈ openSegment ℝ x y)
    (hinf : ∀ w ∈ openSegment ℝ x y, (orbit n n (criticalRadius n) (criticalRadius n) w).Infinite) :
    (strictOrbit n (criticalRadius n) z).Infinite := by
  intro hfin
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hp⟩
  obtain ⟨c, d, hc, hd, hzc, hzd, hne⟩ :=
    exists_two_algebraic_contacts_of_finite_strictOrbit_of_mem_openSegment hn hfin hxy hseg hinf
  exact hne (subsingleton_algebraic_contacts_of_mem_closure_orbit_of_three_le_card
    hp hV hδ hdir hs hcard htr hz ⟨hc, hzc⟩ ⟨hd, hzd⟩)

end TDCSG.Family

end

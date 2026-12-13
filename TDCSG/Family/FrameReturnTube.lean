/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.FrameReturn
import TDCSG.CriticalRadius.HeightField
import TDCSG.CriticalRadius.SmallFrameRank
import TDCSG.Family.RepeatWord
import TDCSG.Family.SegmentLine
import TDCSG.Family.SegmentTube
import TDCSG.Family.ShiftWord

/-!
# Lines and tubes of orbit limits

Consider points approximable from a seed at every larger radius. Independent small shifts
at every larger radius give a tube about all these points, with one fixed linear factor
per point. Otherwise finitely many lines cover them. For an infinite critical seed,
the height normal to the direction of the small shifts is algebraic exactly when the
critical radius is algebraic.
-/

@[expose] public section

open Complex Metric Set TDCSG.CriticalRadius

namespace TDCSG.Family

variable {n : ℕ} {R s t δ : ℝ} {x y z α V : ℂ}

/-- A common direction of all sufficiently short shifts of an infinite critical orbit is
algebraic. The seed height in this direction is algebraic exactly at an algebraic radius. -/
theorem isAlgebraic_criticalRadius_iff_isAlgebraic_frame_height
    (hx : (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite)
    (hV : ‖V‖ = 1) (hδ : 0 < δ)
    (hdir : ∀ v : ℂ, FrameShift n (criticalRadius n) x v → ‖v‖ < δ → (v / V).im = 0) :
    IsAlgebraic ℚ V ∧ (IsAlgebraic ℚ (criticalRadius n) ↔ IsAlgebraic ℚ (x / V).im) := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx⟩
  obtain ⟨a, c, hzero, ha, hc, hactive, hstep, -⟩ :=
    exists_infinite_switch_walk_of_infinite_orbit hn hx
  have hfin := finite_switch_heights hδ hdir hc hactive
    (reachableFrame_of_normalized_switch_walk hn hzero hc hactive hstep)
  have hVa := isAlgebraic_direction_of_parallel_slices hn hV ha hc hstep hfin
  have hca : IsAlgebraic ℚ (c 0 / V).im := by
    rw [div_eq_mul_inv]
    exact isAlgebraic_im ((isAlgebraic_of_mem_centers (hc 0)).mul hVa.inv)
  have he := isAlgebraic_criticalRadius_iff_isAlgebraic_slice_height hn hV ha hc
    hactive hstep hfin 0
  rw [hzero, sub_div, sub_im] at he
  refine ⟨hVa, he.trans ⟨fun h ↦ ?_, hca.sub⟩⟩
  simpa only [sub_sub_cancel] using hca.sub h

/-- At an algebraic seed, failure of independent small shifts on an infinite critical
orbit forces the critical radius to be algebraic. -/
theorem isAlgebraic_criticalRadius_of_not_hasSmallFrameBasis
    (hx : (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite)
    (ha : IsAlgebraic ℚ x) (hb : ¬ HasSmallFrameBasis n (criticalRadius n) x) :
    IsAlgebraic ℚ (criticalRadius n) := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx⟩
  obtain ⟨V, δ, hV, hδ, hdir⟩ := exists_direction_of_not_hasSmallFrameBasis hn hx hb
  obtain ⟨hVa, he⟩ := isAlgebraic_criticalRadius_iff_isAlgebraic_frame_height hx hV hδ hdir
  apply he.mpr
  rw [div_eq_mul_inv]
  exact isAlgebraic_im (ha.mul hVa.inv)

/-- A limit point reached at every larger radius inherits infinitude at the original
radius, even if it is not known to belong to the original orbit closure. -/
theorem infinite_orbit_of_forall_gt_mem_closure_orbit (hx : (orbit n n R R x).Infinite)
    (hy : ∀ s > R, y ∈ closure (orbit n n s s x)) : (orbit n n R R y).Infinite := by
  intro hfin
  obtain ⟨ε, hε, N, hN⟩ := exists_pos_encard_orbit_le_of_finite hfin
  have hlt := lt_add_of_pos_right R hε
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp (hy _ hlt) ε hε
  have hzfin := finite_of_encard_le_coe (hN z (by rwa [mem_ball, dist_comm]) _ le_rfl)
  rw [orbit_eq_of_mem hz] at hzfin
  exact hx (hzfin.subset (orbit_mono n n hlt.le hlt.le x))

/-- Independent shifts at an orbit limit give independent shifts at the original
seed at any larger radius. -/
theorem HasSmallFrameBasis.of_mem_closure_orbit (hy : HasSmallFrameBasis n R y)
    (hn : n ≠ 0) (hmem : y ∈ closure (orbit n n R R x)) (hRs : R < s) :
    HasSmallFrameBasis n s x := by
  rw [← image_reachableFrames_eq_orbit hn] at hmem
  obtain ⟨_, ⟨⟨α, b⟩, hf, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp hmem _ (sub_pos.mpr hRs)
  exact hy.prepend hn (ReachableFrame.mono hf hRs.le) ((dist_comm _ _).trans_le hd.le)

/-- At a transcendental critical radius, an algebraic point approximable at every
larger radius gives independent small shifts at the seed at every larger radius. -/
theorem hasSmallFrameBasis_of_isAlgebraic_mem_closure_orbit
    (hr : ¬ IsAlgebraic ℚ (criticalRadius n))
    (hx : (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite)
    (ha : IsAlgebraic ℚ y) (hy : ∀ r > criticalRadius n, y ∈ closure (orbit n n r r x))
    (hs : criticalRadius n < s) : HasSmallFrameBasis n s x := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx⟩
  have hy' := infinite_orbit_of_forall_gt_mem_closure_orbit hx hy
  have hb : HasSmallFrameBasis n (criticalRadius n) y :=
    Classical.byContradiction fun h ↦
      hr (isAlgebraic_criticalRadius_of_not_hasSmallFrameBasis hy' ha h)
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  exact (hb.mono hr.le).of_mem_closure_orbit hn (hy r hr) hrs

/-- One fixed linear factor suffices to approximate the given point at all larger radii. -/
theorem exists_factor_of_forall_gt_mem_closure_orbit (hn : n ≠ 0)
    (hy : ∀ s > R, y ∈ closure (orbit n n s s x)) :
    ∃ α : ℂ, α ^ n = 1 ∧ ∀ s > R, y ∈ closure (frameEndpoints n s x α) := by
  classical
  let U := Polynomial.nthRootsFinset n (1 : ℂ)
  have hroot (α : ℂ) : α ∈ U ↔ α ^ n = 1 :=
    Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _
  have hex : ∃ α : U, ∀ s > R, y ∈ closure (frameEndpoints n s x α) := by
    by_contra! h
    choose r hr hbad using h
    let e : U := ⟨1, (hroot _).mpr (one_pow _)⟩
    obtain ⟨β, -, hmin⟩ := Finset.univ.exists_min_image r ⟨e, Finset.mem_univ _⟩
    let E (α : U) := closure (frameEndpoints n (r α) x α)
    have hsub : orbit n n (r β) (r β) x ⊆ ⋃ α : U, E α := by
      rw [← image_reachableFrames_eq_orbit hn]
      rintro _ ⟨⟨α, b⟩, hf, rfl⟩
      change ReachableFrame n (r β) x (α, b) at hf
      let a : U := ⟨α, (hroot _).mpr (hf.pow_fst_eq_one hn)⟩
      refine mem_iUnion.mpr ⟨a, subset_closure ((mem_frameEndpoints_iff_reachableFrame hn).mpr ?_)⟩
      change ReachableFrame n (r a) x (α, α * x + b - α * x)
      rw [add_sub_cancel_left]
      exact hf.mono (hmin a (Finset.mem_univ a))
    have hclosed : IsClosed (⋃ α : U, E α) := isClosed_iUnion_of_finite fun _ ↦ isClosed_closure
    obtain ⟨a, ha⟩ := mem_iUnion.mp (closure_minimal hsub hclosed (hy _ (hr β)))
    exact hbad a ha
  obtain ⟨α, hα⟩ := hex
  exact ⟨α, (hroot _).mp α.2, hα⟩

/-- The empty word gives the identity frame at the seed. -/
theorem mem_frameEndpoints_self (n : ℕ) (R : ℝ) (x : ℂ) : x ∈ frameEndpoints n R x 1 :=
  ⟨[], trivial, fun z ↦ by simp [globalWord]⟩

/-- Frame endpoints are orbit points. -/
theorem frameEndpoints_subset_orbit (hn : n ≠ 0) : frameEndpoints n R x α ⊆ orbit n n R R x := by
  intro y hy
  have hf := (mem_frameEndpoints_iff_reachableFrame hn).mp hy
  simpa only [add_sub_cancel] using hf.eval_mem_orbit

private theorem affine_mem_closure_frameEndpoints {u β : ℂ}
    (hu : u ∈ closure (frameEndpoints n t x α)) (hz : z ∈ frameEndpoints n R y β)
    (hd : dist u y < t - R) :
    β * (u - y) + z ∈ closure (frameEndpoints n t x (β * α)) := by
  obtain ⟨v, hv, he⟩ := hz
  let f (p : ℂ) := β * (p - y) + z
  have hm : MapsTo f (ball y (t - R) ∩ frameEndpoints n t x α)
      (frameEndpoints n t x (β * α)) := by
    rintro p ⟨hp, w, hw, hg⟩
    refine ⟨w ++ v, (wordValid_append_iff _ _ _).mpr ⟨hw, ?_⟩, fun q ↦ ?_⟩
    · rw [hg, sub_self, mul_zero, zero_add]
      have h := wordValid_add (v := p - y) hv
      rw [add_sub_cancel] at h
      exact h.mono (by rw [← dist_eq_norm]; linarith [mem_ball.mp hp])
    · rw [globalWord_append, he, hg]
      dsimp only [f]
      ring
  exact hm.closure (by dsimp only [f]; fun_prop) (isOpen_ball.inter_closure ⟨hd, hu⟩)

/-- Approximate frames compose when the second frame has a positive radius margin. -/
theorem mem_closure_frameEndpoints_trans {β : ℂ}
    (hxy : y ∈ closure (frameEndpoints n t x α)) (hyz : z ∈ closure (frameEndpoints n R y β))
    (hRt : R < t) : z ∈ closure (frameEndpoints n t x (β * α)) := by
  refine closure_minimal (fun p hp ↦ ?_) isClosed_closure hyz
  simpa only [sub_self, mul_zero, zero_add] using
    affine_mem_closure_frameEndpoints hxy hp (by rwa [dist_self, sub_pos])

/-- Independent small shifts at every larger radius give a ball of translation limits
of the full radius increment. -/
theorem ball_subset_closure_frameEndpoints_of_forall_gt_hasSmallFrameBasis
    (hx : ∀ s > R, HasSmallFrameBasis n s x) :
    ball x (t - R) ⊆ closure (frameEndpoints n t x 1) := by
  intro y hy
  obtain ⟨s, hs, hst⟩ := exists_between (show R < t - dist y x by linarith [mem_ball.mp hy])
  exact (hx s hs).ball_subset_closure_frameEndpoints
    (subset_closure (mem_frameEndpoints_self n t x)) (mem_ball.mpr (by linarith))

/-- A fixed factor approximating a point at every larger radius also approximates the
whole ball around it when small shifts span the plane at every larger radius. -/
theorem closedBall_subset_closure_frameEndpoints_of_forall_gt_hasSmallFrameBasis
    (hx : ∀ s > R, HasSmallFrameBasis n s x) (hα : ‖α‖ = 1)
    (hy : ∀ s > R, y ∈ closure (frameEndpoints n s x α)) (ht : R < t) :
    closedBall y (t - R) ⊆ closure (frameEndpoints n t x α) := by
  rw [← closure_ball y (sub_pos.mpr ht).ne']
  refine closure_minimal ?_ isClosed_closure
  intro z hz
  obtain ⟨s, hs, hst⟩ := exists_between (show R < t - dist z y by linarith [mem_ball.mp hz])
  obtain ⟨p, hp, hd⟩ := Metric.mem_closure_iff.mp (hy s hs) (t - s - dist z y) (by linarith)
  have hα₀ := norm_ne_zero_iff.mp (hα.trans_ne one_ne_zero)
  let u := x + (z - p) / α
  have hu : dist u x < t - s := by
    rw [dist_eq_norm, show u - x = (z - p) / α from add_sub_cancel_left _ _,
      norm_div, hα, div_one, ← dist_eq_norm]
    linarith [dist_triangle z y p]
  have hmem := (hx s hs).ball_subset_closure_frameEndpoints
    (subset_closure (mem_frameEndpoints_self n t x)) (mem_ball.mpr hu)
  have he := affine_mem_closure_frameEndpoints hmem hp hu
  rwa [mul_one, show u - x = (z - p) / α from add_sub_cancel_left _ _, mul_div_cancel₀ _ hα₀,
    sub_add_cancel] at he

/-- At any point approximable from the seed at all larger radii, one linear factor gives
the full tube of frame endpoints at every larger radius. -/
theorem exists_factor_closedBall_subset_closure_frameEndpoints (hn : n ≠ 0)
    (hx : ∀ s > R, HasSmallFrameBasis n s x) (hy : ∀ s > R, y ∈ closure (orbit n n s s x)) :
    ∃ α : ℂ, α ^ n = 1 ∧ ∀ t > R, closedBall y (t - R) ⊆ closure (frameEndpoints n t x α) := by
  obtain ⟨α, hα, hy'⟩ := exists_factor_of_forall_gt_mem_closure_orbit hn hy
  exact ⟨α, hα, fun _ ht ↦ closedBall_subset_closure_frameEndpoints_of_forall_gt_hasSmallFrameBasis
    hx (norm_eq_one_of_pow_eq_one hα hn) hy' ht⟩

/-- Independent small shifts at the seed at every larger radius give the full tube
of orbit limits about every point approximable at all larger radii. -/
theorem closedBall_subset_closure_orbit_of_forall_gt_hasSmallFrameBasis (hn : n ≠ 0)
    (hx : ∀ s > R, HasSmallFrameBasis n s x) (hy : ∀ s > R, y ∈ closure (orbit n n s s x))
    (ht : R < t) : closedBall y (t - R) ⊆ closure (orbit n n t t x) := by
  obtain ⟨α, -, hα⟩ := exists_factor_closedBall_subset_closure_frameEndpoints hn hx hy
  exact (hα t ht).trans (closure_mono (frameEndpoints_subset_orbit hn))

/-- Nonreal near returns at the seed suffice for the orbit tube. -/
theorem closedBall_subset_closure_orbit_of_forall_gt_hasNonrealFrameReturns
    (hx : (orbit n n R R x).Infinite) (h : ∀ s > R, HasNonrealFrameReturns n s x)
    (hy : ∀ s > R, y ∈ closure (orbit n n s s x)) (ht : R < t) :
    closedBall y (t - R) ⊆ closure (orbit n n t t x) :=
  closedBall_subset_closure_orbit_of_forall_gt_hasSmallFrameBasis
    (order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx⟩)
    (fun _ hs ↦ hasSmallFrameBasis_of_forall_gt_hasNonrealFrameReturns hx h hs) hy ht

end TDCSG.Family

end

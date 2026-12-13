/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.MinimalStrict
public import TDCSG.Family.ApproximateSpinReturn
public import TDCSG.Family.FrameReturnTube
import TDCSG.CriticalRadius.RestrictedOrbit
import TDCSG.CriticalRadius.ShiftLines
import TDCSG.Family.SegmentLine

/-!
# Spin returns and critical heights

An approximate return of frame factor `-1` fixes the height coordinate of a seed
whose small shifts lie on a line. A persistent spin phase with squared factor
different from `1` therefore implies either algebraicity of the critical radius or
that the seed has independent small shifts at every larger radius.
-/

@[expose] public section

open Complex Metric Set TDCSG.CriticalRadius

namespace TDCSG.Family

variable {n : ℕ} {x s : ℂ} {t : ℝ}

/-- A return of linear factor `-1` forces algebraicity if independent small shifts
fail at the radius of the return. -/
theorem isAlgebraic_criticalRadius_of_neg_one_frameReturn
    (hx : (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite)
    (ht : criticalRadius n ≤ t) (h : x ∈ closure (frameEndpoints n t x (-1)))
    (hb : ¬ HasSmallFrameBasis n t x) : IsAlgebraic ℚ (criticalRadius n) := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx⟩
  obtain ⟨V, δ, hV, hδ, hdir⟩ :=
    exists_direction_of_not_hasSmallFrameBasis hn (hx.mono (orbit_mono n n ht ht x)) hb
  obtain ⟨hVa, hcrit⟩ := isAlgebraic_criticalRadius_iff_isAlgebraic_frame_height hx hV hδ
    (fun v hv ↦ hdir v (hv.mono ht))
  obtain ⟨a, ha, hxa⟩ := Metric.mem_closure_iff.1 h (δ / 2) (half_pos hδ)
  have hsub : ball x (δ / 2) ∩ frameEndpoints n t x (-1) ⊆
      {z : ℂ | (z / V).im = (a / V).im} := by
    rintro z ⟨hz, hz'⟩
    have hnorm : ‖(z - a) / (-1 : ℂ)‖ < δ := by
      rw [norm_div, norm_neg, norm_one, div_one, ← dist_eq_norm]
      linarith only [dist_triangle z x a, mem_ball.1 hz, hxa]
    have hzheight := hdir _ (frameShift_of_mem_frameEndpoints hn ha hz') hnorm
    change (z / V).im = (a / V).im
    simpa only [div_neg, div_one, neg_div, neg_im, neg_eq_zero, sub_div, sub_im,
      sub_eq_zero] using hzheight
  have hclosed : IsClosed {z : ℂ | (z / V).im = (a / V).im} :=
    isClosed_eq (by fun_prop) continuous_const
  have hxaheight : (x / V).im = (a / V).im := closure_minimal hsub hclosed
    (isOpen_ball.inter_closure ⟨mem_ball_self (half_pos hδ), h⟩)
  have hb : IsAlgebraic ℚ (a - (-1 : ℂ) * x) :=
    ((mem_frameEndpoints_iff_reachableFrame hn).1 ha).isAlgebraic_snd hn
  have he : (x / V).im = ((a - (-1 : ℂ) * x) / V).im / 2 := by
    rw [neg_one_mul, sub_neg_eq_add, add_div, add_im, ← hxaheight]
    ring
  apply hcrit.2
  rw [he, div_eq_mul_inv, div_eq_mul_inv]
  exact (isAlgebraic_im (hb.mul hVa.inv)).mul (isAlgebraic_natCast 2).inv

private theorem factor_eq_neg_one_or_im_ne_zero (hn : n ≠ 0) {α : ℂ}
    (h : x ∈ closure (frameEndpoints n t x α)) (hα : α ≠ 1) :
    α = -1 ∨ α.im ≠ 0 := by
  by_cases him : α.im = 0
  · left
    obtain ⟨a, ha, -⟩ := Metric.mem_closure_iff.1 h 1 one_pos
    have hnorm := norm_eq_one_of_pow_eq_one (pow_eq_one_of_mem_frameEndpoints hn ha) hn
    have hnormSq : normSq α = 1 := by rw [normSq_eq_norm_sq, hnorm, one_pow]
    have hre : α.re ^ 2 = 1 := by
      simpa only [normSq_apply, him, mul_zero, add_zero, pow_two] using hnormSq
    rcases sq_eq_one_iff.1 hre with hpos | hneg
    · exact (hα (Complex.ext hpos him)).elim
    · exact Complex.ext (by simpa using hneg) (by simpa using him)
  · exact .inr him

/-- A spin phase whose square differs from `1` at every larger radius forces algebraicity
or gives independent small shifts at every larger radius. -/
theorem isAlgebraic_criticalRadius_or_forall_gt_hasSmallFrameBasis_of_spinReturn
    (hx : (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite) (hs : s ^ 2 ≠ 1)
    (h : ∀ t > criticalRadius n, HasApproximateSpinReturn n t x s) :
    IsAlgebraic ℚ (criticalRadius n) ∨ ∀ t > criticalRadius n, HasSmallFrameBasis n t x := by
  have hinf : (infiniteRadii n).Nonempty := ⟨_, infinite_GG_of_infinite_orbit hx⟩
  have hn := order_ne_zero_of_nonempty hinf
  have hR := zero_lt_one.trans (one_lt_criticalRadius hinf)
  have hframes (t : ℝ) (ht : criticalRadius n < t) :
      x ∈ closure (frameEndpoints n t x (s ^ 2)) :=
    (h t ht).mem_closure_frameEndpoints hn (hR.trans ht)
  rcases factor_eq_neg_one_or_im_ne_zero hn (hframes _ (lt_add_one (criticalRadius n))) hs with
    hsign | him
  · by_cases hb : ∀ t > criticalRadius n, HasSmallFrameBasis n t x
    · exact .inr hb
    · push Not at hb
      obtain ⟨t, ht, hfail⟩ := hb
      exact .inl (isAlgebraic_criticalRadius_of_neg_one_frameReturn hx ht.le
        (hsign ▸ hframes t ht) hfail)
  · exact .inr fun _ ht ↦ hasSmallFrameBasis_of_forall_gt_hasNonrealFrameReturns hx
      (fun t ht ↦ hasNonrealFrameReturns_of_mem_closure_frameEndpoints hn him (hframes t ht)) ht

/-- If a spin phase whose square differs from `1` persists at every larger radius,
then the critical radius is algebraic or orbit closures contain balls about each
point approximable at every larger radius. -/
theorem isAlgebraic_criticalRadius_or_closedBall_subset_closure_orbit_of_spinReturn
    (hx : (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite) (hs : s ^ 2 ≠ 1)
    (h : ∀ t > criticalRadius n, HasApproximateSpinReturn n t x s) :
    IsAlgebraic ℚ (criticalRadius n) ∨
      ∀ y, (∀ t > criticalRadius n, y ∈ closure (orbit n n t t x)) →
        ∀ t > criticalRadius n,
          closedBall y (t - criticalRadius n) ⊆ closure (orbit n n t t x) :=
  (isAlgebraic_criticalRadius_or_forall_gt_hasSmallFrameBasis_of_spinReturn hx hs h).imp id
    (fun hb _ hy _ ht ↦ closedBall_subset_closure_orbit_of_forall_gt_hasSmallFrameBasis
      (order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx⟩) hb hy ht)

/-- An infinite strict orbit gives arbitrarily small nonzero shifts at radii strictly
below the strict radius, with the smaller radius allowed to depend on the shift. -/
theorem exists_nonzero_frameShift_norm_lt_of_infinite_strictOrbit
    {R ε : ℝ} (hn : n ≠ 0) (hx : (strictOrbit n R x).Infinite) (hε : 0 < ε) :
    ∃ r < R, ∃ u : ℂ, FrameShift n r x u ∧ u ≠ 0 ∧ ‖u‖ < ε := by
  classical
  let X := strictOrbit n R x
  have hxinf := hx.mono (strictOrbit_subset_orbit n R x)
  have hsubset : X ⊆ diskUnion R R := by
    intro y hy
    apply setOf_infinite_orbit_subset_diskUnion n R
    change (orbit n n R R y).Infinite
    rwa [orbit_eq_of_mem (strictOrbit_subset_orbit n R x hy)]
  have hK : IsCompact (diskUnion R R) :=
    (isCompact_closedBall leftCenter R).union (isCompact_closedBall rightCenter R)
  obtain ⟨T, -, hT, hcover⟩ := hK.finite_cover_balls (half_pos hε)
  have hframe (p : X) :
      ∃ r < R, ∃ α : ℂ, α ^ n = 1 ∧ p.val ∈ frameEndpoints n r x α := by
    obtain ⟨r, hr, hp⟩ := p.2
    rw [← image_reachableFrames_eq_orbit hn] at hp
    obtain ⟨⟨α, b⟩, hf, he⟩ := hp
    have hf' : ReachableFrame n r x (α, b) := hf
    refine ⟨r, hr, α, hf'.pow_fst_eq_one hn, (mem_frameEndpoints_iff_reachableFrame hn).2 ?_⟩
    rw [← he, add_sub_cancel_left]
    exact hf'
  choose r hr α hα hp using hframe
  choose c hc hdist using fun p : X ↦ mem_iUnion₂.1 (hcover (hsubset p.2))
  let code (p : X) := (α p, c p)
  have hmaps : MapsTo code univ ({a : ℂ | a ^ n = 1} ×ˢ T) :=
    fun p _ ↦ ⟨hα p, hc p⟩
  let : Infinite X := hx.to_subtype
  obtain ⟨p, -, q, -, hpq, he⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
    hmaps ((finite_setOf_pow_eq_one hn).prod hT)
  obtain ⟨hαpq, hcpq⟩ : α p = α q ∧ c p = c q := Prod.mk.inj he
  let t := max (r p) (r q)
  have hmono {u v : ℝ} (huv : u ≤ v) {a z : ℂ} (hz : z ∈ frameEndpoints n u x a) :
      z ∈ frameEndpoints n v x a := by
    obtain ⟨w, hw, hglob⟩ := hz
    exact ⟨w, hw.mono huv, hglob⟩
  have hp' : p.val ∈ frameEndpoints n t x (α p) := hmono (le_max_left _ _) (hp p)
  have hq' : q.val ∈ frameEndpoints n t x (α p) :=
    hαpq ▸ hmono (le_max_right _ _) (hp q)
  have hnorm := norm_eq_one_of_pow_eq_one (hα p) hn
  have hα₀ := norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)
  have hdq : dist q.val (c p) < ε / 2 := by rw [hcpq]; exact hdist q
  refine ⟨t, max_lt (hr p) (hr q), _, frameShift_of_mem_frameEndpoints hn hp' hq',
    div_ne_zero (sub_ne_zero.mpr (fun h ↦ hpq (Subtype.ext h.symm))) hα₀, ?_⟩
  rw [norm_div, hnorm, div_one, ← dist_eq_norm]
  linarith only [dist_triangle_right q.val p.val (c p), hdq, mem_ball.1 (hdist p)]

private theorem hasSmallFrameBasis_of_infinite_strictOrbit_of_nonreal_frameReturn
    {R : ℝ} {α : ℂ} (hn : n ≠ 0) (hx : (strictOrbit n R x).Infinite)
    (him : α.im ≠ 0) (h : x ∈ closure (frameEndpoints n R x α)) :
    HasSmallFrameBasis n R x := by
  by_contra hfail
  have hxinf := hx.mono (strictOrbit_subset_orbit n R x)
  obtain ⟨V, δ, hV, hδ, hdir⟩ := exists_direction_of_not_hasSmallFrameBasis hn hxinf hfail
  obtain ⟨r, hr, u, hu, hu₀, huδ⟩ :=
    exists_nonzero_frameShift_norm_lt_of_infinite_strictOrbit hn hx hδ
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 h (R - r) (sub_pos.2 hr)
  have hf := (mem_frameEndpoints_iff_reachableFrame hn).1 hz
  have hu' := hu.prepend hn hf (by rw [add_sub_cancel, dist_comm]; exact hd.le)
  have ha := norm_eq_one_of_pow_eq_one (pow_eq_one_of_mem_frameEndpoints hn hz) hn
  have ha₀ := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
  have hV₀ := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
  have hline := hdir u (hu.mono hr.le) huδ
  have hline' := hdir (u / α) hu' (by rwa [norm_div, ha, div_one])
  have hre : (u / V).re ≠ 0 := fun he ↦
    div_ne_zero hu₀ hV₀ (Complex.ext (by simpa using he) (by simpa using hline))
  have hinv : (α⁻¹).im ≠ 0 := by
    rw [inv_im]
    exact div_ne_zero (neg_ne_zero.mpr him) (mt normSq_eq_zero.mp ha₀)
  have he : (u / α) / V = (u / V) * α⁻¹ := by
    simp only [div_eq_mul_inv]
    ac_rfl
  rw [he, mul_im, hline, zero_mul, add_zero] at hline'
  exact mul_ne_zero hre hinv hline'

/-- At the critical radius itself, an approximate spin phase whose square differs
from `1` forces algebraicity at a seed with infinite strict orbit and collinear
small shifts. -/
theorem isAlgebraic_criticalRadius_of_infinite_strictOrbit_of_spinReturn
    (hx : (strictOrbit n (criticalRadius n) x).Infinite) (hs : s ^ 2 ≠ 1)
    (h : HasApproximateSpinReturn n (criticalRadius n) x s)
    (hb : ¬ HasSmallFrameBasis n (criticalRadius n) x) : IsAlgebraic ℚ (criticalRadius n) := by
  have hxi := hx.mono (strictOrbit_subset_orbit n (criticalRadius n) x)
  have hinf : (infiniteRadii n).Nonempty := ⟨_, infinite_GG_of_infinite_orbit hxi⟩
  have hn := order_ne_zero_of_nonempty hinf
  have hframe := h.mem_closure_frameEndpoints hn (zero_lt_one.trans (one_lt_criticalRadius hinf))
  rcases factor_eq_neg_one_or_im_ne_zero hn hframe hs with hneg | him
  · exact isAlgebraic_criticalRadius_of_neg_one_frameReturn hxi le_rfl (hneg ▸ hframe) hb
  · exact (hb (hasSmallFrameBasis_of_infinite_strictOrbit_of_nonreal_frameReturn
      hn hx him hframe)).elim

/-- If the critical radius is transcendental, any line-covered minimal strict set
has a boundary-free seed whose approximate spin return phases at that radius are
exactly the signs. -/
theorem _root_.TDCSG.CriticalRadius.IsMinimalStrictSet.exists_approximateSpinReturn_iff_sign
    {K : Set ℂ} (hK : IsMinimalStrictSet n (criticalRadius n) K) (hline : CoveredByLines K)
    (hR : ¬ IsAlgebraic ℚ (criticalRadius n)) :
    ∃ x ∈ K, Disjoint (orbit n n (criticalRadius n) (criticalRadius n) x)
      (diskBoundary (criticalRadius n)) ∧
      ∀ s : ℂ, HasApproximateSpinReturn n (criticalRadius n) x s ↔ s = 1 ∨ s = -1 := by
  obtain ⟨x, hx, hfree, hbase⟩ := hK.exists_not_hasSmallFrameBasis_of_coveredByLines hline
  have hxi := hK.infinite x hx
  have hn := hK.order_ne_zero
  have hxstrict : (strictOrbit n (criticalRadius n) x).Infinite := by
    rwa [strictOrbit_eq_orbit_of_disjoint_diskBoundary hn hfree]
  refine ⟨x, hx, hfree, fun s ↦ ⟨fun h ↦ sq_eq_one_iff.1 ?_, ?_⟩⟩
  · by_contra hs
    exact hR (isAlgebraic_criticalRadius_of_infinite_strictOrbit_of_spinReturn
      hxstrict hs h hbase)
  · rintro (rfl | rfl) ε hε
    · exact ⟨1, (spinLiftGroup n (criticalRadius n)).one_mem, by simpa using hε,
        spinLiftPhase_one x⟩
    · have hr := zero_lt_one.trans
        (one_lt_criticalRadius ⟨_, infinite_GG_of_infinite_orbit hxi⟩)
      obtain ⟨G, hG, hfix, hphase⟩ := exists_fixed_spinLiftPhase_eq_neg_one hn hr
        (setOf_infinite_orbit_subset_diskUnion n (criticalRadius n) hxi)
      exact ⟨G, hG, by simpa [hfix] using hε, hphase⟩

end TDCSG.Family

end

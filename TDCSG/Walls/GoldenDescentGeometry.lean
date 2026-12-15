/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.GoldenDescent
import TDCSG.Supercritical.DescentAngle
import TDCSG.Supercritical.FiveTriangle
import Mathlib.Analysis.Real.Cardinality

/-! # Geometry of a possible fivefold descent obstruction -/

@[expose] public section

open Complex Metric Set TDCSG.Continuation TDCSG.CriticalRadius TDCSG.CriticalRadius.FoldedWalk
open TDCSG.Family TDCSG.Supercritical
open scoped ComplexConjugate ENNReal Real

namespace TDCSG.Walls.FiniteCut

variable {r : ℝ} {x y : ℂ}

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5
local notation "S" => necklaceRadius 5
local notation "E" => Five.Cyc.embed Five.pointE

private theorem five_radii : (infiniteRadii 5).Nonempty :=
  ⟨_, infinite_GG_of_infinite_orbit five_critical_coexistence.1⟩

private theorem turn_toward_zero_left (hx : x ∈ leftDisk r)
    (hmin : ∀ y ∈ enlargedOrbitClosure r x, ‖x‖ ≤ ‖y‖) :
    ‖x + 1‖ * Real.cos (π / 5) ≤ x.re + 1 := by
  obtain ⟨k, hk⟩ := exists_nearest_power_cos (by decide : 3 ≤ 5) 1 (x - leftCenter)
  have hc : ‖x‖ ≤ ‖(diskRotation 5 leftCenter r)^[k] x‖ := by
    have hstep : MapsTo (diskRotation 5 leftCenter r) (orbit 5 5 r r x) (orbit 5 5 r r x) :=
      fun _ hy ↦ apply_mem_orbit (permA_mem_GG 5 5 r r) hy
    exact hmin _ (orbit_subset_enlargedOrbitClosure (hstep.iterate k (mem_orbit_self ..)))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hc 2
  rw [iterate_diskRotation_of_mem hx, iterate_rotation, leftCenter, show x - (-1) = x + 1 by ring,
    neg_add_eq_sub, norm_sub_rev] at hsq
  simp only [leftCenter, sub_neg_eq_add, norm_one, one_pow, mul_one, Nat.cast_ofNat] at hk
  have he : ‖x‖ ^ 2 = ‖x + 1‖ ^ 2 + 1 - 2 * (x.re + 1) := by
    have h := normSq_sub (x + 1) 1
    simpa only [add_sub_cancel_right, normSq_eq_norm_sq, norm_one, one_pow, map_one, mul_one,
      add_re, one_re] using h
  rw [he] at hsq
  linarith

private theorem cone_of_turn_toward_zero_left
    (h : ‖x + 1‖ * Real.cos (π / 5) ≤ x.re + 1) :
    0 ≤ x.re + 1 ∧ |x.im| ≤ (x.re + 1) * Real.tan (π / 5) := by
  let t := π / 5
  have hc : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by dsimp [t]; linarith [Real.pi_pos],
      by dsimp [t]; linarith [Real.pi_pos]⟩
  have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi
    (by dsimp [t]; positivity) (by dsimp [t]; linarith [Real.pi_pos])
  have hpos := mul_nonneg (norm_nonneg (x + 1)) hc.le
  have he : ‖x + 1‖ ^ 2 = (x.re + 1) ^ 2 + |x.im| ^ 2 := by
    rw [Complex.sq_norm, normSq_apply, sq_abs, add_re, add_im, one_re, one_im, add_zero]
    ring
  have hi : |x.im| ≤ ‖x + 1‖ * Real.sin t := by
    have hsq := pow_le_pow_left₀ hpos h 2
    have htrig := congrArg (‖x + 1‖ ^ 2 * ·) (Real.sin_sq_add_cos_sq t)
    have hp := mul_nonneg (norm_nonneg (x + 1)) hs
    by_contra! hlt
    nlinarith only [he, hsq, htrig, hp,
      pow_lt_pow_left₀ hlt hp (by decide : (2 : ℕ) ≠ 0)]
  refine ⟨hpos.trans h, ?_⟩
  change |x.im| ≤ (x.re + 1) * Real.tan t
  rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, le_div_iff₀ hc]
  exact (mul_le_mul_of_nonneg_right hi hc.le).trans
    (by simpa only [mul_right_comm] using mul_le_mul_of_nonneg_right h hs)

private theorem tan_pi_five_lt_one : Real.tan (π / 5) < 1 := by
  rw [← Real.tan_pi_div_four]
  exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by positivity)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private theorem norm_sq_left (x : ℂ) : ‖x + 1‖ ^ 2 = (x.re + 1) ^ 2 + x.im ^ 2 := by
  rw [Complex.sq_norm, normSq_apply, add_re, add_im, one_re, one_im, add_zero]
  ring

private theorem norm_sq_right (x : ℂ) : ‖x - 1‖ ^ 2 = (x.re - 1) ^ 2 + x.im ^ 2 := by
  rw [Complex.sq_norm, normSq_apply, sub_re, sub_im, one_re, one_im, sub_zero]
  ring

private theorem rightDisk_of_leftDisk_of_min (hr : 2 ≤ r) (hx : x ∈ leftDisk r)
    (hmin : ∀ y ∈ enlargedOrbitClosure r x, ‖x‖ ≤ ‖y‖) : x ∈ rightDisk r := by
  have hl : ‖x + 1‖ ≤ r := by
    simpa [leftDisk, leftCenter, mem_closedBall, dist_eq_norm] using hx
  apply mem_closedBall.mpr
  rw [rightCenter, dist_eq_norm]
  by_cases hn : 0 ≤ x.re
  · apply le_trans _ hl
    have h := norm_sq_left x
    nlinarith [norm_sq_right x, norm_nonneg (x - 1), norm_nonneg (x + 1)]
  obtain ⟨ha, hb⟩ := cone_of_turn_toward_zero_left (turn_toward_zero_left hx hmin)
  have hc : |x.im| ≤ x.re + 1 :=
    hb.trans ((mul_le_mul_of_nonneg_left tan_pi_five_lt_one.le ha).trans_eq (mul_one _))
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs] at hsq
  have hprod : x.re * (x.re + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn) ha
  apply le_trans _ hr
  nlinarith [norm_sq_right x, norm_nonneg (x - 1)]

private theorem neg_mem_enlargedOrbitClosure (hy : y ∈ enlargedOrbitClosure r x) :
    -y ∈ enlargedOrbitClosure r (-x) := by
  refine mem_enlargedOrbitClosure.mpr fun s hs ↦ ?_
  have hmaps : MapsTo (fun z : ℂ ↦ -z) (strictOrbit 5 s x) (strictOrbit 5 s (-x)) :=
    fun _ ⟨t, ht, hz⟩ ↦ ⟨t, ht, neg_mem_orbit (by decide) hz⟩
  exact hmaps.closure continuous_neg (mem_enlargedOrbitClosure.mp hy s hs)

private theorem conj_mem_enlargedOrbitClosure (hy : y ∈ enlargedOrbitClosure r x) :
    conj y ∈ enlargedOrbitClosure r (conj x) := by
  refine mem_enlargedOrbitClosure.mpr fun s hs ↦ ?_
  have hmaps : MapsTo (fun z : ℂ ↦ conj z) (strictOrbit 5 s x) (strictOrbit 5 s (conj x)) :=
    fun _ ⟨t, ht, hz⟩ ↦ ⟨t, ht, conj_mem_orbit (by decide) hz⟩
  exact hmaps.closure continuous_conj (mem_enlargedOrbitClosure.mp hy s hs)

private theorem min_neg (hmin : ∀ y ∈ enlargedOrbitClosure r x, ‖x‖ ≤ ‖y‖) :
    ∀ y ∈ enlargedOrbitClosure r (-x), ‖-x‖ ≤ ‖y‖ := by
  intro y hy
  simpa only [neg_neg, norm_neg] using hmin (-y) (by simpa using neg_mem_enlargedOrbitClosure hy)

private theorem min_conj (hmin : ∀ y ∈ enlargedOrbitClosure r x, ‖x‖ ≤ ‖y‖) :
    ∀ y ∈ enlargedOrbitClosure r (conj x), ‖conj x‖ ≤ ‖y‖ := by
  intro y hy
  simpa only [norm_conj] using hmin (conj y) (by simpa using conj_mem_enlargedOrbitClosure hy)

private theorem neg_mem_leftDisk (hx : x ∈ rightDisk r) : -x ∈ leftDisk r := by
  rw [leftDisk, mem_closedBall, leftCenter, dist_neg_neg]
  exact hx

private theorem two_lt_criticalRadius : 2 < R := by
  rw [criticalRadius_five]
  apply Real.lt_sqrt_of_sq_lt
  linarith [Real.one_lt_goldenRatio]

/-- A point minimizing norm in an enlarged infinite orbit closure lies in both radius-two
disks and in the intersection of the two inward turning sectors. -/
theorem min_norm_mem_kite (hx : T x ≤ r)
    (hmin : ∀ y ∈ enlargedOrbitClosure r x, ‖x‖ ≤ ‖y‖) :
    x ∈ overlap 2 ∧ |x.re| ≤ 1 ∧ |x.im| ≤ (1 - |x.re|) * Real.tan (π / 5) := by
  have hr : 2 ≤ r := two_lt_criticalRadius.le.trans
    (((isLeast_seedThreshold five_radii).2 (mem_range_self x)).trans hx)
  have hU : x ∈ closedUnion r := setOf_infinite_orbit_subset_diskUnion 5 _
    ((infinite_orbit_iff_seedThreshold_le five_radii).mpr hx)
  have hlr : x ∈ leftDisk r ∧ x ∈ rightDisk r := by
    rcases hU with hl | hright
    · exact ⟨hl, rightDisk_of_leftDisk_of_min hr hl hmin⟩
    · have hleft := neg_mem_leftDisk
        (rightDisk_of_leftDisk_of_min hr (neg_mem_leftDisk hright) (min_neg hmin))
      exact ⟨by simpa using hleft, hright⟩
  obtain ⟨hl, hyL⟩ := cone_of_turn_toward_zero_left (turn_toward_zero_left hlr.1 hmin)
  obtain ⟨hneg, hyR⟩ := cone_of_turn_toward_zero_left
    (turn_toward_zero_left (neg_mem_leftDisk hlr.2) (min_neg hmin))
  simp only [neg_re, neg_im, abs_neg] at hneg hyR
  have habs : |x.re| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have him : |x.im| ≤ (1 - |x.re|) * Real.tan (π / 5) := by
    rcases le_total 0 x.re with h | h
    · simpa [abs_of_nonneg h, sub_eq_add_neg, add_comm] using hyR
    · simpa [abs_of_nonpos h, add_comm] using hyL
  have hi : |x.im| ≤ 1 - |x.re| :=
    him.trans (by simpa using mul_le_mul_of_nonneg_left tan_pi_five_lt_one.le (sub_nonneg.mpr habs))
  have hnL : ‖x + 1‖ ≤ 2 := by
    have hu : ‖x + 1‖ ≤ |x.re + 1| + |x.im| := by
      nlinarith [norm_sq_left x, sq_abs (x.re + 1), sq_abs x.im, norm_nonneg (x + 1),
        abs_nonneg (x.re + 1), abs_nonneg x.im,
        mul_nonneg (abs_nonneg (x.re + 1)) (abs_nonneg x.im)]
    rw [abs_of_nonneg hl] at hu
    linarith [le_abs_self x.re]
  have hnR : ‖x - 1‖ ≤ 2 := by
    have hu : ‖x - 1‖ ≤ |x.re - 1| + |x.im| := by
      nlinarith [norm_sq_right x, sq_abs (x.re - 1), sq_abs x.im, norm_nonneg (x - 1),
        abs_nonneg (x.re - 1), abs_nonneg x.im,
        mul_nonneg (abs_nonneg (x.re - 1)) (abs_nonneg x.im)]
    rw [abs_of_nonpos (by linarith : x.re - 1 ≤ 0)] at hu
    linarith [neg_le_abs x.re]
  exact ⟨⟨by simpa [leftDisk, leftCenter, mem_closedBall, dist_eq_norm] using hnL,
    by simpa [rightDisk, rightCenter, mem_closedBall, dist_eq_norm] using hnR⟩, habs, him⟩

private theorem seedThreshold_neg (x : ℂ) : T (-x) = T x := by
  have h (z : ℂ) : T (-z) ≤ T z :=
    (infinite_orbit_iff_seedThreshold_le five_radii).mp (infinite_of_injOn_mapsTo
      neg_injective.injOn (fun _ hy ↦ neg_mem_orbit (by decide) hy)
      (infinite_orbit_seedThreshold five_radii z))
  exact (h x).antisymm (by simpa using h (-x))

private theorem seedThreshold_conj (x : ℂ) : T (conj x) = T x := by
  have hinj : Function.Injective (fun z : ℂ ↦ conj z) := by
    intro a b hab
    simpa only [conj_conj] using congrArg (fun z : ℂ ↦ conj z) hab
  have h (z : ℂ) : T (conj z) ≤ T z :=
    (infinite_orbit_iff_seedThreshold_le five_radii).mp (infinite_of_injOn_mapsTo
      hinj.injOn (fun _ hy ↦ conj_mem_orbit (by decide) hy)
      (infinite_orbit_seedThreshold five_radii z))
  exact (h x).antisymm (by simpa using h (conj x))

/-- An obstruction can be searched for in the upper right quarter of the kite, strictly
below the necklace radius and outside the central increment ball. -/
theorem not_exact_five_iff_min_norm_quadrant :
    ¬ Exact 5 ↔ ∃ x : ℂ, 0 ≤ x.re ∧ 0 ≤ x.im ∧ x ≠ 0 ∧ T x < S ∧
      T x - R < ‖x‖ ∧ ‖x‖ ≤ 1 ∧ x.im ≤ (1 - x.re) * Real.tan (π / 5) ∧
      ∀ y ∈ enlargedOrbitClosure (T x) x, ‖x‖ ≤ ‖y‖ := by
  rw [not_exact_five_iff_min_norm]
  refine ⟨?_, fun ⟨x, _, _, hx, _, _, _, _, h⟩ ↦ ⟨x, hx, h⟩⟩
  rintro ⟨z, hzne, hzmin⟩
  obtain ⟨x, hxne, hxre, hxim, hmin⟩ : ∃ x : ℂ, x ≠ 0 ∧ 0 ≤ x.re ∧ 0 ≤ x.im ∧
      ∀ y ∈ enlargedOrbitClosure (T x) x, ‖x‖ ≤ ‖y‖ := by
    obtain ⟨u, hune, hure, humin⟩ : ∃ u : ℂ, u ≠ 0 ∧ 0 ≤ u.re ∧
        ∀ y ∈ enlargedOrbitClosure (T u) u, ‖u‖ ≤ ‖y‖ := by
      rcases le_total 0 z.re with h | h
      · exact ⟨z, hzne, h, hzmin⟩
      · exact ⟨-z, neg_ne_zero.mpr hzne, by simpa using neg_nonneg.mpr h,
          by rw [seedThreshold_neg]; exact min_neg hzmin⟩
    rcases le_total 0 u.im with h | h
    · exact ⟨u, hune, hure, h, humin⟩
    · exact ⟨conj u, by simpa, by simpa using hure, by simpa using neg_nonneg.mpr h,
        by rw [seedThreshold_conj]; exact min_conj humin⟩
  have hno : (0 : ℂ) ∉ enlargedOrbitClosure (T x) x := by
    intro h
    exact (norm_pos_iff.mpr hxne).not_ge (by simpa using hmin 0 h)
  have hS := lt_of_not_ge fun hS ↦ hno (zero_mem_enlargedOrbitClosure_of_necklace_le le_rfl hS)
  have hn := lt_of_not_ge fun hn ↦ hno
    (zero_mem_enlargedOrbitClosure_of_norm_le (mem_enlargedOrbitClosure_self _ _) hn)
  obtain ⟨-, hre, him⟩ := min_norm_mem_kite le_rfl hmin
  rw [abs_of_nonneg hxre] at hre him
  rw [abs_of_nonneg hxim] at him
  have hi := him.trans (mul_le_of_le_one_right (sub_nonneg.mpr hre) tan_pi_five_lt_one.le)
  have hsq : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  have hprod := mul_nonneg hxre hxim
  have hnorm : ‖x‖ ≤ x.re + x.im := by
    nlinarith [norm_nonneg x]
  exact ⟨x, hxre, hxim, hxne, hS, hn, by linarith, him, hmin⟩

/-- An obstructing enlarged closure stays strictly farther from the critical zero closure
than the available radius increment, at every point of the obstructing closure. -/
theorem dist_enlargedOrbitClosure_gt_of_min_norm (hx : x ≠ 0)
    (hmin : ∀ z ∈ enlargedOrbitClosure (T x) x, ‖x‖ ≤ ‖z‖)
    {p y : ℂ} (hp : p ∈ enlargedOrbitClosure R 0) (hy : y ∈ enlargedOrbitClosure (T x) x) :
    T x - R < dist y p := by
  apply lt_of_not_ge
  intro h
  have hzero := zero_mem_enlargedOrbitClosure_of_dist_le hp hy h
  exact (norm_pos_iff.mpr hx).not_ge (by simpa using hmin 0 hzero)

/-- The radius-two orbit of a possible obstruction is finite, and every one of its
points has norm at least the norm of the obstruction. -/
theorem finite_two_and_min_norm (hx : T x ≤ r)
    (hmin : ∀ y ∈ enlargedOrbitClosure r x, ‖x‖ ≤ ‖y‖) :
    (orbit 5 5 2 2 x).Finite ∧ ∀ y ∈ orbit 5 5 2 2 x, ‖x‖ ≤ ‖y‖ := by
  have hr := two_lt_criticalRadius.le.trans
    (((isLeast_seedThreshold five_radii).2 (mem_range_self x)).trans hx)
  refine ⟨?_, fun _ hy ↦ hmin _
    (orbit_subset_enlargedOrbitClosure (orbit_mono 5 5 hr hr x hy))⟩
  apply Set.not_infinite.mp
  intro h
  exact two_lt_criticalRadius.not_ge (criticalRadius_le (infinite_GG_of_infinite_orbit h))

/-- All seeds on the critical chord have threshold equal to the first radius and approach
zero after every strict enlargement. -/
theorem critical_chord_seedThreshold (hx : x ∈ segment ℝ (-E) E) :
    T x = R ∧ 0 ∈ enlargedOrbitClosure R x := by
  have hclosure (s : ℝ) (hs : R < s) :
      closure (strictOrbit 5 s x) = closure (strictOrbit 5 s 0) :=
    closure_strictOrbit_eq_zero_of_dist_chord_lt hx (by simpa using sub_pos.mpr hs)
  have hx' : x ∈ enlargedOrbitClosure R 0 := by
    refine mem_enlargedOrbitClosure.mpr fun s hs ↦ ?_
    rw [← hclosure s hs]
    exact subset_closure (mem_strictOrbit_self ..)
  have hT₀ := (infinite_orbit_iff_seedThreshold_le five_radii).mp five_critical_coexistence.1
  refine ⟨(seedThreshold_le_of_mem_enlargedOrbitClosure hT₀ hx').antisymm
      ((isLeast_seedThreshold five_radii).2 (mem_range_self x)), ?_⟩
  rw [enlargedOrbitClosure_eq_of_mem hx']
  exact mem_enlargedOrbitClosure_self R 0

/-- The infimum formula can hold even when no word realizes it. The witness can lie on
the critical chord and have no unrestricted spelling to zero at any radius. -/
theorem exists_unattained_seedThreshold_iInf :
    ∃ x : ℂ, x ∈ segment ℝ (-E) E ∧ T x = R ∧
      (disks 5).endpoint x 0 = ⊤ ∧
      (⨅ w : List Letter, max ((disks 5).price w x) (R + ‖globalWord 5 w x‖)) = R ∧
      ∀ w : List Letter, R < max ((disks 5).price w x) (R + ‖globalWord 5 w x‖) := by
  let f := fun t : ℝ ↦ -E + t • (E - -E)
  have hinj : Function.Injective f := by
    intro a b he
    have h : (((2 * (a - b) : ℝ) : ℂ)) * E = 0 := by
      simp only [f, Complex.real_smul] at he
      push_cast at he ⊢
      linear_combination he
    exact sub_eq_zero.mp ((mul_eq_zero.mp (Complex.ofReal_eq_zero.mp
      ((mul_eq_zero.mp h).resolve_right Five.embed_pointE_ne_zero))).resolve_left two_ne_zero)
  let Q := range fun w : List Letter ↦ globalWord 5 w 0
  let : Finite Letter := Set.finite_univ_iff.mp (by
    rw [show (univ : Set Letter) = {.a, .aInv, .b, .bInv} by ext l; cases l <;> simp]
    exact (finite_singleton _).insert _ |>.insert _ |>.insert _)
  have hc : (f ⁻¹' Q).Countable := (countable_range _).preimage hinj
  obtain ⟨a, ha, hn⟩ : ∃ a ∈ Icc (0 : ℝ) 1, f a ∉ Q := by
    by_contra! h
    have hb : (Icc (0 : ℝ) 1).Countable := hc.mono (fun a ha ↦ h a ha)
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) (Cardinal.Real.Icc_countable_iff.mp hb)
  have haE : f a ∈ segment ℝ (-E) E := by
    rw [segment_eq_image']
    exact ⟨a, ha, rfl⟩
  obtain ⟨hT, hzero⟩ := critical_chord_seedThreshold haE
  have he : (disks 5).endpoint (f a) 0 = ⊤ := by
    by_contra! ht
    obtain ⟨w, hw, -⟩ := (disks 5).endpoint_lt_iff.mp (lt_top_iff_ne_top.mpr ht)
    have hrev := (disks 5).run_reverse w (f a)
    rw [hw, run_disks] at hrev
    exact hn ⟨_, hrev⟩
  have hformula := seedThreshold_eq_iInf_iff.mpr (hT ▸ hzero)
  refine ⟨f a, haE, hT, he, hformula.symm.trans hT, fun w ↦ ?_⟩
  by_contra! hw
  have h0 : globalWord 5 w (f a) = 0 := by
    apply norm_eq_zero.mp
    exact le_antisymm (by linarith [(le_max_right ((disks 5).price w (f a)) _).trans hw])
      (norm_nonneg _)
  have hf : (disks 5).endpoint (f a) 0 < ⊤ := (disks 5).endpoint_lt_iff.mpr
    ⟨w, (congrFun (run_disks 5 w) _).trans h0, ENNReal.ofReal_lt_top⟩
  exact hf.ne he

end TDCSG.Walls.FiniteCut

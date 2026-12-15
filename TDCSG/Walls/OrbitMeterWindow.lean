/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.OrbitMeterWidth
import TDCSG.Walls.GoldenDescentGeometry
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! # Size and saturation of the fivefold accumulation window -/

public section

open Metric Set
open TDCSG.CriticalRadius TDCSG.Supercritical TDCSG.Five TDCSG.Five.Cyc
open scoped goldenRatio Pointwise

namespace TDCSG.Walls.OrbitMeter

local notation "R" => criticalRadius 5
local notation "S" => necklaceRadius 5
local notation "T" => seedThreshold 5
local notation "O" => orbit 5 5

private theorem five_radii : (infiniteRadii 5).Nonempty :=
  ⟨_, infinite_GG_of_infinite_orbit five_critical_coexistence.1⟩

private theorem criticalRadius_pos : 0 < R := by
  rw [criticalRadius_five]
  positivity

/-- Below the necklace threshold the necklace point is a finite seed,
even though it lies in both disks. -/
theorem necklacePoint_mem_overlap_notMem_closedSublevel {r : ℝ} (hr : R ≤ r)
    (hs : r < S) : necklacePoint 5 ∈ overlap r ∧ necklacePoint 5 ∉ closedSublevel r := by
  obtain ⟨_, ε, hε, h, _⟩ := five_coexistence hr hs
  obtain ⟨hp, hf⟩ := h (mem_ball_self hε)
  exact ⟨hp, fun hp' ↦ ((infinite_orbit_iff_seedThreshold_le five_radii).mpr hp') hf⟩

theorem necklaceRadius_le_of_necklacePoint_mem_strictSublevelClosure {r : ℝ} (hr : R ≤ r)
    (hp : necklacePoint 5 ∈ strictSublevelClosure r) : S ≤ r :=
  le_of_not_gt fun hs ↦ (necklacePoint_mem_overlap_notMem_closedSublevel hr hs).2
    (strictSublevelClosure_subset_closedSublevel r hp)

private theorem derivedSet_closedUnion {r : ℝ} (hr : 0 < r) :
    derivedSet (closedUnion r) = closedUnion r := by
  rw [← closure_openUnion hr, derivedSet_closure]
  apply (derivedSet_subset_closure _).antisymm
  have h : IsOpen (openUnion r) := isOpen_ball.union isOpen_ball
  exact closure_minimal (preperfect_iff_subset_derivedSet.mp h.preperfect) (isClosed_derivedSet _)

theorem closedSublevel_eq_closedUnion_iff {r : ℝ} (hr : R ≤ r) :
    closedSublevel r = closedUnion r ↔ S ≤ r := by
  have hr' := criticalRadius_pos.trans_le hr
  constructor
  · intro he
    apply le_of_not_gt
    intro hs
    obtain ⟨hp, hnot⟩ := necklacePoint_mem_overlap_notMem_closedSublevel hr hs
    exact hnot (he ▸ overlap_subset_closedUnion r hp)
  · intro hs
    have hall := ((five_properties_iff hr' _ (Or.inl rfl)).2.1).mpr (necklaceRadius_five ▸ hs)
    exact (closedSublevel_subset_closedUnion r).antisymm fun x hx ↦
      (infinite_orbit_iff_seedThreshold_le five_radii).mp (hall.2 x hx)

/-- The common accumulation window fills the two closed disks exactly from
the necklace radius onward, including at the necklace radius. -/
theorem strictSublevelClosure_eq_closedUnion_iff {r : ℝ} (hr : R < r) :
    strictSublevelClosure r = closedUnion r ↔ S ≤ r := by
  constructor
  · intro he
    exact (closedSublevel_eq_closedUnion_iff hr.le).mp
      ((closedSublevel_subset_closedUnion r).antisymm
        (he ▸ strictSublevelClosure_subset_closedSublevel r))
  · intro hs
    change closure {x | T x < r} = closedUnion r
    rw [← FiniteCut.seed_limits hr]
    change derivedSet (closedSublevel r) = closedUnion r
    rw [(closedSublevel_eq_closedUnion_iff hr.le).mpr hs,
      derivedSet_closedUnion (criticalRadius_pos.trans hr)]

/-- The two-disk union is contained in the ball of radius `r + 1` about zero. -/
theorem norm_le_radius_add_one_of_mem_closedUnion {r : ℝ} {z : ℂ} (hz : z ∈ closedUnion r) :
    ‖z‖ ≤ r + 1 := by
  rcases hz with hz | hz
  · calc
      ‖z‖ ≤ dist z leftCenter + dist leftCenter 0 := by
        simpa only [dist_zero_right] using dist_triangle z leftCenter 0
      _ ≤ r + 1 := by simpa [leftCenter] using add_le_add_right (mem_closedBall.mp hz) 1
  · calc
      ‖z‖ ≤ dist z rightCenter + dist rightCenter 0 := by
        simpa only [dist_zero_right] using dist_triangle z rightCenter 0
      _ ≤ r + 1 := by simpa [rightCenter] using add_le_add_right (mem_closedBall.mp hz) 1

theorem norm_le_radius_add_one_of_mem_strictSublevelClosure {r : ℝ} {z : ℂ}
    (hz : z ∈ strictSublevelClosure r) : ‖z‖ ≤ r + 1 :=
  norm_le_radius_add_one_of_mem_closedUnion
    (closedSublevel_subset_closedUnion r (strictSublevelClosure_subset_closedSublevel r hz))

/-- The union diameter is attained at the two real outer endpoints. -/
theorem diam_closedUnion_eq {r : ℝ} (hr : 0 ≤ r) : diam (closedUnion r) = 2 * (r + 1) := by
  refine le_antisymm (diam_le_of_subset_closedBall (by positivity) (fun z hz ↦
    mem_closedBall_zero_iff.mpr (norm_le_radius_add_one_of_mem_closedUnion hz))) ?_
  let p : ℂ := ((r + 1 : ℝ) : ℂ)
  have hp : p ∈ closedUnion r := Or.inr (by
    change dist p rightCenter ≤ r
    rw [dist_eq_norm, rightCenter, show p - 1 = (r : ℂ) by simp [p], Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr])
  have hq : -p ∈ closedUnion r := Or.inl (by
    change dist (-p) leftCenter ≤ r
    rw [dist_eq_norm, leftCenter, show -p - -1 = -(r : ℂ) by simp [p], norm_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr])
  have h := dist_le_diam_of_mem
    ((isCompact_closedBall leftCenter r).union (isCompact_closedBall rightCenter r)).isBounded
    hp hq
  rw [dist_eq_norm, show p - -p = ((2 * (r + 1) : ℝ) : ℂ) by dsimp [p]; push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
  exact h

theorem diam_strictSublevelClosure_eq {r : ℝ} (hr : S ≤ r) :
    diam (strictSublevelClosure r) = 2 * (r + 1) := by
  have hR := criticalRadius_five_lt_necklaceRadius.trans_le hr
  rw [(strictSublevelClosure_eq_closedUnion_iff hR).mpr hr,
    diam_closedUnion_eq (criticalRadius_pos.trans hR).le]

/-- The coefficient two in the diameter growth bound is attained. -/
theorem diam_strictSublevelClosure_add_eq {r s : ℝ} (hr : S ≤ r) (hrs : r ≤ s) :
    diam (strictSublevelClosure s) = diam (strictSublevelClosure r) + 2 * (s - r) := by
  rw [diam_strictSublevelClosure_eq (hr.trans hrs), diam_strictSublevelClosure_eq hr]
  ring

theorem closure_orbit_eq_closedUnion {r : ℝ} {x : ℂ} (hr : S ≤ r)
    (hx : (O r r x).Infinite) : closure (O r r x) = closedUnion r := by
  have hR := criticalRadius_five_lt_necklaceRadius.trans_le hr
  have hsub := (closure_orbit_subset_closedSublevel hx).trans (closedSublevel_subset_closedUnion r)
  refine hsub.antisymm ?_
  rw [← (strictSublevelClosure_eq_closedUnion_iff hR).mpr hr]
  exact strictSublevelClosure_subset_closure_orbit hx

theorem diam_orbit_eq {r : ℝ} {x : ℂ} (hr : S ≤ r) (hx : (O r r x).Infinite) :
    diam (O r r x) = 2 * (r + 1) := by
  rw [← diam_closure, closure_orbit_eq_closedUnion hr hx,
    diam_closedUnion_eq (criticalRadius_pos.trans_le
      (criticalRadius_five_lt_necklaceRadius.le.trans hr)).le]

/-- The directional width of the full union is twice the radius plus the
projected separation of the centres. -/
theorem width_closedUnion_eq {r : ℝ} (hr : 0 ≤ r) {L : ℂ →L[ℝ] ℝ} (hL : ‖L‖ = 1) :
    width L (closedUnion r) = 2 * r + 2 * |L 1| := by
  let C : Set ℂ := {leftCenter, rightCenter}
  have hC : width L C = 2 * |L 1| := by
    change diam (L '' ({leftCenter, rightCenter} : Set ℂ)) = _
    rw [image_insert_eq, image_singleton, diam_pair, leftCenter, rightCenter, map_neg,
      Real.dist_eq, show -L 1 - L 1 = -(2 * L 1) by ring, abs_neg, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hc : ∀ z ∈ C, closedBall z r ⊆ closedUnion r := by
    intro z hz w hw
    rcases mem_insert_iff.mp hz with rfl | hz
    · exact Or.inl hw
    · obtain rfl := mem_singleton_iff.mp hz
      exact Or.inr hw
  have hlow := width_add_le_of_closedBall_subset (A := C) ⟨leftCenter, mem_insert _ _⟩
    ((isCompact_closedBall leftCenter r).union (isCompact_closedBall rightCenter r)).isBounded
    hr hc hL
  rw [hC, add_comm] at hlow
  refine le_antisymm ?_ hlow
  have bound {z : ℂ} (hz : z ∈ closedUnion r) : |L z| ≤ r + |L 1| := by
    have hb (c : ℂ) (hzc : dist z c ≤ r) : |L z| ≤ r + |L c| := by
      have hd : dist (L z) (L c) ≤ dist z c := by
        simpa only [dist_eq_norm, ← map_sub, hL, one_mul] using L.le_opNorm (z - c)
      calc
        |L z| ≤ dist (L z) (L c) + |L c| := by
          simpa only [Real.dist_eq, sub_zero] using dist_triangle (L z) (L c) 0
        _ ≤ r + |L c| := add_le_add (hd.trans hzc) le_rfl
    rcases hz with hz | hz
    · simpa only [leftCenter, map_neg, abs_neg] using hb leftCenter (mem_closedBall.mp hz)
    · exact hb rightCenter (mem_closedBall.mp hz)
  apply diam_le_of_forall_dist_le (by positivity)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hd : dist (L x) (L y) ≤ |L x| + |L y| := by
    simpa only [Real.dist_eq, sub_zero] using dist_triangle_right (L x) (L y) 0
  linarith [bound hx, bound hy]

theorem width_closedUnion_imCLM {r : ℝ} (hr : 0 ≤ r) :
    width Complex.imCLM (closedUnion r) = 2 * r := by
  rw [width_closedUnion_eq hr Complex.imCLM_norm]
  simp only [Complex.imCLM_apply, Complex.one_im, abs_zero, mul_zero, add_zero]

theorem width_orbit_eq {r : ℝ} {x : ℂ} (hr : S ≤ r) (hx : (O r r x).Infinite)
    {L : ℂ →L[ℝ] ℝ} (hL : ‖L‖ = 1) : width L (O r r x) = 2 * r + 2 * |L 1| := by
  rw [← width_closure, closure_orbit_eq_closedUnion hr hx, width_closedUnion_eq
    (criticalRadius_pos.trans_le (criticalRadius_five_lt_necklaceRadius.le.trans hr)).le hL]

theorem hausdorffDist_closedUnion_le {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    hausdorffDist (closedUnion r) (closedUnion s) ≤ s - r := by
  have hd := sub_nonneg.mpr hrs
  refine hausdorffDist_le_of_mem_dist hd ?_ ?_
  · intro z hz
    have hz' : z ∈ closedUnion s := union_subset_union
      (closedBall_subset_closedBall hrs) (closedBall_subset_closedBall hrs) hz
    exact ⟨z, hz', by simpa using hd⟩
  · intro z hz
    have hb (c : ℂ) (hz' : z ∈ closedBall c s) :
        ∃ w ∈ closedBall c r, dist z w ≤ s - r := by
      have hsum : z ∈ closedBall c r + closedBall (0 : ℂ) (s - r) := by
        rwa [closedBall_add_closedBall hr hd, add_zero, add_sub_cancel]
      obtain ⟨w, hw, v, hv, rfl⟩ := hsum
      exact ⟨w, hw, by simpa [dist_eq_norm] using mem_closedBall_zero_iff.mp hv⟩
    rcases hz with hz | hz
    · obtain ⟨w, hw, hd'⟩ := hb leftCenter hz
      exact ⟨w, Or.inl hw, hd'⟩
    · obtain ⟨w, hw, hd'⟩ := hb rightCenter hz
      exact ⟨w, Or.inr hw, hd'⟩

private theorem norm_sq_critical_tip :
    ‖zeta ^ 2 * (embed pointE + 1) - 1‖ ^ 2 = 3 + 4 * φ := by
  have hr : (zeta ^ 2 * (embed pointE + 1)).re = (1 - 3 * φ) / 2 := by
    rw [show zeta ^ 2 * (embed pointE + 1) = zeta ^ 2 + zeta ^ 3 - zeta ^ 4 by
      simp [embed, pointE]; ring]
    rw [Complex.sub_re, Complex.add_re, re_zeta_sq, re_zeta_pow_three, re_zeta_pow_four]
    ring
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, map_one, mul_one, hr,
    ← Complex.sq_norm, norm_mul, norm_pow, norm_zeta, one_pow, one_mul,
    norm_embed_pointE_add_one_sq]
  ring

/-- A left turn of the critical chord endpoint produces opposite seeds
at distance greater than three from the origin. Both lie in every higher strict sublevel. -/
theorem exists_opposite_strict_seeds_norm_gt_three {r : ℝ} (hr : R < r) :
    ∃ z : ℂ, 3 < ‖z‖ ∧ T z < r ∧ T (-z) < r := by
  let E : ℂ := embed pointE
  let z : ℂ := zeta ^ 2 * (E + 1) - 1
  have hE := (FiniteCut.critical_chord_seedThreshold (right_mem_segment ℝ (-E) E)).1
  have hEnorm : ‖E + 1‖ = R := by
    rw [criticalRadius_five, ← norm_embed_pointE_add_one_sq, Real.sqrt_sq (norm_nonneg _)]
  have hleft : E ∈ leftDisk R := by simpa [leftDisk, leftCenter, dist_eq_norm] using hEnorm.le
  have hmap : MapsTo (diskRotation 5 leftCenter R) (O R R E) (O R R E) :=
    fun _ h ↦ apply_mem_orbit (permA_mem_GG 5 5 R R) h
  have hz := hmap.iterate 3 (mem_orbit_self 5 5 R R E)
  rw [iterate_diskRotation_of_mem hleft, iterate_rotation, Nat.cast_ofNat, exp_rotationAngle_five,
    ← pow_mul, show 4 * 3 = 2 + 5 * 2 by decide, pow_add, pow_mul, zeta_pow_five,
    one_pow, mul_one, leftCenter, sub_neg_eq_add, neg_add_eq_sub] at hz
  have hT : T z ≤ R := (infinite_orbit_iff_seedThreshold_le five_radii).mp
    ((orbit_eq_of_mem hz).symm ▸ (infinite_orbit_iff_seedThreshold_le five_radii).mpr hE.le)
  refine ⟨z, ?_, hT.trans_lt hr, by rw [seedThreshold_neg]; exact hT.trans_lt hr⟩
  have hnorm : ‖z‖ ^ 2 = 3 + 4 * φ := norm_sq_critical_tip
  have hφ : 3 / 2 < φ := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    rw [Real.goldenRatio]
    nlinarith [Real.sqrt_nonneg 5]
  apply lt_of_not_ge
  intro hn
  nlinarith [pow_le_pow_left₀ (norm_nonneg z) hn 2]

theorem six_lt_diam_strictSublevelClosure {r : ℝ} (hr : R < r) :
    6 < diam (strictSublevelClosure r) := by
  obtain ⟨z, hn, hz, hneg⟩ := exists_opposite_strict_seeds_norm_gt_three hr
  have h := dist_le_diam_of_mem (isBounded_strictSublevelClosure r)
    (subset_closure (show z ∈ {z | T z < r} from hz))
    (subset_closure (show -z ∈ {z | T z < r} from hneg))
  rw [dist_eq_norm, sub_neg_eq_add, ← two_mul, norm_mul, Complex.norm_two] at h
  linarith

end TDCSG.Walls.OrbitMeter

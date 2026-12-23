/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! Independent checks of the fivefold limit, transport and full-lens theorems. -/

open Filter Metric Set TDCSG TDCSG.CriticalRadius TDCSG.Continuation TDCSG.Family
open TDCSG.Five TDCSG.Walls.FiniteCut
open scoped Topology

namespace TDCSG.LensReview

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

private theorem five_radii : (infiniteRadii 5).Nonempty :=
  ⟨R, infinite_GG_of_infinite_orbit Supercritical.five_critical_coexistence.1⟩

private theorem zero_threshold : T 0 = R :=
  ((infinite_orbit_iff_seedThreshold_le five_radii).mp
    Supercritical.five_critical_coexistence.1).antisymm
    ((isLeast_seedThreshold five_radii).2 (mem_range_self 0))

/-- The common limit set above criticality contains a neighbourhood of zero. -/
theorem near_zero_in_both_derived_sets {r : ℝ} (hr : R < r) (x : ℂ)
    (hx : (orbit 5 5 r r x).Infinite) :
    ball 0 (r - R) ⊆ derivedSet (orbit 5 5 r r x) ∩ derivedSet {z | T z ≤ r} := by
  rw [common_limits hr hx, seed_limits hr, inter_self]
  intro z hz
  apply subset_closure
  have h := (lipschitzWith_seedThreshold five_radii).dist_le_mul z 0
  rw [NNReal.coe_one, one_mul, Real.dist_eq, zero_threshold] at h
  change T z < r
  have hlt : dist z 0 < r - R := mem_ball.mp hz
  linarith [le_abs_self (T z - R)]

/-- Discarding the common limit set leaves finitely many infinite seeds,
each isolated in the closed sublevel. -/
theorem isolated_infinite_seeds_finite {r : ℝ} (hr : R < r) :
    ({z | T z ≤ r} \ derivedSet {z | T z ≤ r}).Finite := by
  rw [seed_limits hr]
  refine (finite_minima hr).subset ?_
  rintro z ⟨hz, hz'⟩
  have he : r ≤ T z := le_of_not_gt fun ht ↦ hz' (subset_closure ht)
  refine ⟨he, Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hz') ?_⟩
  intro y hy
  exact (show T z ≤ r from hz).trans (le_of_not_gt fun ht ↦ hy (subset_closure ht))

/-- An orbit with critical threshold is infinite there, yet carries no full
Penrose crop transport at that radius. -/
theorem critical_zero_crop_obstruction :
    (orbit 5 5 R R 0).Infinite ∧ ¬ ∃ a, PenroseCropTransport R 0 a :=
  ⟨Supercritical.five_critical_coexistence.1, fun h ↦ (lt_irrefl R) ((exists_anchor_iff.mp h).1)⟩

/-- At the threshold of some seed strictly above criticality, the endpoint
price to an actual anchor is attained and every strict path to it fails. -/
theorem some_threshold_anchor_requires_contact :
    ∃ x a : ℂ, R < T x ∧ PenroseCropTransport (T x) x a ∧
      a ∉ strictOrbit 5 (T x) x ∧ (disks 5).endpoint x a = ENNReal.ofReal (T x) := by
  obtain ⟨ε, hε, hf, -⟩ := Supercritical.five_critical_coexistence.2
  let x := Supercritical.necklacePoint 5
  have hfin : (orbit 5 5 R R x).Finite := (hf (mem_ball_self hε)).2
  have hx : R < T x := lt_of_not_ge fun h ↦
    hfin.not_infinite ((infinite_orbit_iff_seedThreshold_le five_radii).mpr h)
  obtain ⟨a, -, ha⟩ := penroseCropTransport_at_threshold_iff.mpr hx
  exact ⟨x, a, hx, ha, ha.endpoint_eq (mem_strictOrbit_self ..)⟩

/-- At every centre, the sharp fixed-disk radius already works for all ten
directions at every deflation scale. -/
theorem penrose_at_fixed_disk_price (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    PenroseWindow (T c + ρ) (ρ / ‖chordScale k‖) c (chordScale k) := by
  have hn := norm_pos_iff.mpr (chordScale_ne_zero k)
  have h := (isLeast_cyclotomicWindow_all c k (div_pos hρ hn)).1
  change CyclotomicWindow (T c + ρ / ‖chordScale k‖ * ‖chordScale k‖)
    (ρ / ‖chordScale k‖) c (chordScale k) at h
  rw [div_mul_cancel₀ _ hn.ne'] at h
  exact h.penroseWindow

/-- Eventual feasibility of all ten directions has the same cutoff at critical
and noncritical centres. -/
theorem eventual_penrose_iff_all {r ρ : ℝ} (c : ℂ) (hρ : 0 < ρ) :
    (∀ᶠ k in atTop, PenroseWindow r (ρ / ‖chordScale k‖) c (chordScale k)) ↔ T c + ρ ≤ r := by
  constructor
  · intro hw
    apply le_of_tendsto (tendsto_sInf_penroseWindow c hρ)
    have hlarge := (tendsto_chordScale.norm.const_mul (R / 2)).eventually_lt_const
      (show R / 2 * ‖(0 : ℂ)‖ < ρ by simpa using hρ)
    filter_upwards [hw, hlarge] with k hk hb
    have hn := norm_pos_iff.mpr (chordScale_ne_zero k)
    have hb' := (le_div_iff₀ hn).mpr hb.le
    exact csInf_le ⟨_, fun _ h ↦ PenroseWindow.seedThreshold_add_le h hb'
      (chordScale_ne_zero k)⟩ hk
  · intro hr
    exact Eventually.of_forall fun k i f ↦ by
      obtain ⟨w, hw, hv⟩ := penrose_at_fixed_disk_price c hρ k i f
      exact ⟨w, hw, fun p hp hp' ↦ (hv p hp hp').mono hr⟩

/-- At zero disk radius a nonzero chord scale places no lower bound on word
activation. Nonzero displacements have no source and zero has the empty word. -/
theorem zero_width_cyclotomic (r : ℝ) (c : ℂ) (k : ℕ) :
    CyclotomicWindow r 0 c (chordScale k) := by
  intro d hd
  by_cases he : d = 0
  · subst d
    exact ⟨[], fun z ↦ by simp [globalWord], fun _ _ _ ↦ trivial⟩
  have h := (isLeast_cyclotomicWindow_all c k zero_lt_one).1
  obtain ⟨w, hw, -⟩ := h d hd
  refine ⟨w, hw, fun p hp hp' ↦ ?_⟩
  have hp0 := norm_eq_zero.mp (le_antisymm hp (norm_nonneg _))
  subst p
  simp only [zero_add] at hp'
  exact (he (norm_eq_zero.mp (le_antisymm hp' (norm_nonneg _)))).elim

private theorem represented_mul_chord (n : ℕ) :
    ∃ w, ∀ z, globalWord 5 w z = z + (n : ℂ) * chordScale 1 := by
  induction n with
  | zero => exact ⟨[], fun z ↦ by simp [globalWord]⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨v, hv, -⟩ := chordScale_word 0
    exact ⟨w ++ v, fun z ↦ by rw [globalWord_append, hv, hw, Nat.cast_succ]; ring⟩

private theorem midpoint_in_tangent_lens (d : ℂ) :
    dist (-d / 2) 0 = ‖d‖ / 2 ∧ dist (-d / 2 + d) 0 = ‖d‖ / 2 := by
  rw [show -d / 2 + d = d / 2 by ring]
  simp [dist_zero_right]

/-- A displacement beyond the small-mismatch range has one word valid on a
tangent lens, which contains its midpoint. The same displacement has an
empty lens at any smaller radius. -/
theorem large_mismatch_tangent {b : ℝ} (hb : 0 < b) :
    ∃ d : ℂ, b < ‖d‖ ∧ ∃ w,
      (∀ z, globalWord 5 w z = z + d) ∧
      (∀ z : ℂ, dist z 0 ≤ ‖d‖ / 2 → dist (z + d) 0 ≤ ‖d‖ / 2 →
        WordValid 5 (R + ‖d‖ / 2) w z z) ∧
      WordValid 5 (R + ‖d‖ / 2) w (-d / 2) (-d / 2) ∧
      ∀ ρ < ‖d‖ / 2, ¬ ∃ z : ℂ, dist z 0 ≤ ρ ∧ dist (z + d) 0 ≤ ρ := by
  have hn := norm_pos_iff.mpr (chordScale_ne_zero 1)
  obtain ⟨n, hn'⟩ := exists_nat_gt (b / ‖chordScale 1‖)
  let d : ℂ := (n : ℂ) * chordScale 1
  have hd : b < ‖d‖ := by simpa [d, norm_mul] using (div_lt_iff₀ hn).mp hn'
  obtain ⟨w, hw⟩ := represented_mul_chord n
  obtain ⟨v, hv, hvalid⟩ := (word_on_criticalLens_iff
    ⟨w, funext hw⟩ zero_threshold zero_threshold (show 0 < ‖d‖ / 2 by linarith)).mpr
      (.inl (by simpa only [zero_add] using (show d ≠ 0 from norm_pos_iff.mp (hb.trans hd))))
  have hmid := midpoint_in_tangent_lens d
  refine ⟨d, hd, v, congrFun hv, hvalid, hvalid _ hmid.1.le hmid.2.le, ?_⟩
  rintro ρ hρ ⟨z, hz, hz'⟩
  have ht := dist_triangle (z + d) (0 : ℂ) z
  rw [dist_eq_norm, add_sub_cancel_left, dist_comm 0 z] at ht
  linarith

/-- Full-ball activation for aligned critical seeds recovers an active spelling
of the exact affine map at the uninflated radius. This implication does not
require any threshold hypotheses. -/
theorem alignment_recovers_active {ρ : ℝ} {x y : ℂ} {g : ℂ → ℂ} (hρ : 0 < ρ)
    (he : g x = y) (hw : ∃ w, globalWord 5 w = g ∧
      ∀ z, dist z x ≤ ρ → dist (g z) y ≤ ρ → WordValid 5 (R + ρ) w z z) :
    Active 5 R g x := by
  obtain ⟨w, rfl, h⟩ := hw
  have hi : Isometry (globalWord 5 w) := by
    simpa only [run_disks] using (disks 5).isometry_run w
  have hp : Patch 5 (R + ρ) (globalWord 5 w) x ρ := ⟨w, rfl, fun z hz ↦
    h z (mem_ball.mp hz).le (by rw [← he, hi.dist_eq]; exact (mem_ball.mp hz).le)⟩
  simpa only [add_sub_cancel_right] using (patch_iff_active hρ).mp hp

/-- A nonidentity rotation gives an aligned example on the entire closed disk. -/
theorem aligned_left_turn {ρ : ℝ} (hρ : 0 < ρ) :
    let g := globalWord 5 [Letter.aInv]
    g 0 ≠ 0 ∧ T (g 0) = R ∧ ∃ w, globalWord 5 w = g ∧
      ∀ z, dist z 0 ≤ ρ → WordValid 5 (R + ρ) w z z := by
  dsimp only
  let w := [Letter.aInv]
  have hdist : dist (0 : ℂ) leftCenter ≤ R := by
    simpa [leftCenter, dist_eq_norm] using one_le_criticalRadius five_radii
  have hvalid : WordValid 5 R w 0 0 := ⟨mem_closedBall.mpr hdist, mem_closedBall.mpr hdist, trivial⟩
  have hactive : Active 5 R (globalWord 5 w) 0 := ⟨w, rfl, hvalid⟩
  have hmem : globalWord 5 w 0 ∈ orbit 5 5 R R 0 :=
    (mem_orbit_iff_active (by decide)).mpr ⟨_, hactive, rfl⟩
  have hinf : (orbit 5 5 R R (globalWord 5 w 0)).Infinite := by
    rw [orbit_eq_of_mem hmem]
    exact Supercritical.five_critical_coexistence.1
  have hy : T (globalWord 5 w 0) = R := ((infinite_orbit_iff_seedThreshold_le five_radii).mp hinf)
    |>.antisymm ((isLeast_seedThreshold five_radii).2 (mem_range_self _))
  obtain ⟨u, hu, hv⟩ := (word_on_criticalLens_iff ⟨w, rfl⟩ zero_threshold hy hρ).mpr (.inr hactive)
  have hi : Isometry (globalWord 5 w) := by
    simpa only [run_disks] using (disks 5).isometry_run w
  have hmove : globalWord 5 w 0 ≠ 0 := by
    have he : globalWord 5 w 0 = zeta - 1 := by
      simp [w, globalWord, Letter.glob, Letter.center, leftCenter,
        show Letter.factor 5 .aInv = zeta from rfl]
      ring
    intro h
    rw [he, sub_eq_zero] at h
    have hreal := congrArg Complex.re h
    rw [re_zeta, Complex.one_re] at hreal
    linarith [Real.goldenRatio_lt_two]
  exact ⟨hmove, hy, u, hu, fun z hz ↦ hv z hz (by rwa [hi.dist_eq])⟩

#print axioms two_tests
#print axioms cofinite_strict
#print axioms finite_minima
#print axioms common_limits
#print axioms seed_limits
#print axioms infinite_orbit_of_three_lenses
#print axioms isGLB_cyclotomicWindow
#print axioms tendsto_sInf_penroseWindow
#print axioms exists_anchor_iff
#print axioms strict_penroseCropTransport_iff
#print axioms PenroseCropTransport.corner_prices
#print axioms exists_midpoint_centerWalk
#print axioms exists_word_of_common_centerWalk
#print axioms exists_midpoint_descent_word
#print axioms exists_word_on_midpointLens
#print axioms exists_word_on_criticalTranslationLens
#print axioms isLeast_cyclotomicWindow_all
#print axioms word_on_criticalLens_iff
#print axioms eventual_penrose_iff_all
#print axioms large_mismatch_tangent
#print axioms aligned_left_turn

end TDCSG.LensReview

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Joint fivefold tests of length, clearance, rank queries and tap span -/

open Set Metric MeasureTheory TDCSG TDCSG.ThinWall TDCSG.CriticalRadius
open TDCSG.Tensor.CrossingPower TDCSG.Tiling
open CutSynthesis CutSynthesis.Capacity Clearance
open ArcTest ArcGrid PatternSynthesis TapDomino
open scoped ENNReal

namespace PrecisionChecks

local notation "R" => criticalRadius 5

/-- One labelled planar placement. Its exact affine word table is also the
ordered table tested by the independent mechanical phases. -/
def Readouts (C : Set ℂ) (m : ℕ) : Prop :=
  ∃ z : Fin m × Site → ℂ, (∀ i, z i ∈ C) ∧ MovableTable z row ∧
    (∀ q, AdaptiveProfile.Extracts z q ↔ m ≤ q) ∧
    (∀ B, (∃ t, SpanLE t B ∧ ReadsAt (row (m := m)) ((m : ℝ) / ↑(2 * m + 1 : ℕ)) t) ↔
      2 * m - 2 ≤ B)

theorem readouts_of_bank {m : ℕ} (hm : 2 ≤ m) {C : Set ℂ} (hc : Bank C m) :
    Readouts C m := by
  obtain ⟨p, hp, h⟩ := hc
  have hw := h (FiniteSwitch.twice m) (fun _ ↦ false)
  simp only [FiniteSwitch.twice_walk] at hw
  refine ⟨_, fun _ ↦ hp _, hw, fun _ ↦ AdaptiveProfile.full_menu_extracts_iff hm hw.at_center.2,
    fun B ↦ ?_⟩
  constructor
  · rintro ⟨t, ht, hr⟩
    exact span_ge (by omega) (row_injective m) hr ht
  · intro ht
    exact ⟨fun j ↦ 2 * j.val, fun i j ↦ by dsimp; omega,
      (readsAt_iff_gridReads (by omega)).mpr twice_grid⟩

/-- One finite component, two site choices and one common ordered table
for the adaptive profile and the mechanical readout. -/
theorem joint_budget {r : ℝ} {S : Set ℂ} {b : ℝ≥0∞} (hr : R < r) :
    cost r S < b ↔ ∃ D : Set ℂ, IsCompact D ∧ μH[1] D < b ∧ Suppresses r S D ∧
      ∀ x ∈ S, (orbit 5 5 r r x).Infinite →
        ∀ m ≥ 2, ∀ k ≥ 2, ∀ ρ : ℝ, 0 < ρ → ρ ≤ r - R → ∀ ε : ℝ, 0 < ε →
          ((∃ a ∈ orbit 5 5 r r x ∩ ball 0 ρ, a ∉ D ∧ (component 5 r D a).Finite ∧
            Readouts (component 5 r D a ∩ ball 0 ρ) m ∧
            FitsWith (component 5 r D a ∩ ball 0 ρ) (2 * k) k ε) ↔
            ε < ρ * Real.sin (Real.pi / (4 * k))) := by
  constructor
  · intro h
    obtain ⟨D, hc, hl, hs, hD⟩ := (cost_lt_iff hr).mp h
    refine ⟨D, hc, hl, hs, ?_⟩
    intro x hx hi m hm k hk ρ hρ hb ε he
    constructor
    · rintro ⟨_, -, -, -, -, hf⟩
      exact hf.lt (inter_subset_right.trans ball_subset_closedBall) hρ he hk
    · intro ht
      obtain ⟨a, ha, hw, hf, hm', hk'⟩ :=
        (hD x hx hi m (by omega) k hk ρ hρ hb ε he).mpr ht
      exact ⟨a, ha, hw, hf, readouts_of_bank hm hm', hk'⟩
  · rintro ⟨D, hc, hl, hs, -⟩
    exact (cost_le hc.isClosed hs).trans_lt hl

/-- At a common radius in the necklace gap an uncountable family inside the
overlap costs zero, while just the origin costs strictly between zero and infinity. -/
theorem overlap_gap :
    ∃ r > R, cost r {0} ∈ Ioo 0 ∞ ∧
      ∃ U : Set ℂ, ¬ U.Countable ∧ U ⊆ Supercritical.overlap r ∧ cost r U = 0 := by
  obtain ⟨r, hr, ht⟩ := exists_between Supercritical.criticalRadius_five_lt_necklaceRadius
  obtain ⟨hi, _, _, hu, hn⟩ := Supercritical.five_coexistence hr.le ht
  have hp := Suspension.fiveChord.radius_pos.trans hr
  exact ⟨r, hr, ⟨pos_iff_ne_zero.mpr fun h ↦ hi ((cost_eq_zero_iff hr).mp h 0 rfl),
    (cost_le_quadratic hp.le (countable_singleton 0)).trans_lt ENNReal.ofReal_lt_top⟩,
    _, hn, fun _ h ↦ (hu h).1, (cost_eq_zero_iff hr).mpr fun _ h ↦ (hu h).2⟩

/-- The open unit disk alone already costs infinitely much one unit above onset. -/
theorem unit_ball : cost (R + 1) (ball 0 1) = ∞ := by
  apply cost_eq_top_of_dimH
  have he : ball (0 : ℂ) 1 ∩ {x | (orbit 5 5 (R + 1) (R + 1) x).Infinite} =
      ball 0 1 := by
    apply inter_eq_left.mpr
    intro x hx
    have ht : R + dist 0 x ≤ R + 1 := by
      rw [dist_comm]
      exact add_le_add le_rfl (mem_ball.mp hx).le
    exact (infinite_orbit_add_dist Supercritical.five_critical_coexistence.1 x).mono
      (orbit_mono 5 5 ht ht x)
  rw [he, Real.dimH_of_nonempty_interior (by
    exact ⟨0, mem_interior_iff_mem_nhds.mpr (ball_mem_nhds 0 one_pos)⟩), Complex.finrank_real_complex]
  norm_num

theorem countable_gap {S : Set ℂ} (hS : S.Countable) (h : 0 ∈ S) :
    0 < cost (R + 1) S ∧ cost (R + 1) S < cost (R + 1) univ := by
  have hr := lt_add_one R
  have hi := Supercritical.five_critical_coexistence.1.mono (orbit_mono 5 5 hr.le hr.le 0)
  rw [cost_univ hr]
  exact ⟨pos_iff_ne_zero.mpr fun he ↦ hi ((cost_eq_zero_iff hr).mp he 0 h),
    (cost_le_quadratic (Suspension.fiveChord.radius_pos.trans hr).le hS).trans_lt
      ENNReal.ofReal_lt_top⟩

/-- The same compact wall leaves only finite components, of unbounded size. -/
theorem finite_unbounded :
    ∃ D : Set ℂ, IsCompact D ∧ μH[1] D ≠ ∞ ∧ Suppresses (R + 1) {0} D ∧
      ∀ n : ℕ, ∃ a ∈ orbit 5 5 (R + 1) (R + 1) 0, (component 5 (R + 1) D a).Finite ∧
        n < (component 5 (R + 1) D a).encard := by
  have hr := lt_add_one R
  have hi := Supercritical.five_critical_coexistence.1.mono (orbit_mono 5 5 hr.le hr.le 0)
  obtain ⟨D, hc, hl, hs, -⟩ := (joint_budget hr).mp
    (show cost (R + 1) {0} < ∞ by
      rw [← cost_univ hr]
      exact (countable_gap (countable_singleton 0) rfl).2)
  refine ⟨D, hc, hl.ne, hs, fun n ↦ ?_⟩
  obtain ⟨a, ha, -, hn⟩ := unbounded_of_length_ne_top hr hi hc.isClosed hl.ne one_pos n
  exact ⟨a, ha.1, suppresses_iff.mp hs 0 rfl a ha.1, hn.trans_le (encard_mono inter_subset_left)⟩

/-- Dropping closedness allows zero length even while protecting the initial seed. -/
theorem nonclosed_free :
    ∃ D : Set ℂ, (0 : ℂ) ∉ D ∧ Suppresses (R + 1) {0} D ∧ μH[1] D = 0 ∧ ¬ IsClosed D := by
  obtain ⟨D, hd, -, hp, hf⟩ := exists_countable_wall (countable_singleton 0) (finite_singleton 0)
  let : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ one_pos
  have hz := hd.measure_zero μH[1]
  have hs : Suppresses (R + 1) {0} D := suppresses_iff.mpr fun x hx a ha ↦
    (hf x hx (R + 1) a ha).subset (subset_iUnion (fun s ↦ component 5 s D a) (R + 1))
  exact ⟨D, disjoint_singleton_right.mp hp, hs, hz, fun hc ↦
    (countable_gap (countable_singleton 0) rfl).1.not_ge ((cost_le hc hs).trans hz.le)⟩

#print axioms suppresses_iff
#print axioms cost_eq_finite
#print axioms cost_le
#print axioms dimH_le_one_of_length_ne_top
#print axioms nowhereDense_of_length_ne_top
#print axioms Suppresses.truncate
#print axioms cost_eq_compact
#print axioms linear_le_cost
#print axioms cost_eq_zero_iff
#print axioms cost_le_quadratic
#print axioms cost_quadratic
#print axioms Suppresses.cover
#print axioms Suppresses.dimH_le
#print axioms cost_eq_top_of_dimH
#print axioms cost_univ
#print axioms fitsWith_iff_of_length_ne_top
#print axioms unbounded_of_length_ne_top
#print axioms Protected.sum
#print axioms bank_and_clearance_iff
#print axioms cost_lt_iff
#print axioms readouts_of_bank
#print axioms joint_budget
#print axioms overlap_gap
#print axioms unit_ball
#print axioms countable_gap
#print axioms finite_unbounded
#print axioms nonclosed_free

end PrecisionChecks

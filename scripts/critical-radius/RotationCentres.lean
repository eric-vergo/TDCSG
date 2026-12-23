/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-!
# Checks on exact rotation centres and all-phase placement

Run with `lake env lean scripts/critical-radius/RotationCentres.lean`.
-/

open Set Metric TDCSG TDCSG.CriticalRadius TDCSG.CriticalRadius.RotationCentres
open TDCSG.Family TDCSG.Continuation TDCSG.Supercritical TDCSG.Suspension
open TDCSG.CriticalRadius.Sturmian TDCSG.Walls.FiniteCut TDCSG.Five TDCSG.Five.Cyc

namespace RotationCentresChecks

local notation "R" => criticalRadius 5
local notation "P" => -embed pointE
local notation "ζ₇" => Letter.factor 7 Letter.a

/-- Even radius zero gives a genuine pair of centres. -/
theorem disk_centres (n : ℕ) :
    leftCenter ∈ sites n 0 (Letter.factor n .a) ∧ rightCenter ∈ sites n 0 (Letter.factor n .a) := by
  constructor
  · exact ⟨[.a], ⟨mem_closedBall_self le_rfl, mem_closedBall_self le_rfl, trivial⟩,
      fun z ↦ by simp [globalWord, Letter.glob, Letter.center, add_comm]⟩
  · exact ⟨[.b], ⟨mem_closedBall_self le_rfl, mem_closedBall_self le_rfl, trivial⟩,
      fun z ↦ by simp [globalWord, Letter.glob, Letter.center, Letter.factor, add_comm]⟩

theorem distinct : leftCenter ≠ rightCenter := by
  norm_num [leftCenter, rightCenter]

/-- Dropping the factor hypothesis breaks the infinitude implication. -/
theorem three_finite (s : ℝ) : ¬(orbit 3 3 s s leftCenter).Infinite :=
  fun hi ↦ (finite_GG (n₁ := 3) (n₂ := 3) (by decide) s s).not_infinite
    (infinite_GG_of_infinite_orbit hi)

/-- The empty word explains the exclusion of the identity. -/
theorem identity (n : ℕ) (r : ℝ) : sites n r 1 = univ :=
  eq_univ_of_forall (mem_frameEndpoints_self n r)

theorem seven_one_letter : 22 ∈ wordPrices 7 ζ₇ 11 := by
  refine ⟨leftCenter, rightCenter, [.a], [.b], distinct, ?_, ?_, ?_⟩
  · intro z
    simp [globalWord, Letter.glob, Letter.center, add_comm]
  · intro z
    simp [globalWord, Letter.glob, Letter.center, Letter.factor, add_comm]
  simp only [wordCost_cons, Letter.center, dist_self, wordCost_nil, max_self]
  norm_num [leftCenter, rightCenter, dist_eq_norm, ← neg_add']

theorem seven_factor : ζ₇ ^ 12 ≠ 1 :=
  mt ((isPrimitiveRoot_factor (by decide : 7 ≠ 0)).pow_eq_one_iff_dvd 12).mp (by decide)

/-- The two nonidentity factors may even differ. -/
theorem seven_pair {p q u v : ℂ} {r a : ℝ} (hu : u ≠ 1) (hv : v ≠ 1)
    (hp : p ∈ sites 7 r u) (hq : q ∈ sites 7 r v) (hne : p ≠ q)
    (ha : Irrational a) (ha' : a ∈ Ioo 0 1) (hk : (a : ℂ) ∈ cyclotomicField 7) :
    Scale.Supports 7 a (r + 17 * dist p q) := by
  have hp' : p ∈ sites 7 r ζ₇ := by rw [← seven_sites]; exact ⟨u, hu, hp⟩
  have hq' : q ∈ sites 7 r ζ₇ := by rw [← seven_sites]; exact ⟨v, hv, hq⟩
  exact ((anchored_eleven (by decide) (by decide) seven_factor hp' hq' hne ha ha' hk).mono
    (by linarith [dist_nonneg (x := p) (y := q)])).supports

/-- The one-letter pair works without any numerical certificate. -/
theorem seven_trace : Anchored 7 22 leftCenter (Int.fract (2 * (ζ₇).re)) := by
  obtain ⟨hp, hq⟩ := disk_centres 7
  apply anchored_trace (by decide) seven_factor hp hq distinct
  apply (price_lt (by decide) seven_factor hp distinct).trans_le
  norm_num [leftCenter, rightCenter, dist_eq_norm, ← neg_add']

/-- Actual all-phase tracks at an earlier certified upper bound. -/
theorem seven_fixed {a : ℝ} (ha : Irrational a) (ha' : a ∈ Ioo 0 1)
    (hk : (a : ℂ) ∈ cyclotomicField 7) : Anchored 7 1.6235761558844 0 a :=
  seven_anchored (by norm_num) ha ha' hk

theorem seven_cheaper :
    ∃ t ∈ wordPrices 7 ζ₇ 11, criticalRadius 7 < t ∧ t < 1.6235761558844 ∧ IsAlgebraic ℚ t :=
  seven_prices (by norm_num)

theorem no_golden_seven (s : ℝ) : ¬Scale.Supports 7 alpha s :=
  fun h ↦ (by decide : ¬5 ∣ 7) ((alpha_mem_iff (by decide)).mp
    (h.slope (by decide) alpha_irrational alpha_mem_Ioo))

open Filter
open scoped Topology

/-- Even for a slope outside the field, any finite batch of phases and any finite
prefix length can be matched simultaneously by one anchored slope. -/
theorem seven_prefixes {t : ℝ} (ht : t ∈ Ico 0 1) (F : Finset ℝ) (N : ℕ) :
    ∃ b ∈ Ioo t 1, Irrational b ∧ Anchored 7 1.6235761558844 0 b ∧
      ∀ x ∈ F, ∀ i < N, bit b x i = bit t x i := by
  have h : ∀ᶠ b in 𝓝[>] t, ∀ x ∈ (F : Set ℝ), ∀ i ∈ Set.Iic N,
      ⌊x + i * b⌋ = ⌊x + i * t⌋ := by
    refine F.finite_toSet.eventually_all.mpr fun x _ ↦
      (Set.finite_Iic N).eventually_all.mpr fun i _ ↦ ?_
    have hc : Continuous fun y : ℝ ↦ x + i * y := by fun_prop
    have hu : ∀ᶠ b in 𝓝 t, x + i * b < ↑⌊x + i * t⌋ + 1 :=
      hc.continuousAt.eventually (eventually_lt_nhds (Int.lt_floor_add_one _))
    filter_upwards [eventually_mem_nhdsWithin, hu.filter_mono nhdsWithin_le_nhds] with b hb h
    exact Int.floor_eq_iff.mpr ⟨(Int.floor_le _).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (le_of_lt hb) (Nat.cast_nonneg i))), h⟩
  obtain ⟨v, hv, he⟩ := (nhdsGT_basis t).eventually_iff.mp h
  let a := 2 * (ζ₇).re
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (sub_lt_sub_right (lt_min ht.2 hv) a)
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp (lt_sub_iff_add_lt'.mp hq')
  have hb := sub_lt_iff_lt_add'.mp hq
  have hi := (irrational_two_mul_re_factor (n := 7) (by decide)).add_ratCast q
  have hk : ((a + q : ℝ) : ℂ) ∈ cyclotomicField 7 := by
    have hζ : ζ₇ ∈ cyclotomicField 7 := IntermediateField.subset_adjoin _ _ (mem_singleton _)
    rw [Complex.ofReal_add, Complex.ofReal_ratCast, show a = _ from rfl,
      ← Complex.add_conj, ← Complex.inv_eq_conj (Letter.norm_factor 7 .a)]
    exact add_mem (add_mem hζ (inv_mem hζ)) ((cyclotomicField 7).algebraMap_mem q)
  refine ⟨a + q, ⟨hb, h₁⟩, hi, seven_fixed hi ⟨ht.1.trans_lt hb, h₁⟩ hk, ?_⟩
  intro x hx i hi
  have hfloor := he (show a + q ∈ Ioo t v from ⟨hb, h₂⟩) x hx
  rw [bit, bit, hfloor (i + 1) hi, hfloor i hi.le]

/-- The negative chord endpoint cannot be an exact centre for the primitive factor. -/
theorem five_negative : P ∉ sites 5 R Five.zeta := by
  intro h
  have hf := (mem_frameEndpoints_iff_reachableFrame (by decide : 5 ≠ 0)).mp
    (show P ∈ frameEndpoints 5 R P Five.zeta from h)
  have hc : HasFrameCollision 5 R P := by
    intro inj
    have he := inj (show (Five.zeta, P - Five.zeta * P) ∈ reachableFrames 5 R P from hf)
      (show ((1, 0) : ℂ × ℂ) ∈ reachableFrames 5 R P from ReachableFrame.one) (by simp)
    exact Five.isPrimitiveRoot_zeta.ne_one (by decide) (congrArg Prod.fst he)
  apply not_isIntegral_scaled_criticalRadius_five
  simpa only [Nat.cast_ofNat] using
    hc.isIntegral_radius (by decide) five_neg_pointE_mem_diskBoundary

theorem five_infinite : (orbit 5 5 R R P).Infinite := by
  intro hf
  have hseg : (0 : ℂ) ∈ segment ℝ P (embed pointE) := by
    simpa [midpoint_eq_smul_add] using midpoint_mem_segment (𝕜 := ℝ) P (embed pointE)
  have hzero := closure_mono (frameEndpoints_subset_orbit (by decide : 5 ≠ 0))
    (five_chord_subset_closure_frameEndpoints (Or.inl rfl) hseg)
  rw [hf.isClosed.closure_eq] at hzero
  have hi := five_critical_coexistence.1
  rw [orbit_eq_of_mem hzero] at hi
  exact hi hf

theorem five_chain : ∀ ε > 0, FrameChain 5 R ε P P Five.zeta := by
  apply (forall_gt_mem_closure_frameEndpoints_iff_forall_pos_frameChain
    five_infinite five_infinite).mp
  intro s hs
  apply closure_mono _ five_neg_pointE_mem_closure_frameEndpoints_zeta
  rintro _ ⟨w, hw, he⟩
  exact ⟨w, hw.mono hs.le, he⟩

/-- A case where the two-word prices do approach the true critical radius. -/
theorem five_threshold : IsGLB (wordPrices 5 Five.zeta 11) R :=
  (wordPrices_iff (by decide)
    (mt (Five.isPrimitiveRoot_zeta.pow_eq_one_iff_dvd 12).mp (by decide)) le_rfl).mpr
      ⟨_, five_chain⟩

theorem five_spin {z : ℂ} (hz : z ^ 2 = Five.zeta) :
    ∀ s > R, HasApproximateSpinReturn 5 s P z :=
  (forall_gt_hasApproximateSpinReturn_iff_forall_pos_frameChain five_infinite).mpr
    (by rw [hz]; exact five_chain)

/-- Centres near the negative chord endpoint transport Penrose crops
to centres near the origin, at any strict enlargement. -/
theorem five_penrose {s ε : ℝ} (hs : R < s) (hε : 0 < ε) :
    ∃ p ∈ sites 5 s Five.zeta, dist P p < ε ∧
      ∃ a ∈ sites 5 s Five.zeta, ‖a‖ < ε ∧ PenroseCropTransport s p a := by
  obtain ⟨p, hp, hd, hi⟩ := near_infinite (Five.isPrimitiveRoot_zeta.ne_one (by decide))
    five_chain hs hε
  obtain ⟨a, ha, hsize, -, hc⟩ := exists_small_penroseCropTransport hs hi hε
  exact ⟨p, hp, hd, a, RotationCentres.orbit_subset (by decide) hp ha, hsize, hc⟩

end RotationCentresChecks

#print axioms TDCSG.Supercritical.SevenOrigin.norm_lt_one
#print axioms TDCSG.CriticalRadius.RotationCentres.orbitRadii_iff
#print axioms TDCSG.CriticalRadius.RotationCentres.infinite_iff_chain
#print axioms TDCSG.CriticalRadius.RotationCentres.wordPrices_iff
#print axioms TDCSG.CriticalRadius.RotationCentres.spin_iff
#print axioms TDCSG.CriticalRadius.RotationCentres.anchored_above
#print axioms TDCSG.CriticalRadius.RotationCentres.separation
#print axioms TDCSG.CriticalRadius.RotationCentres.finite_at_gap
#print axioms TDCSG.CriticalRadius.RotationCentres.seven_sites
#print axioms TDCSG.CriticalRadius.RotationCentres.seven_finite
#print axioms TDCSG.CriticalRadius.RotationCentres.seven_placement
#print axioms TDCSG.CriticalRadius.RotationCentres.mono
#print axioms TDCSG.CriticalRadius.RotationCentres.pow_eq_one
#print axioms TDCSG.CriticalRadius.RotationCentres.pow
#print axioms TDCSG.CriticalRadius.RotationCentres.sites_eq_of_prime
#print axioms TDCSG.CriticalRadius.RotationCentres.orbit_subset
#print axioms TDCSG.CriticalRadius.RotationCentres.mem_field
#print axioms TDCSG.CriticalRadius.RotationCentres.algebraic
#print axioms TDCSG.CriticalRadius.RotationCentres.subset_disks
#print axioms TDCSG.CriticalRadius.RotationCentres.close_pair
#print axioms TDCSG.CriticalRadius.RotationCentres.centre_of_endpoint
#print axioms TDCSG.CriticalRadius.RotationCentres.replay
#print axioms TDCSG.CriticalRadius.RotationCentres.frameShift
#print axioms TDCSG.CriticalRadius.RotationCentres.closure_iff
#print axioms TDCSG.CriticalRadius.RotationCentres.chain_iff
#print axioms TDCSG.CriticalRadius.RotationCentres.near_infinite
#print axioms TDCSG.CriticalRadius.RotationCentres.exists_chain_iff
#print axioms TDCSG.CriticalRadius.RotationCentres.mul_mem_shifts
#print axioms TDCSG.CriticalRadius.RotationCentres.trace_smul_mem
#print axioms TDCSG.CriticalRadius.RotationCentres.generators
#print axioms TDCSG.CriticalRadius.RotationCentres.line_of_pair
#print axioms TDCSG.CriticalRadius.RotationCentres.Anchored.infinite_ball
#print axioms TDCSG.CriticalRadius.RotationCentres.Anchored.supports
#print axioms TDCSG.CriticalRadius.RotationCentres.Anchored.mono
#print axioms TDCSG.CriticalRadius.RotationCentres.anchored_trace
#print axioms TDCSG.CriticalRadius.RotationCentres.anchored_of_pair
#print axioms TDCSG.CriticalRadius.RotationCentres.price_lt
#print axioms TDCSG.CriticalRadius.RotationCentres.anchored_eleven
#print axioms TDCSG.CriticalRadius.RotationCentres.infinite_orbit
#print axioms TDCSG.CriticalRadius.RotationCentres.infinite_iff_close
#print axioms TDCSG.CriticalRadius.RotationCentres.algebraic_wordCost
#print axioms TDCSG.CriticalRadius.RotationCentres.algebraic_wordPrice
#print axioms TDCSG.CriticalRadius.RotationCentres.wordPrices_subset
#print axioms TDCSG.CriticalRadius.RotationCentres.cheaper_orbit
#print axioms TDCSG.CriticalRadius.RotationCentres.pairPrices_subset
#print axioms TDCSG.CriticalRadius.RotationCentres.orbitRadii_subset
#print axioms TDCSG.CriticalRadius.RotationCentres.cheaper_words
#print axioms TDCSG.CriticalRadius.RotationCentres.no_minimum
#print axioms TDCSG.CriticalRadius.RotationCentres.lower_bounds
#print axioms TDCSG.CriticalRadius.RotationCentres.frame_of_local
#print axioms TDCSG.CriticalRadius.RotationCentres.scaled_frame
#print axioms TDCSG.CriticalRadius.RotationCentres.scaled_endpoint
#print axioms TDCSG.CriticalRadius.RotationCentres.scaled_centres
#print axioms TDCSG.CriticalRadius.RotationCentres.scaled_origin
#print axioms TDCSG.CriticalRadius.RotationCentres.Anchored.recenter
#print axioms TDCSG.CriticalRadius.RotationCentres.anchored_limit
#print axioms TDCSG.CriticalRadius.RotationCentres.scaled_anchored
#print axioms TDCSG.CriticalRadius.RotationCentres.seven_copy
#print axioms TDCSG.CriticalRadius.RotationCentres.seven_centres
#print axioms TDCSG.CriticalRadius.RotationCentres.seven_zero
#print axioms TDCSG.CriticalRadius.RotationCentres.seven_upper
#print axioms TDCSG.CriticalRadius.RotationCentres.seven_anchored
#print axioms TDCSG.CriticalRadius.RotationCentres.seven_prices

#print axioms RotationCentresChecks.disk_centres
#print axioms RotationCentresChecks.distinct
#print axioms RotationCentresChecks.three_finite
#print axioms RotationCentresChecks.identity
#print axioms RotationCentresChecks.seven_one_letter
#print axioms RotationCentresChecks.seven_factor
#print axioms RotationCentresChecks.seven_pair
#print axioms RotationCentresChecks.seven_trace
#print axioms RotationCentresChecks.seven_fixed
#print axioms RotationCentresChecks.seven_cheaper
#print axioms RotationCentresChecks.no_golden_seven
#print axioms RotationCentresChecks.seven_prefixes
#print axioms RotationCentresChecks.five_negative
#print axioms RotationCentresChecks.five_infinite
#print axioms RotationCentresChecks.five_chain
#print axioms RotationCentresChecks.five_threshold
#print axioms RotationCentresChecks.five_spin
#print axioms RotationCentresChecks.five_penrose

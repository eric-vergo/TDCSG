/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Continuation.Resolution
import TDCSG.CriticalRadius.QuarticTracks
import TDCSG.Physics.LiftSpan
import TDCSG.Physics.MarkerTilt
import TDCSG.Physics.SingleRepeat
import TDCSG.Smoothing.SquareExtension
import TDCSG.Smoothing.TupleTorus
import TDCSG.Walls.CutDescentLimits
import TDCSG.Walls.CutDescentTen
import TDCSG.Walls.MidpointLens
import TDCSG.Walls.PenroseWindowTransport

/-! # Downstream tests of principal ties and comparisons between experiments -/

set_option autoImplicit false

namespace TDCSG.Checks.Resolution

open TDCSG.Continuation TDCSG.CriticalRadius TDCSG.CriticalRadius.Sturmian
open TDCSG.Continuation.Resolution ExceptionalReading PrincipalFloor OpeningSynthesis
open TDCSG.Physics TDCSG.Walls.FiniteCut TDCSG.Supercritical
open scoped ComplexConjugate

/-- With just indices one and two, a level missing the prime three still passes. -/
theorem short_prefix : Matches 2 1 2 ∧ ¬ Matches 3 1 2 := by
  refine ⟨(matches_iff_primes le_rfl).mpr ⟨by decide, dvd_refl _, ?_⟩, ?_⟩
  · intro p hp hne hle
    exact (hne (le_antisymm hle hp.two_le)).elim
  · exact fun h ↦ Nat.prime_three.not_dvd_one
      (h.primes Nat.prime_three (by decide) le_rfl).1

/-- The first level can be fixed at two. Swapping the family is unnecessary. -/
theorem reversed : Approaches (fun n m ↦ n = 2 ∧ Odd m) := by
  rw [approaches_iff]
  intro B
  exact ⟨2, oddLevel B, by decide, oddLevel_pos B, ⟨rfl,
    Nat.coprime_two_left.mp (Nat.prime_two.coprime_iff_not_dvd.mpr (oddLevel_odd B))⟩,
    Or.inr fun _ hi hi' ↦ ⟨oddLevel_coprime hi hi', Nat.coprime_two_right⟩⟩

/-- A fixed degree bound obstructs approach, even if both presentations can vary. -/
theorem bounded (D : ℕ) :
    ¬ Approaches (fun n m ↦ n.totient ≤ D ∧ m.totient ≤ D) := by
  intro h
  obtain ⟨n, m, ⟨⟨hn, hm⟩, hg⟩, _⟩ := h.unbounded D 1 zero_lt_one
  exact hg.not_ge (max_le hn hm)

/-- Two is already a forbidden common count, though the second count is prime to five. -/
theorem two_excluded {k : ℕ} {a : ℝ} (ha : a ∈ Set.Ioo threshold 1) :
    ¬ Approaches (DiskPair 2 2 1 1 k a) :=
  mt (common_iff zero_lt_one zero_lt_one ha).mp (by decide)

/-- The second count can be four at degree ratio three over two. -/
theorem four_allowed (k : ℕ) :
    Approaches (DiskPair 15 4 2 3 k (9 / 10)) :=
  (disk_iff (by decide) (by decide) ⟨bounds.2.trans (by norm_num), by norm_num⟩).mpr
    ⟨by decide, 2, rfl⟩

/-- The second count cannot be three, even without any further coincidences. -/
theorem three_excluded :
    ¬ Approaches (DiskPair 1 3 2 3 0 (9 / 10)) := by
  intro h
  obtain ⟨_, j, hj⟩ :=
    (disk_iff (by decide) (by decide) ⟨bounds.2.trans (by norm_num), by norm_num⟩).mp h
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hj.dvd)

/-- The diagonal loss for a power of two still allows the full prescribed count. -/
theorem power_of_two_level (j : ℕ) :
    ∃ u v : ℕ, 1 < u ∧ 1 < v ∧ u.lcm v = 2 * 2 ^ j ∧
      SpellingReduction.multiplicity u v = 2 ^ j :=
  realize_of_cofactor (by positivity) (by decide : 1 < 2) (dvd_refl _)

/-- The early algebraic irrational tie is distinct from all the later ones. -/
theorem equal_degree (k D : ℕ) {a : ℝ} (ha : a ∈ Set.Ioo threshold 1) :
    ∃ n m : ℕ, DiskPair 1 1 1 1 k a n m ∧ D < n.totient ∧ n.totient = m.totient ∧
      ∃ x ∈ Set.Ioo threshold a, collision n m x ∧ IsAlgebraic ℚ x ∧ Irrational x := by
  have h : Approaches (DiskPair 1 1 1 1 k a) :=
    (common_iff zero_lt_one zero_lt_one ha).mpr rfl
  obtain ⟨n, m, ⟨hp, hg⟩, x, hx, hc⟩ := h.unbounded D (a - threshold) (sub_pos.mpr ha.1)
  have he := hp.1
  rw [finrank_cyclotomicField_of_ne_zero hc.1.ne',
    finrank_cyclotomicField_of_ne_zero hc.2.1.ne', one_mul, one_mul] at he
  rw [← he, max_self] at hg
  rw [add_sub_cancel] at hx
  exact ⟨n, m, hp, hg, he, x, hx, hc, hc.algebraic⟩

/-- Above criticality almost every point of each infinite orbit, in the sense of finite
complement, is a valid anchor. Their limit set is the one for all infinite seeds. -/
theorem anchor_limits {r : ℝ} {x : ℂ} (hr : criticalRadius 5 < r)
    (hx : (orbit 5 5 r r x).Infinite) :
    let A := {a | PenroseCropTransport r x a}
    (orbit 5 5 r r x \ A).Finite ∧ derivedSet A = derivedSet {a | seedThreshold 5 a ≤ r} := by
  intro A
  obtain ⟨y, hy, hi, hf⟩ := cofinite_strict hr hx
  have hsub : A ⊆ orbit 5 5 r r x := fun _ h ↦ h.mem_orbit
  have hfin : (orbit 5 5 r r x \ A).Finite := by
    refine hf.subset fun a ha ↦ ⟨ha.1, fun h ↦ ha.2 ?_⟩
    exact penroseCropTransport_iff.mpr ⟨ha.1, (infinite_strictOrbit_five_iff hr).mp
      (by rw [strictOrbit_eq_of_mem h]; exact hi)⟩
  refine ⟨hfin, ?_⟩
  rw [seed_limits hr, ← common_limits hr hx]
  apply Set.Subset.antisymm (derivedSet_mono _ _ hsub)
  rw [← Set.sdiff_union_of_subset hsub, derivedSet_union]
  exact Set.union_subset (fun _ h ↦ (Set.Infinite.of_accPt h hfin).elim) (fun _ h ↦ h)

/-- An even mask reached at seven blocks that is impossible at eight individual turns. -/
theorem cost_units :
    let S : Finset LiftSpan.Square.Site := {0, 1}
    (∃ w, LiftSpan.Square.run w = LiftSpan.Square.cycle ∧ w.length = 7 ∧
      LiftSpan.Square.register.relativeSign w (LiftSpan.Square.route 0) S) ∧
    ¬ ∃ w, LiftSpan.Square.Letters w ∧ LiftSpan.Square.run w = LiftSpan.Square.cycle ∧
      w.length = 8 ∧ LiftSpan.Square.register.relativeSign w (LiftSpan.Square.route 0) S :=
  ⟨(LiftSpan.Square.optimal _).mpr (by decide), mt (LiftSpan.Square.letter_iff _).mp (by decide)⟩

open MarkerRate MarkerTilt

universe u

/-- The two-mode improvement is admissible in the full joint-decoder infimum.
The upper bound is strict at every positive error of the more likely route's ray test. -/
theorem strict_rate {Z : Type u} [Fintype Z] [DecidableEq Z] (a : Bool → ℂ)
    (ha : ∑ r, a r * conj (a r) = 1) (v : Bool → Z → ℂ)
    (hv : ∀ r, ∑ z, conj (v r z) * v r z = 1) :
    let q := pMin a * MarkerRate.overlap v ^ 2
    0 < q → q / 14400 ≤ sInf (errors a v) ∧ sInf (errors a v) < loss q := by
  intro q hq
  have hq' : q < 1 := by
    have hp : pMin a < 1 := by
      have h := prob_sum a ha
      unfold pMin
      rcases le_total (‖a false‖ ^ 2) (‖a true‖ ^ 2) with h' | h'
      · rw [min_eq_left h']
        linarith
      rw [min_eq_right h']
      linarith
    exact (mul_le_of_le_one_right (pMin_nonneg a) (overlap_sq_le v hv)).trans_lt hp
  obtain ⟨t, ht⟩ : ∃ t : Bool, ‖a (!t)‖ ^ 2 = pMin a := by
    rcases le_total (‖a false‖ ^ 2) (‖a true‖ ^ 2) with h | h
    · exact ⟨true, (min_eq_left h).symm⟩
    · exact ⟨false, (min_eq_right h).symm⟩
  have hm := (miss_other (v t) t v).trans (cross_prob t v)
  have hh := miss_hit (v t) (hv t) t v hv
  rw [prob, hv, norm_one, one_pow, sub_self] at hh
  have he : guessError a v (ray (v t)) (guess t) = q := by
    unfold q
    rw [← ht, guessError]
    cases t <;> simp_all only [Fintype.sum_bool, Bool.not_true, Bool.not_false, mul_zero,
      add_zero, zero_add]
  have h := both_improve (ray_frame (v t) (hv t)) (guess t) a ha v hv
  dsimp only at h
  rw [he] at h
  obtain ⟨b, c, hi, hu⟩ := h hq hq'
  refine ⟨(MarkerRate.bounds a ha v hv).1, lt_of_le_of_lt (csInf_le ?_ ?_) hu⟩
  · refine ⟨q / 14400, ?_⟩
    rintro _ ⟨A, hA, D, _, d, hd, rfl⟩
    exact MarkerRate.lower a ha v hv A hA d hd
  exact ⟨_, hi, _, inferInstance, _, guess_complete (ray_frame (v t) (hv t)) _, rfl⟩

#print axioms Matches.mono
#print axioms Matches.parity
#print axioms Matches.primes
#print axioms mismatch_cost
#print axioms matches_of_collision
#print axioms Matches.cost_le
#print axioms Matches.crossing
#print axioms matches_iff_primes
#print axioms gap_le
#print axioms matches_of_close
#print axioms crossing_cutoff
#print axioms approaches_iff
#print axioms approaches_iff_primes
#print axioms Approaches.unbounded
#print axioms realize_of_cofactor
#print axioms DiskPair.counts
#print axioms disk_iff
#print axioms common_iff

#print axioms short_prefix
#print axioms reversed
#print axioms bounded
#print axioms two_excluded
#print axioms four_allowed
#print axioms three_excluded
#print axioms power_of_two_level
#print axioms equal_degree
#print axioms anchor_limits
#print axioms cost_units
#print axioms strict_rate

#print axioms PrincipalFloor.sharp
#print axioms DegreeBalance.unbounded_ratio
#print axioms SpellingReduction.ncard_residues
#print axioms goldenTwoRims_iff
#print axioms QuarticTracks.mixed
#print axioms QuarticTracks.endpoint_iff
#print axioms QuarticTracks.seven_of_rank
#print axioms SingleRepeat.all_gaps_iff
#print axioms SingleRepeat.separates_weights_iff
#print axioms SingleRepeat.curve_x_iff_split
#print axioms MarkerRate.zero_iff
#print axioms MarkerTilt.singleMode_optimal
#print axioms MarkerTilt.both_improve
#print axioms Smoothing.SquareExtension.exchange_histogram
#print axioms Smoothing.SquareExtension.no_multiplicative_section
#print axioms LiftSpan.Square.cover_iff
#print axioms LiftSpan.Square.letter_iff
#print axioms Smoothing.closure_range_iterate_twist
#print axioms Smoothing.denseRange_forwardWord_of_left_no_relation
#print axioms isLeast_cyclotomicWindow_all
#print axioms PenroseCropTransport.corner_prices
#print axioms exists_anchor_iff
#print axioms two_tests
#print axioms common_limits
#print axioms seed_limits
#print axioms fifty_two_le_of_certified_ten

end TDCSG.Checks.Resolution

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

open Set Polynomial

namespace TDCSG.SampleReview

section Factors

open Physics Tiling.Distance Tiling.FactorLeak
open CriticalRadius Suspension
open Tiling.FactorLeak.Puncture (taps row column)

private def start (p : Bool × Bool) : ℕ := 2 * p.1.toNat + p.2.toNat

private theorem alpha_bounds : (618 / 1000 : ℝ) < Suspension.alpha ∧
    Suspension.alpha < 619 / 1000 := by
  rw [Suspension.alpha_eq_sub_one]
  constructor <;> nlinarith [Real.one_lt_goldenRatio, Real.goldenRatio_sq]

private theorem zero_floor (n : ℕ) (hn : n < 12) :
    ⌊(n : ℝ) * Suspension.alpha⌋ = ((618 * n) / 1000 : ℕ) := by
  let m := (618 * n) / 1000
  have hb := (by decide : ∀ i : Fin 12,
    (618 * i.val / 1000) * 1000 ≤ 618 * i.val ∧
      619 * i.val < (618 * i.val / 1000 + 1) * 1000) ⟨n, hn⟩
  have h₁ : (m : ℝ) * 1000 ≤ 618 * n := by exact_mod_cast hb.1
  have h₂ : 619 * (n : ℝ) < ((m : ℝ) + 1) * 1000 := by exact_mod_cast hb.2
  change ⌊(n : ℝ) * Suspension.alpha⌋ = (m : ℤ)
  rw [Int.floor_eq_iff, Int.cast_natCast]
  constructor
  · linarith [mul_le_mul_of_nonneg_left alpha_bounds.1.le (Nat.cast_nonneg (α := ℝ) n)]
  · linarith [mul_le_mul_of_nonneg_left alpha_bounds.2.le (Nat.cast_nonneg (α := ℝ) n)]

theorem zero_orbit_valid :
    WordValid 5 (criticalRadius 5) (fiveChord.path (fiveChord.phase 0) 11)
      (fiveChord.point (fiveChord.phase 0)) (fiveChord.point (fiveChord.phase 0)) :=
  Fibonacci.path_valid (by norm_num) 11

/-- All four rows occur on the same fivefold path, starting at returns zero through three. -/
theorem zero_orbit_row (p : Bool × Bool) (k : Fin 4) :
    Fibonacci.record 0 (start p + taps k) = row p k := by
  have hb := (by decide : ∀ p k, start p + taps k + 1 < 12) p k
  rw [Bool.eq_iff_iff, Fibonacci.record_eq (by norm_num : (0 : ℝ) ∈ Ico 0 1),
    Fibonacci.lower, Int.cast_natCast, zero_add, zero_add, ← Nat.cast_add_one,
    zero_floor _ hb, zero_floor _ (by omega)]
  exact (by decide : ∀ p k,
    (((618 * (start p + taps k + 1)) / 1000 : ℕ) : ℤ) -
      ((618 * (start p + taps k)) / 1000 : ℕ) = 1 ↔ row p k = true) p k

/-- The unchanged encoder can use only the one zero-intercept record. -/
theorem zero_orbit_support (i : Bool) (w : Fin 4 → Bool) (hw : column i w ≠ 0) :
    ∃ s < 4, ∀ k, w k = Fibonacci.record 0 (s + taps k) := by
  contrapose! hw
  unfold column
  apply Finset.sum_eq_zero
  intro p _
  apply ite_eq_right
  intro hp
  obtain ⟨k, hk⟩ := hw (start p) ((by decide : ∀ p, start p < 4) p)
  exact hk ((congrFun hp k).symm.trans (zero_orbit_row p k).symm)

/-- Puncturing supplies at least one row forbidden on a consecutive factor. -/
theorem zero_row_not_contiguous : ¬ Mechanical Suspension.alpha (fun _ : Fin 4 ↦ false) := by
  rintro ⟨x, hx⟩
  have h₀ := hx 0
  have h₁ := hx 1
  simp [CriticalRadius.Sturmian.bit] at h₀ h₁
  have ha := alpha_bounds
  have h₀' := Int.floor_mono (show x + Suspension.alpha ≤ x + 1 by linarith [ha.2])
  have h₁' := Int.floor_mono (show x + 2 * Suspension.alpha ≤ x + Suspension.alpha + 1 by
    linarith [ha.2])
  have h₂ := Int.floor_mono (show x + 1 ≤ x + 2 * Suspension.alpha by linarith [ha.1])
  rw [Int.floor_add_one] at h₀' h₁' h₂
  omega

theorem zero_orbit_erasure :
    distance column = 2 ∧ (∀ k : Fin 4, Recoverable column {k}) ∧
      ¬ Recoverable column {0, 1} :=
  ⟨Puncture.distance_eq, Puncture.recoverable, Puncture.not_recoverable_pair⟩

end Factors

section Crossing

open Tensor Tensor.CrossingPower
open Tensor.Laminar (Recovery)
open Tensor.Laminar.CrossingExample (reading)

private def word : Word 3 := ![true, false, false]

open Classical in
theorem three_copies_bundled :
    (flatten (bundle (term word)) (Laminar.CrossingExample.cut false)).rank = 4 ∧
      (flatten (bundle (term word)) (Laminar.CrossingExample.cut true)).rank = 16 ∧
      reading (term word) (mask word) = 1 := by
  have h₀ : mismatches word (fun _ ↦ false) = 1 := by decide
  have h₁ : mismatches word (fun _ ↦ true) = 2 := by decide
  have h₂ : mismatches word word = 0 := by decide
  rw [rank_bundle, rank_bundle]
  change reading (term word) (mask (fun _ ↦ false)) = 4 ∧
    reading (term word) (mask (fun _ ↦ true)) = 16 ∧ reading (term word) (mask word) = 1
  simp [term_rank, h₀, h₁, h₂]

/-- The same threshold separates actual plane cuts and independent masks at three copies. -/
theorem three_copies_plane :
    ∃ z : Site → ℂ,
      (∀ ρ : ℝ, Recovery (target 3) term
        (fun c ↦ above (replicateSites 3 z) (OrbitCrossing.axis c) (OrbitCrossing.offset c))
          ρ ↔ ρ ≤ 1 / 2) ∧
      (∀ ρ : ℝ, Recovery (target 3) term (@mask 3) ρ ↔ ρ ≤ 1 / 8) ∧
      ¬ ∃ t s, above (replicateSites 3 z) t s = mask word := by
  obtain ⟨a, b, H, _, _⟩ := OrbitCrossing.five_dense_realization
  refine ⟨OrbitCrossing.sample 5 a b, ?_, ?_, ?_⟩
  · intro ρ
    simpa only [H.tensor_eq, target, show 3 % 2 ≠ 0 by decide, ite_false] using
      plane_recovery_iff H 3 ρ
  · intro ρ
    rw [independent_recovery_iff]
    norm_num
  · rw [mask_plane_iff H]
    rintro ⟨c, hc⟩
    have h₀ := congrFun hc 0
    have h₁ := congrFun hc 1
    change true = c at h₀
    change false = c at h₁
    exact (by decide : true ≠ false) (h₀.trans h₁.symm)

end Crossing

section Phase

open Continuation.Mahler.Poles.Stride
open Continuation.Mahler.Poles.Stride.Phase

private def menu : Finset (ℕ × ℕ) := {(1, 5), (6, 5)}
private def badMenu : Finset (ℕ × ℕ) := {(0, 2)}

theorem repeated_phase_card : (indices 5 menu).card = 1 ∧ (detected true 5 menu).card = 2 :=
  by decide

private theorem good_menu : ∀ s ∈ menu, 0 < s.2 ∧ Good 2 (s.2 / Nat.gcd 5 s.2) := by
  intro s hs
  have he : s = (1, 5) ∨ s = (6, 5) := by simpa [menu] using hs
  rcases he with rfl | rfl <;>
    exact ⟨by decide, fun q hq hd ↦ False.elim (hq.not_dvd_one hd)⟩

/-- Two congruent rows still determine all head totals for real inputs through degree three. -/
theorem repeated_phase_real_degree_three (p : ℂ[X]) (hr : Allowed true p)
    (hp : p.coeff 0 = 0) (hD : p.natDegree ≤ 3) :
    Cancels 32 p ↔ Phase.Tests 2 5 3 menu p :=
  cancels_iff_tests (a := 2) (h := 5) (M := menu)
    (by decide) (by decide) good_menu (by decide) hr hp hD

/-- The first invisible degree doubles for this menu when coefficients must be real. -/
theorem repeated_phase_blind (realOnly : Bool) :
    ∃ p : ℂ[X], Allowed realOnly p ∧ (∀ n, IsIntegral ℤ (p.coeff n)) ∧
      p.coeff 0 = 0 ∧ p.natDegree = (if realOnly then 4 else 2) ∧
      ¬ Cancels 32 p ∧ ∀ s ∈ menu, ∀ j : ℤ, sample 32 p (s.1 + ↑s.2 * j) = 0 := by
  have hc : 2 ^ (detected realOnly 5 menu).card = (if realOnly then 4 else 2) := by
    cases realOnly <;> decide
  rw [← hc]
  exact Phase.blind (by decide) (by decide) (by cases realOnly <;> decide)

/-- Full phase coverage cannot repair a collision of the within-phase nodes. -/
theorem bad_stride_all_phases :
    (indices 1 badMenu).card = 1 ∧ ∃ p : ℂ[X], p.coeff 0 = 0 ∧ p.natDegree ≤ 3 ∧
      ¬ Cancels 4 p ∧ Phase.Tests 4 1 3 badMenu p := by
  have hbad : ¬ Good 4 2 := fun h ↦ h 2 (by decide) (by decide) ⟨2, rfl⟩
  obtain ⟨p, hp, hd, hc, hz⟩ :=
    Continuation.Mahler.Poles.Stride.blind (by decide) hbad 0
  refine ⟨by decide, p.map (algebraMap ℚ ℂ), by simp [coeff_map, hp], ?_, ?_, ?_⟩
  · rw [natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
    omega
  · rw [cancels_rat_iff (by decide), hc]
    decide
  · rw [tests_rat_iff (by decide) (by decide)]
    intro s hs j _
    have he : s = (0, 2) := by simpa [badMenu] using hs
    subst s
    simpa using hz (j : ℤ)

end Phase

end TDCSG.SampleReview

#print axioms TDCSG.Physics.Fibonacci.path_valid
#print axioms TDCSG.Tiling.FactorLeak.weights_zero
#print axioms TDCSG.Tiling.FactorLeak.exists_bad_erasure
#print axioms TDCSG.Tiling.FactorLeak.record_distance
#print axioms TDCSG.Tiling.FactorLeak.hull_distance
#print axioms TDCSG.Tiling.FactorLeak.record_sample_distance_le_two
#print axioms TDCSG.Tiling.FactorLeak.Puncture.distance_eq
#print axioms TDCSG.Tensor.CrossingPower.coefficients_eq_one
#print axioms TDCSG.Tensor.CrossingPower.rank_bundle
#print axioms TDCSG.Tensor.CrossingPower.mask_plane_iff
#print axioms TDCSG.Tensor.CrossingPower.repeated_raw_iff
#print axioms TDCSG.Tensor.CrossingPower.independent_raw_iff
#print axioms TDCSG.Tensor.CrossingPower.plane_recovery_iff
#print axioms TDCSG.Continuation.Mahler.Poles.Stride.Phase.tests_iff_dvd
#print axioms TDCSG.Continuation.Mahler.Poles.Stride.Phase.total_eq_of_samples
#print axioms TDCSG.Continuation.Mahler.Poles.Stride.Phase.integral_iff
#print axioms TDCSG.Continuation.Mahler.Poles.Stride.Phase.blind
#print axioms TDCSG.SampleReview.zero_orbit_valid
#print axioms TDCSG.SampleReview.zero_orbit_row
#print axioms TDCSG.SampleReview.zero_orbit_support
#print axioms TDCSG.SampleReview.zero_row_not_contiguous
#print axioms TDCSG.SampleReview.zero_orbit_erasure
#print axioms TDCSG.SampleReview.three_copies_bundled
#print axioms TDCSG.SampleReview.three_copies_plane
#print axioms TDCSG.SampleReview.repeated_phase_real_degree_three
#print axioms TDCSG.SampleReview.repeated_phase_blind
#print axioms TDCSG.SampleReview.bad_stride_all_phases

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.CriticalRadius.QuarticTracks

/-!
# Checks on mixed and chronological placement infima

Run `lake env lean scripts/critical-radius/QuarticTracks.lean`.
-/

open Set TDCSG TDCSG.Supercritical TDCSG.CriticalRadius TDCSG.CriticalRadius.Sturmian
open TDCSG.Suspension TDCSG.Physics.SpinMask TDCSG.Walls.MixedSpelling
open SpellingReduction (Feasible BoundedSize)

namespace QuarticTracksChecks

/-- An explicit irrational field slope, including at orders with no golden record. -/
noncomputable def slope (N : ℕ) := Int.fract (2 * (Letter.factor N .a).re)

theorem slope_spec {N : ℕ} (h : 2 < N.totient) :
    Irrational (slope N) ∧ slope N ∈ Ioo (0 : ℝ) 1 ∧ (slope N : ℂ) ∈ cyclotomicField N := by
  have hi := irrational_two_mul_re_factor h
  have hir : Irrational (slope N) := hi.sub_intCast _
  refine ⟨hir, ⟨lt_of_le_of_ne (Int.fract_nonneg _) hir.ne_zero.symm, Int.fract_lt_one _⟩, ?_⟩
  have hq : Letter.factor N .a ∈ cyclotomicField N :=
    IntermediateField.subset_adjoin _ _ (mem_singleton _)
  rw [slope, Int.fract, Complex.ofReal_sub, Complex.ofReal_intCast, ← Complex.add_conj,
    ← Complex.inv_eq_conj (Letter.norm_factor N .a)]
  exact sub_mem (add_mem hq (inv_mem hq)) (intCast_mem _ _)

theorem seven_mixed {m n : ℕ}
    (h : (m, n) ∈ ({(3, 4), (3, 12), (4, 6), (4, 8), (4, 12), (5, 10), (6, 12)} :
      Finset (ℕ × ℕ))) :
    IsGLB {r : ℝ | Feasible m n (slope (m.lcm n)) univ r} (firstRadius m n) := by
  have hd : Admissible m n ∧ (m.lcm n).totient = 4 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold Admissible <;> decide
  obtain ⟨hi, hp, hk⟩ := slope_spec (N := m.lcm n) (by rw [hd.2]; decide)
  exact QuarticTracks.mixed hd.1 hd.2 hi hp hk

theorem four_equal {n : ℕ} (hn : n ∈ ({5, 8, 10, 12} : Finset ℕ)) :
    let A := {r : ℝ | ∃ w, ∀ x, ∃ z, Tracks n r w (bit (slope n) x) z}
    A.Nonempty ∧ sInf A = criticalRadius n ∧ IsAlgebraic ℚ (sInf A) := by
  have h : 2 < n.totient := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨hi, hp, hk⟩ := slope_spec h
  exact QuarticTracks.algebraic hn hi hp hk

-- A single pair works for all phases with positive uniform clearance.
theorem golden_margin {p : ℂ} {r s : ℝ} (hp : (orbit 5 10 r r p).Infinite) (hs : r < s) :
    ∃ t < s, ∃ (d : ℂ) (w : Bool → Word), d ≠ 0 ∧
      (∀ x, MixedTracks 5 10 t w (bit alpha x) (fun i ↦ p + site d alpha x i)) ∧
      ∀ x i b, Active 5 10 t (w b) (p + site d alpha x i) := by
  obtain ⟨t, hl, hu⟩ := exists_between hs
  exact ⟨t, hu, QuarticTracks.above (by decide) (by decide) hp alpha_irrational
    alpha_mem_Ioo ((alpha_mem_iff (by decide)).mpr (by decide)) hl⟩

theorem half_golden :
    IsGLB {r : ℝ | Feasible 10 5 (alpha / 2) univ r} (firstRadius 10 5) := by
  refine QuarticTracks.mixed (by unfold Admissible; decide) (by decide) ?_ ?_ ?_
  · simpa using alpha_irrational.div_natCast (show (2 : ℕ) ≠ 0 by decide)
  · exact ⟨by linarith [alpha_mem_Ioo.1], by linarith [alpha_mem_Ioo.2]⟩
  · push_cast
    exact div_mem ((alpha_mem_iff (by decide)).mpr (by decide)) (by norm_num)

theorem golden_endpoint :
    Feasible 5 5 alpha univ (criticalRadius 5) ↔ ∃ H, BoundedSize 5 5 alpha univ H := by
  rw [← firstRadius_eq_criticalRadius]
  exact QuarticTracks.endpoint_iff (by unfold Admissible; decide) (by decide)
    alpha_irrational alpha_mem_Ioo ((alpha_mem_iff (by decide)).mpr (by decide))

theorem below {s : ℝ} (hs : s < firstRadius 4 8) :
    ¬ Feasible 4 8 (slope 8) univ s := by
  obtain ⟨hi, hp, _⟩ := slope_spec (N := 8) (by decide)
  exact fun h ↦ hs.not_ge (QuarticTracks.first_le (by unfold Admissible; decide) hi hp h)

theorem excluded (r : ℝ) : ¬ Feasible 3 4 alpha univ r := by
  rintro ⟨w, _, x, z, hz⟩
  have h := (mixedTracks_iff (by decide : 1 < 3) (by decide : 1 < 4)
    alpha_irrational alpha_mem_Ioo.1 alpha_mem_Ioo.2 x).mp ⟨r, w, z, hz⟩
  exact (by decide : ¬5 ∣ Nat.lcm 3 4) ((alpha_mem_iff (by decide)).mp h)

-- The rank inequality is strict. Four of six rational dimensions can fall short.
theorem rank_four {V : Submodule ℚ ℂ} {a : ℝ} (hv : Module.finrank ℚ V = 4)
    (hu : Module.finrank ℚ ↥(V ⊔ V.map (QuarticTracks.scale a)) = 6) :
    ¬ QuarticTracks.RankTest a V := by
  unfold QuarticTracks.RankTest
  omega

#print axioms QuarticTracks.RankTest.triple
#print axioms QuarticTracks.small_pair_of_triple
#print axioms QuarticTracks.small_pair
#print axioms QuarticTracks.rankTest_of_degree
#print axioms QuarticTracks.line_rank
#print axioms QuarticTracks.rankTest_of_line
#print axioms QuarticTracks.outside
#print axioms QuarticTracks.rankTest_quartic
#print axioms QuarticTracks.mem_of_bounded_steps
#print axioms QuarticTracks.shifts_size
#print axioms QuarticTracks.shifts_le
#print axioms QuarticTracks.exists_shift
#print axioms QuarticTracks.translate_span
#print axioms QuarticTracks.words_of_triple
#print axioms QuarticTracks.tracks_of_triple
#print axioms QuarticTracks.above
#print axioms QuarticTracks.first_le
#print axioms QuarticTracks.mixed
#print axioms QuarticTracks.endpoint_iff
#print axioms QuarticTracks.equal_of_triple
#print axioms QuarticTracks.equal_of_line
#print axioms QuarticTracks.equal
#print axioms QuarticTracks.algebraic
#print axioms QuarticTracks.seven_of_rank
#print axioms slope_spec
#print axioms seven_mixed
#print axioms four_equal
#print axioms golden_margin
#print axioms half_golden
#print axioms golden_endpoint
#print axioms below
#print axioms excluded
#print axioms rank_four

end QuarticTracksChecks

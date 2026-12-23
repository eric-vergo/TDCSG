/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Independent controls for erasure, orbit cuts and arithmetic sampling -/

namespace SupportMenuReview

section Erasures

open TDCSG.Tiling.Distance TDCSG.Tiling.Parity TDCSG.Physics.Code

/-- Every diagonal matrix unit passes, although one off-diagonal unit rules out recovery. -/
theorem diagonal_passes (j : Site) :
    (∀ e, Scalar (unitGram column (opposite j) e e)) ∧
    ¬ Scalar (unitGram column (opposite j) (copies j false) (copies j true)) ∧
    ¬ Recoverable column (opposite j) := by
  have hbad : ¬ Scalar (unitGram column (opposite j) (copies j false) (copies j true)) := by
    rintro ⟨c, hc⟩
    simpa [lost_cross] using hc false true
  refine ⟨fun e ↦ ?_, hbad, fun h ↦ hbad (detects_iff.mp h.detects _ _)⟩
  have disjoint (a b : Bool) (hab : a ≠ b) :
      unitGram column (opposite j) e e a b = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    unfold branch
    by_cases ha : column a ((TDCSG.Tiling.Distance.split (opposite j)).symm (e, r)) = 0
    · simp [ha]
    obtain ⟨p, hp⟩ := exists_row _ _ ha
    rw [← hp, column_word] at ha
    have hpa : p.1 = a := by
      by_contra hn
      simp [ket, hn] at ha
    rw [← hp, column_word, column_word]
    simp [ket, hpa, hab]
  refine ⟨unitGram column (opposite j) e e false false, fun a b ↦ ?_⟩
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl]
    cases a
    · rfl
    · exact (lost_equal j e e).symm
  rw [ite_eq_right h]
  exact disjoint a b h

/-- The zero columns detect every operator. The decoder normalization still fails. -/
theorem normalization_matters (s : Finset Site) :
    Detects (0 : Bool → (Site → Bool) → ℂ) s ∧
    ¬ Recoverable (0 : Bool → (Site → Bool) → ℂ) s := by
  refine ⟨detects_iff.mpr fun e f ↦ ⟨0, fun i j ↦ by simp [unitGram, overlap, branch]⟩, ?_⟩
  rintro ⟨B, _, D, hD⟩
  have h := hD.2 false false false false
  have he : env D (branch (0 : Bool → (Site → Bool) → ℂ) s) false false = 0 := by
    ext t
    change (D 0).snd (false, t.2) = 0
    simp
  simp [he] at h

/-- The binary dimensions coincide on every family, independently of a code. -/
theorem binary_dimensions {S : Type} [Fintype S] [DecidableEq S] (F : Finset (Finset S)) :
    dsDim {x : S → Bool | occupied x ∈ F} = F.vcDim := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    exact (Finset.mem_filter.mp hs).2.shatters.card_le_vcDim
  apply Finset.sup_le
  intro s hs
  apply Finset.le_sup (f := Finset.card)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.univ, Set.univ_nonempty, ?_, ?_⟩
  · intro p _
    let t := s.filter fun k ↦ ∃ h : k ∈ s, p ⟨k, h⟩ = true
    obtain ⟨u, hu, he⟩ := Finset.mem_shatterer.mp hs (show t ⊆ s from Finset.filter_subset _ _)
    let x := fun k ↦ decide (k ∈ u)
    have hx : occupied x = u := by ext k; simp [mem_occupied, x]
    refine ⟨x, show occupied x ∈ F by rwa [hx], fun k ↦ ?_⟩
    have hk := Finset.ext_iff.mp he k.val
    apply Bool.eq_iff_iff.mpr
    simpa [t, k.property, x] using hk
  · intro p _ k
    exact ⟨Function.update p k (!p k), Set.mem_univ _, by simp,
      fun _ hn ↦ Function.update_of_ne hn _ _⟩

theorem strict_dimension_bound :
    distance column < dsDim {x : Site → Bool | occupied x ∈ family} := by
  rw [distance_eq, binary_dimensions, vcDim]
  decide

#print axioms detects_iff
#print axioms IsCode.recoverable_iff
#print axioms IsCode.exists_pseudocube
#print axioms IsCode.exists_bad
#print axioms IsCode.distance_pos
#print axioms IsCode.distance_le_dsDim
#print axioms IsCode.distance_le_vcDim
#print axioms isCode
#print axioms lost_cross
#print axioms recoverable_iff
#print axioms vcDim
#print axioms distance_eq
#print axioms diagonal_passes
#print axioms normalization_matters
#print axioms binary_dimensions
#print axioms strict_dimension_bound

end Erasures

section Cuts

open TDCSG TDCSG.Tensor TDCSG.Tensor.Laminar TDCSG.Tensor.OrbitCrossing

/-- At each positive radius the same exact sum fails on two crossing cuts and
succeeds for every height along any one chosen direction. -/
theorem crossing_and_parallel (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (hr : 0 < r) :
    ∃ b ∈ Set.Ioo (r / 2) r,
      let z := sample n (r / 2) b
      ∀ R ∈ ({strict n r, closed n r} : Set (Setoid ℂ)), Function.Injective z ∧
        ¬ Recovery (bits R z) CrossingExample.term (fun c ↦ above z (axis c) (offset c)) 1 ∧
        ∀ θ, Recovery (bits R z) CrossingExample.term (above z θ) 1 := by
  obtain ⟨b, hb, hs, hc⟩ := exists_realization hn (half_pos hr) (half_lt_self hr)
    (half_pos hr).le le_rfl (half_lt_self hr)
  refine ⟨b, hb, ?_⟩
  intro z R hR
  have H : Realization R z axis offset := by
    rcases hR with rfl | rfl
    · exact hs
    · exact hc
  refine ⟨H.injective, H.failure.2.2, fun θ ↦ ?_⟩
  have he : mass (bits R z - ∑ c, CrossingExample.term c) ≤ (0 : ℝ) ^ 2 * mass (bits R z) := by
    rw [H.failure.1, sub_self]
    simp [mass]
  simpa using parallel_recovery H CrossingExample.term θ id he

/-- At order four an equal second radius keeps both cuts but merges the rows. -/
theorem coincident_radii (a r : ℝ) (ha : 0 < a) (har : a < r) :
    (∀ c, above (sample 4 a a) (axis c) (offset c) = CrossingExample.cut c) ∧
    ¬ Realization (strict 4 r) (sample 4 a a) axis offset := by
  refine ⟨cuts_sample (by decide) ha ha, fun H ↦ ?_⟩
  have he : rotation 4 leftCenter (sample 4 a a (false, false)) = sample 4 a a (true, false) := by
    simp only [TDCSG.rotation, sample, add_sub_cancel_left, ite_self]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    norm_num [angle, baseAngle]
    ring_nf
  have hm : sample 4 a a (false, false) ∈ Metric.ball leftCenter r := by
    simpa [Metric.mem_ball, sample_dist_left, abs_of_pos ha]
  have h := CriticalRadius.rotation_mem_strictOrbit_of_mem_ball (n := 4) (by simp) hm
  rw [he] at h
  exact Bool.false_ne_true ((H.classes (false, false) (true, false)).mp h)

#print axioms crossing_and_parallel
#print axioms coincident_radii
#print axioms Realization.recovery_iff
#print axioms five_dense_realization

end Cuts

section Samples

open Polynomial TDCSG.Continuation.Mahler TDCSG.Continuation.Mahler.Poles
open TDCSG.Continuation.Mahler.Poles.Stride

/-- Two distinct phases in the same rational conjugacy class. -/
def fifths : Finset (ℕ × ℕ) := {(1, 5), (2, 5)}

theorem good_one (a : ℕ) : Good a 1 :=
  fun _ hq hd ↦ (hq.not_dvd_one hd).elim

/-- The first undetectable degree for this base-32 menu is sixteen. -/
theorem rational_cutoff (D : ℕ) :
    D < 16 ↔ ∀ p : ℚ[X], p.coeff 0 = 0 → p.natDegree ≤ D →
      (chainTest 32 p = true ↔ MenuTests 2 5 D fifths p) := by
  have hd : ∀ s ∈ fifths, 0 < s.2 ∧ Good 2 (s.2 / Nat.gcd 5 s.2) := by
    simp [fifths, good_one]
  have hc : coverage 5 fifths = 4 := by decide
  have h := coverage_iff (D := D) (by decide : 2 ≤ 2) (by decide : 0 < 5) hd
  rw [hc, or_iff_right (by decide : ¬ 5 ≤ 4)] at h
  exact h

/-- Complex amplitudes supported at degrees one, two and four evade both entire
rows. The unsampled mode zero proves that the combination is not identically zero. -/
theorem complex_failure :
    ∃ f : ℤ → ℂ, f 0 ≠ 0 ∧ (∀ s ∈ fifths, ∀ j : ℤ, f (s.1 + ↑s.2 * j) = 0) ∧
      ∃ c d : ℂ, ∀ k, f k =
        residue 32 (X ^ 4) k + c * residue 32 (X ^ 2) k + d * residue 32 X k := by
  let z := fun k ↦ term 2 (mode 32 k)
  have hdeg (k : ℕ) : (minpoly ℚ (z k)).natDegree = Nat.totient (5 / Nat.gcd 5 k) := by
    rw [show minpoly ℚ (z k) = _ from
      (phase_minpoly (by decide : 2 ≤ 2) (by decide : 0 < 5) k).symm, natDegree_cyclotomic]
  have hne (k : ℕ) (hk : k = 1 ∨ k = 2) : z 0 ≠ z k := by
    intro he
    have h := congrArg (fun t : ℂ ↦ (minpoly ℚ t).natDegree) he
    change (minpoly ℚ (z ↑(0 : ℕ))).natDegree = (minpoly ℚ (z ↑k)).natDegree at h
    rw [hdeg, hdeg] at h
    rcases hk with rfl | rfl <;> revert h <;> decide
  refine ⟨fun k ↦ (z k - z 1) * (z k - z 2) / Real.log 32, ?_, ?_, ?_⟩
  · exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hne 1 (.inl rfl)))
      (sub_ne_zero.mpr (hne 2 (.inr rfl)))) (log_ne_zero (by decide : 2 ≤ 32))
  · intro s hs j
    have he : z (s.1 + ↑s.2 * j) = z s.1 := by
      have hd : s.2 = 5 := by
        rcases Finset.mem_insert.mp hs with rfl | h
        · rfl
        · rw [Finset.mem_singleton.mp h]
      rw [hd]
      exact term_power_shift (by decide : 2 ≤ 2) (by decide : 0 < 5) s.1 j
    simp only [he]
    simp [fifths] at hs
    rcases hs with rfl | rfl <;> simp
  · refine ⟨-(z 1 + z 2), z 1 * z 2, fun k ↦ ?_⟩
    have hx (s : ℂ) : dirichlet X s = 1 := by simpa [term] using dirichlet_X_pow 1 s
    simp only [residue, dirichlet_X_pow, hx, show 4 = (2 : ℕ) ^ 2 by decide, term_pow, z]
    ring_nf

/-- The wrong base decomposition predicts full coverage when the stride condition
is dropped. The decomposition 16 = 2⁴ gives a blind polynomial at degree eight. -/
theorem bad_stride :
    ¬ Good 4 2 ∧ coverage 2 {(0, 4), (1, 4)} = 2 ∧ ∃ p : ℚ[X], p.coeff 0 = 0 ∧
      p.natDegree = 8 ∧ chainTest 16 p = false ∧ MenuTests 4 2 8 {(0, 4), (1, 4)} p := by
  refine ⟨fun h ↦ h 2 Nat.prime_two dvd_rfl ⟨2, rfl⟩, by decide, ?_⟩
  have hc : coverage 4 {(0, 4), (1, 4)} = 3 := by decide
  obtain ⟨p, hp, hd, hf, hz⟩ := blind_menu (by decide : 2 ≤ 2) (by decide : 0 < 4)
    (hc.trans_lt (by decide))
  rw [hc] at hd
  exact ⟨p, hp, hd, hf, fun s hs j _ ↦ by simpa using hz s hs j⟩

#print axioms coverage_iff
#print axioms menuTests_iff_dvd
#print axioms blind_menu
#print axioms chainCoeff_eq_of_menu
#print axioms isAlgebraic_sum_iff_menu
#print axioms rational_cutoff
#print axioms complex_failure
#print axioms bad_stride

end Samples

end SupportMenuReview

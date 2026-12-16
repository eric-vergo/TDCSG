/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Dimension and recovery tests through the public import -/

namespace TDCSG.DimensionReview

section Patterns

open Tiling.Distance Tiling.PatternCapacity

theorem eleven (k : ℕ) (hk : 0 < k) :
    (∃ V : Fin k → (Fin 11 → Bool) → ℂ,
      IsCode V ∧ Supported V ∧ ∀ t, Recoverable V {t}) ↔ k ≤ 5 :=
  exists_iff (by decide) hk

theorem exchange_site :
    Recoverable (column 11) {8, 10} ∧ ¬ Recoverable (column 11) {7, 8} := by
  rw [recoverable_iff (by decide), recoverable_iff (by decide)]
  unfold Safe
  decide

theorem three_sites :
    Recoverable (column 3) Finset.univ ∧ ¬ Safe (Finset.univ : Finset (Fin 3)) := by
  refine ⟨(isCode 3).recoverable_iff.mpr (detects_iff.mpr ?_), ?_⟩
  · intro e f
    refine ⟨unitGram (column 3) Finset.univ e f 0 0, fun i j ↦ ?_⟩
    rw [show i = 0 by omega, show j = 0 by omega, ite_eq_left rfl]
  · intro h
    obtain ⟨k, hk, -⟩ := h.2 0
    exact hk (Finset.mem_univ k)

theorem empty_table : ¬ ∃ V : Fin 1 → (Fin 0 → Bool) → ℂ, IsCode V ∧ Supported V := by
  rintro ⟨V, hc, hs⟩
  have hz (w) : V 0 w = 0 := by
    by_contra hn
    obtain ⟨t, -⟩ := hs 0 w hn
    exact Fin.elim0 t
  simpa [Physics.Code.overlap, hz] using hc 0 0

end Patterns

section Fields

open Continuation.Mahler.Poles.Stride Phase Phase.Relative Polynomial

theorem ninth_roots :
    (orbitSet ℚ 2 9 {(2, 9)}).card = 6 ∧ (orbitSet ℂ 2 9 {(2, 9)}).card = 1 := by
  have hi : indices 9 {(2, 9)} = {2} := by decide
  constructor
  · rw [card_singleton ℚ (by decide) (by decide) hi,
      IntermediateField.adjoin.finrank (integral_root ℚ (by decide) (by decide) _),
      root, ← phase_minpoly (by decide) (by decide), natDegree_cyclotomic]
    decide
  · rw [card_singleton ℂ (by decide) (by decide) hi,
      IntermediateField.adjoin.finrank (integral_root ℂ (by decide) (by decide) _),
      minpoly.eq_X_sub_C', natDegree_X_sub_C]

theorem rational_threshold (D : ℕ) :
    (∀ p : ℚ[X], p.coeff 0 = 0 → p.natDegree ≤ D →
      (Cancels 512 (p.map (algebraMap ℚ ℂ)) ↔
        Phase.Tests 2 9 D {(2, 9)} (p.map (algebraMap ℚ ℂ)))) ↔ D < 64 := by
  have hd : ∀ s ∈ ({(2, 9)} : Finset (ℕ × ℕ)), 0 < s.2 ∧ Good 2 (s.2 / Nat.gcd 9 s.2) := by
    intro s hs
    obtain rfl := Finset.mem_singleton.mp hs
    exact ⟨by decide, fun _ hq h ↦ (hq.not_dvd_one h).elim⟩
  have ht := Relative.orbit_iff (K := ℚ) (D := D) (by decide) (by decide) hd
  rw [ninth_roots.1] at ht
  norm_num at ht
  exact ht.symm

theorem complex_blind :
    ∃ p : ℂ[X], (∀ n, IsIntegral ℤ (p.coeff n)) ∧ p.natDegree = 2 ∧ p.coeff 0 = 0 ∧
      total 512 p 2 = 1 ∧ ∀ j : ℤ, sample 512 p (2 + 9 * j) = 0 := by
  obtain ⟨hi, hz, hd, ht, -, hs⟩ :=
    Relative.blind (by decide) (by decide) (ninth_roots.2.trans_lt (by decide))
  refine ⟨obstruction ℂ 2 9 {(2, 9)}, hi, ?_, hz, ?_, fun j ↦ ?_⟩
  · rw [hd, ninth_roots.2, pow_one]
  · simpa [ninth_roots.2] using ht
  · simpa using hs (2, 9) (by simp) j

theorem bad_stride :
    ¬ Good 4 (18 / Nat.gcd 9 18) ∧
    ∃ p : ℂ[X], p.natDegree = 4 ∧ ¬ Cancels (4 ^ 9) p ∧
      ∀ j : ℤ, sample (4 ^ 9) p (2 + 18 * j) = 0 := by
  refine ⟨fun h ↦ h 2 Nat.prime_two (by decide) ⟨2, rfl⟩, ?_⟩
  have hi : indices 9 {(2, 18)} = {2} := by decide
  have hc : (orbitSet ℂ 4 9 {(2, 18)}).card = 1 := by
    rw [card_singleton ℂ (by decide) (by decide) hi,
      IntermediateField.adjoin.finrank (integral_root ℂ (by decide) (by decide) _),
      minpoly.eq_X_sub_C', natDegree_X_sub_C]
  obtain ⟨-, -, hd, -, hn, hs⟩ :=
    Relative.blind (by decide) (by decide) (hc.trans_lt (by decide))
  refine ⟨obstruction ℂ 4 9 {(2, 18)}, by rw [hd, hc, pow_one], ?_, fun j ↦ ?_⟩
  · simpa using hn
  · simpa using hs (2, 18) (by simp) j

end Fields

section Masks

open Tensor Tensor.CrossingPower Tensor.CrossingPower.SeparatedMasks Supercritical

theorem seven_copies :
    ∃ z : Fin 7 × Site → ℂ, Function.Injective z ∧
      (∀ p, z p ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) leftCenter) ∧
      Nat.card {v : Word 7 // Realizable z v} = 8 ∧
      ¬ Realizable z (alternating 7) ∧
      ∀ ρ : ℝ, Laminar.Recovery (target 7) term
        (fun v : {v // Realizable z v} ↦ mask v.val) ρ ↔ ρ ≤ 1 / 2 := by
  have hs : leftCenter ∈ closedUnion (necklaceRadius 5) := by
    left
    change dist leftCenter leftCenter ≤ necklaceRadius 5
    rw [dist_self]
    linarith [two_lt_necklaceRadius_five]
  obtain ⟨z, hi, ho, hm⟩ := exists_orbit_menu 7 leftCenter hs
  refine ⟨z, hi, ho, hm.card, fun h ↦ ?_, fun ρ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (hm _).mp h
    have h₀ := congrFun hk 0
    have h₁ := congrFun hk 1
    simp [alternating, prefixWord] at h₀ h₁
    omega
  · simpa using hm.recovery_iff ρ

/-- Reversing the normal gives a nontrivial affine cut outside the mask menu. -/
theorem outside_menu {n : ℕ} [NeZero n] {z : Fin n × Site → ℂ} (hz : ExactMenu z) :
    ∃ θ h : ℝ, (above z θ h).Nonempty ∧ (above z θ h)ᶜ.Nonempty ∧
      ∀ v : Word n, above z θ h ≠ mask v := by
  let p : Fin n × Site := (0, false, false)
  let q : Fin n × Site := (0, false, true)
  have hp (v : Word n) : p ∈ mask v := by
    simp [p, mask, copyCut, Laminar.CrossingExample.cut]
  obtain ⟨θ, t, he⟩ := (hz _).mpr ⟨0, rfl⟩
  have ha : p ∈ above z θ t := he.symm ▸ hp _
  have hb : q ∉ above z θ t := by
    rw [he]
    simp [q, mask, copyCut, Laminar.CrossingExample.cut]
  change t < proj θ (z p) at ha
  change ¬t < proj θ (z q) at hb
  have hr (x : ℂ) : proj (θ + Real.pi) x = -proj θ x := by
    simp [proj]
    ring
  have hout : p ∉ above z (θ + Real.pi) (-proj θ (z p)) := by
    simp [above, hr]
  refine ⟨_, _, ⟨q, ?_⟩, ⟨p, hout⟩, fun v h ↦ hout (h.symm ▸ hp v)⟩
  simpa [above, hr] using (le_of_not_gt hb).trans_lt ha

end Masks

end TDCSG.DimensionReview

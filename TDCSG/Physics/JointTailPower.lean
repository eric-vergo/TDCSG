/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.JointTailBasic
import Mathlib.Tactic

/-!
# Iterating the two-cut inequality at geometric spectral thresholds
-/

@[expose] public noncomputable section

open Finset Matrix
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace TDCSG.Physics.SurplusMemory.JointTail

open MemoryTail

variable {N : Type*} [Fintype N] [DecidableEq N] {D : Matrix N N ℂ}

/-- Sum of positive parts of the eigenvalues after subtracting a threshold. -/
def excessMass (hD : D.PosSemidef) (s : ℝ) : ℝ :=
  ∑ i, max (hD.isHermitian.eigenvalues i - s) 0

open Polynomial in
private lemma excess_diagonal (hD : D.PosSemidef) (a : N → ℂ)
    (he : D.charpoly = (diagonal a).charpoly) (s : ℝ) :
    excessMass hD s = ∑ i, max ((a i).re - s) 0 := by
  have h := hD.isHermitian.roots_charpoly_eq_eigenvalues
  rw [he, charpoly_diagonal, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)] at h
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at h
  have hm := congrArg (fun l : Multiset ℂ ↦ (l.map fun z ↦ max (z.re - s) 0).sum) h.symm
  simp only [Multiset.map_map, Function.comp_def] at hm
  change (Multiset.map (fun i ↦ max (((hD.isHermitian.eigenvalues i : ℂ)).re - s) 0)
    (univ : Finset N).val).sum = _ at hm
  simpa only [excessMass, sum_eq_multiset_sum, Complex.ofReal_re] using hm

private lemma tail_excess (hD : D.PosSemidef) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    D.trace.re - spectralTail hD.isHermitian n ≤ n * s + excessMass hD s := by
  let J := univ.filter fun i : Fin (Fintype.card N) ↦ i.val < n
  let e : Fin (Fintype.card N) ≃ N := Fintype.equivOfCardEq (Fintype.card_fin _)
  let a := hD.isHermitian.eigenvalues₀
  rw [← head_add_tail hD.isHermitian n, add_sub_cancel_right]
  calc
    _ ≤ ∑ i ∈ J, (s + max (a i - s) 0) := by
      refine sum_le_sum fun i _ ↦ ?_
      change a i ≤ _
      linarith only [le_max_left (a i - s) (0 : ℝ)]
    _ ≤ n * s + ∑ i, max (a i - s) 0 := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      apply add_le_add
      · have hJ : J.card ≤ n := by simp [J, Fin.card_filter_val_lt]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) hs
      · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ le_max_right _ _
    _ = _ := by
      congr 1
      exact Fintype.sum_equiv e _ _ fun j ↦ by simp [a, Matrix.IsHermitian.eigenvalues, e]

private lemma excess_zero (hD : D.PosSemidef) {s : ℝ} (hs : ‖D‖ ≤ s) :
    excessMass hD s = 0 :=
  sum_eq_zero fun i _ ↦ max_eq_right (sub_nonpos.mpr ((eigenvalue_le hD i).trans hs))

private lemma excess_lower (hD : D.PosSemidef) (ht : D.trace = 1) (s : ℝ) :
    1 - Fintype.card N * s ≤ excessMass hD s := by
  have he := hD.isHermitian.trace_eq_sum_eigenvalues
  rw [ht] at he
  have h : ∑ i, hD.isHermitian.eigenvalues i = 1 := by
    simpa using congrArg Complex.re he.symm
  simpa [sum_sub_distrib, h, excessMass] using
    sum_le_sum (s := univ) (fun i _ ↦ le_max_left (hD.isHermitian.eigenvalues i - s) 0)

variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]
  [DecidableEq A] [DecidableEq B] [DecidableEq I] [Nonempty I]
  {σ : Matrix A A ℂ} {τ : Matrix B B ℂ} {V : Matrix (A × B × C) I ℂ}

/-- The tracial reference scales the threshold and preserves the excess mass. -/
theorem excess_decoupled (hσ : σ.PosSemidef) (s : ℝ) :
    excessMass (decoupled_posSemidef (I := I) hσ) (s / Fintype.card I) = excessMass hσ s := by
  rw [excess_diagonal _ _ (charpoly_product hσ), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  have hk : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_re, ← div_eq_mul_inv, ← sub_div]
  rw [show max ((hσ.isHermitian.eigenvalues i - s) / Fintype.card I) 0 =
      max (hσ.isHermitian.eigenvalues i - s) 0 / Fintype.card I by
        simpa using max_div_div_right hk.le (hσ.isHermitian.eigenvalues i - s) 0]
  exact mul_div_cancel₀ _ hk.ne'

/-- Transfer excess eigenvalue mass across cuts, reducing the threshold by the
ratio of common survivor dimension to logical dimension. -/
theorem transfer (hV : Vᴴ * V = 1) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hs : σ.trace = 1) (ht : τ.trace = 1) {q : ℝ}
    (hq : q = (Fintype.card C : ℝ) / Fintype.card I) {s : ℝ} (hs₀ : 0 ≤ s) :
    2 * (excessMass hτ (q * s) - excessMass hσ s) ≤ err V hσ + err (other V) hτ := by
  let a := hτ.isHermitian.eigenvalues
  let J := univ.filter fun i ↦ q * s < a i
  have hm := measurement hV hσ hτ hs ht hτ.isHermitian.eigenvectorUnitary J
  simp only [diagonalize hτ.isHermitian, diagonal_apply_eq, Complex.ofReal_re] at hm
  have he : excessMass hτ (q * s) = (∑ i ∈ J, a i) - J.card * (q * s) := by
    calc
      _ = ∑ i ∈ J, (a i - q * s) := by
        unfold J excessMass
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        split_ifs with hi
        · exact max_eq_left (sub_nonneg.mpr hi.le)
        · exact max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))
      _ = _ := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hb := tail_excess (decoupled_posSemidef (I := I) hσ)
    (s := s / Fintype.card I) (by positivity) (J.card * Fintype.card C)
  rw [trace_decoupled, hs, Complex.one_re, excess_decoupled hσ, Nat.cast_mul,
    show (J.card : ℝ) * Fintype.card C * (s / Fintype.card I) = J.card * (q * s) by
      rw [hq]; ring] at hb
  rw [he]
  linarith only [hb, hm]

private lemma iterate_transfer (hV : Vᴴ * V = 1) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hs : σ.trace = 1) (ht : τ.trace = 1) {q : ℝ}
    (hq : q = (Fintype.card C : ℝ) / Fintype.card I) (m : ℕ) :
    let t := q ^ m * max ‖σ‖ ‖τ‖
    let E := err V hσ + err (other V) hτ
    2 * excessMass hσ t ≤ m * E ∧ 2 * excessMass hτ t ≤ m * E := by
  have hq₀ : 0 ≤ q := by rw [hq]; positivity
  induction m with
  | zero =>
    simp only [pow_zero, one_mul, excess_zero hσ (le_max_left _ _),
      excess_zero hτ (le_max_right _ _), Nat.cast_zero, zero_mul, mul_zero, le_refl, and_self]
  | succ m ih =>
    have h₀ : 0 ≤ q ^ m * max ‖σ‖ ‖τ‖ := by positivity
    have hab := transfer hV hσ hτ hs ht hq h₀
    have hba := transfer (other_isometry hV) hτ hσ ht hs hq h₀
    rw [other_other] at hba
    dsimp only
    rw [pow_succ', mul_assoc, Nat.cast_succ]
    constructor
    · linarith only [hba, ih.2]
    · linarith only [hab, ih.1]

/-- For every number of iterations, a lower bound on the combined unhalved error
using only dimensions. The smaller erased register supplies the final trace estimate. -/
theorem power_bound (hV : Vᴴ * V = 1) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hs : σ.trace = 1) (ht : τ.trace = 1) {q : ℝ}
    (hq : q = (Fintype.card C : ℝ) / Fintype.card I) (hq₁ : q < 1) (m : ℕ) :
    2 ≤ (err V hσ + err (other V) hτ) *
      ((m : ℝ) + q ^ m * min (Fintype.card A) (Fintype.card B) / (1 - q)) := by
  let E := err V hσ + err (other V) hτ
  let d := min (Fintype.card A) (Fintype.card B)
  let s := max ‖σ‖ ‖τ‖
  have hq₀ : 0 ≤ q := by rw [hq]; positivity
  have he : 2 * s ≤ E / (1 - q) := by
    rw [le_div_iff₀ (sub_pos.mpr hq₁)]
    have h := operator_bound hV hσ hτ hs ht
    rw [← hq] at h
    unfold E s
    linarith only [h]
  obtain ⟨ha, hb⟩ := iterate_transfer hV hσ hτ hs ht hq m
  have ht' : 2 * (1 - d * (q ^ m * s)) ≤ m * E := by
    rcases le_total (Fintype.card A) (Fintype.card B) with h | h
    · rw [show d = _ from min_eq_left h]
      exact (mul_le_mul_of_nonneg_left (excess_lower hσ hs _) (by norm_num)).trans ha
    · rw [show d = _ from min_eq_right h]
      exact (mul_le_mul_of_nonneg_left (excess_lower hτ ht _) (by norm_num)).trans hb
  calc
    2 ≤ m * E + q ^ m * d * (2 * s) := by linarith only [ht']
    _ ≤ m * E + q ^ m * d * (E / (1 - q)) := by gcongr
    _ = E * (m + q ^ m * d / (1 - q)) := by ring

/-- The geometric threshold crosses the reciprocal of the smaller dimension
after a logarithmic number of steps. -/
theorem log_bound (hV : Vᴴ * V = 1) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hs : σ.trace = 1) (ht : τ.trace = 1) {q : ℝ}
    (hq : q = (Fintype.card C : ℝ) / Fintype.card I) (hq₀ : 0 < q) (hq₁ : q < 1) :
    let d : ℝ := min (Fintype.card A) (Fintype.card B)
    2 ≤ (err V hσ + err (other V) hτ) *
      ((⌈Real.log d / -Real.log q⌉₊ : ℝ) + 1 / (1 - q)) := by
  intro d
  let m := ⌈Real.log d / -Real.log q⌉₊
  have hm : q ^ m * d ≤ 1 := by
    by_cases hd : 0 < d
    · rw [← Real.log_le_log_iff (by positivity) one_pos, Real.log_one,
        Real.log_mul (by positivity) hd.ne', Real.log_pow]
      have h : Real.log d ≤ m * -Real.log q :=
        (div_le_iff₀ (neg_pos.mpr (Real.log_neg hq₀ hq₁))).mp (Nat.le_ceil _)
      linarith
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hd)).trans zero_le_one
  have he : 0 ≤ err V hσ + err (other V) hτ := by
    unfold err traceNorm
    positivity
  have h := power_bound hV hσ hτ hs ht hq hq₁ m
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ he
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hq₁.le)
  simpa [d] using hm

end TDCSG.Physics.SurplusMemory.JointTail

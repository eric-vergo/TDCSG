/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.PhaseStabilityBounds

/-!
# Coefficient bounds from a complete row and one external pair
-/

@[expose] public section

open Polynomial Finset

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
namespace PhaseStability

open PhaseDistance

noncomputable section

/-- Occupied residues modulo nine. -/
def phases (S : Finset ℕ) : Finset ℕ := S.image fun t ↦ t % 9

/-- The contribution from the powers of two to the sample numerator. -/
def cubic (p : ℂ[X]) (s : ℕ) : ℂ :=
  p.coeff 1 + p.coeff 2 * root 2 9 s + p.coeff 4 * root 2 9 s ^ 2 +
    p.coeff 8 * root 2 9 s ^ 3

/-- The coefficient of the third frequency after grouping the chain starting at three. -/
def linear (p : ℂ[X]) (s : ℕ) : ℂ := p.coeff 3 + p.coeff 6 * root 2 9 s

/-- The four coefficients outside the powers of two are bounded by a common tolerance. -/
def OddBound (p : ℂ[X]) (d : ℝ) : Prop :=
  ‖p.coeff 3‖ ≤ d ∧ ‖p.coeff 5‖ ≤ d ∧ ‖p.coeff 6‖ ≤ d ∧ ‖p.coeff 7‖ ≤ d

theorem log_pos : 0 < Real.log 512 := Real.log_pos (by norm_num)

theorem scaled_sample {p : ℂ[X]} (hp : Valid 8 p) {s t : ℕ} (hm : s = t % 9) :
    sample 512 p t * Real.log 512 = cubic p s + linear p s * node 512 3 ^ t +
      p.coeff 5 * node 512 5 ^ t + p.coeff 7 * node 512 7 ^ t := by
  have h2 : node 512 2 ^ t = root 2 9 s := by
    rw [hm, root_mod (by decide) (by decide)]
    simpa [term, mode, node, root, show (2 ^ 9 : ℕ) = 512 by decide] using
      (term_mode_add 512 2 0 t).symm
  have h4 : node 512 4 = node 512 2 ^ 2 := term_pow 2 2 _
  have h8 : node 512 8 = node 512 2 ^ 3 := term_pow 2 3 _
  have h6 : node 512 6 = node 512 2 * node 512 3 :=
    term_mul (by decide : 0 < 2) (by decide : 0 < 3) _
  have h1 : node 512 1 = 1 := by simp [node, term]
  rw [sample_at_cap hp, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr log_pos.ne')]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, hp.1, zero_mul,
    h1, one_pow, h4, h8, h6, mul_pow, pow_right_comm (node 512 2) 2 t,
    pow_right_comm (node 512 2) 3 t, h2, cubic, linear]
  ring

theorem scaled_bound {p : ℂ[X]} {t : ℕ} {δ : ℝ} (h : ‖sample 512 p t‖ ≤ δ) :
    ‖sample 512 p t * Real.log 512‖ ≤ Real.log 512 * δ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos log_pos, mul_comm]
  exact mul_le_mul_of_nonneg_left h log_pos.le

private theorem row_bound {p : ℂ[X]} (hp : Valid 8 p)
    {s : ℕ} (hs : s < 9) {δ : ℝ}
    (hrow : ∀ k : Fin 4, ‖sample 512 p (↑(s + 9 * k.val) : ℤ)‖ ≤ δ) :
    ‖linear p s‖ ≤ 1536 * (Real.log 512 * δ) ∧
    ‖p.coeff 5‖ ≤ 1536 * (Real.log 512 * δ) ∧
    ‖p.coeff 7‖ ≤ 1536 * (Real.log 512 * δ) := by
  let A := (Matrix.vandermonde nodes).transpose
  let v : Fin 4 → ℂ := ![cubic p s, linear p s * node 512 3 ^ s,
    p.coeff 5 * node 512 5 ^ s, p.coeff 7 * node 512 7 ^ s]
  have hu (i j) : ‖A i j‖ ≤ 1 := by
    simp [A, Matrix.vandermonde_apply, norm_pow, unit_nodes]
  have hm (i : Fin 4) : ‖A.mulVec v i‖ ≤ Real.log 512 * δ := by
    have hs' : s = (s + 9 * i.val) % 9 := by omega
    have he : A.mulVec v i = sample 512 p (↑(s + 9 * i.val) : ℤ) * Real.log 512 := by
      rw [scaled_sample hp hs']
      simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.transpose_apply,
        Matrix.vandermonde_apply, nodes, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        one_pow, pow_add, pow_mul]
      ring
    rw [he]
    exact scaled_bound (hrow i)
  have hd : (1 / 2 : ℝ) ^ 6 ≤ ‖A.det‖ := by
    unfold A
    rw [Matrix.det_transpose]
    exact vandermonde_bound (by norm_num) nodes_gap
  have hb (k : Fin 4) : ‖v k‖ ≤ 1536 * (Real.log 512 * δ) := by
    linarith only [cramer_bound A v hu hm k, mul_le_mul_of_nonneg_right hd (norm_nonneg (v k))]
  simpa [v, norm_mul, node, norm_term_mode] using And.intro (hb 1) (And.intro (hb 2) (hb 3))

private theorem second_linear {p : ℂ[X]} (hp : Valid 8 p) {δ : ℝ}
    {s u v : ℕ} (hv : v < 36) (huv : u < v) (hsu : s = u % 9) (hsv : s = v % 9)
    (hu' : ‖sample 512 p u‖ ≤ δ) (hv' : ‖sample 512 p v‖ ≤ δ)
    (h5 : ‖p.coeff 5‖ ≤ 1536 * (Real.log 512 * δ))
    (h7 : ‖p.coeff 7‖ ≤ 1536 * (Real.log 512 * δ)) :
    ‖linear p s‖ ≤ 12292 * (Real.log 512 * δ) := by
  have ha (t : ℕ) (ht : s = t % 9) (h : ‖sample 512 p t‖ ≤ δ) :
      ‖cubic p s + linear p s * node 512 3 ^ t‖ ≤ 3073 * (Real.log 512 * δ) := by
    rw [show cubic p s + linear p s * node 512 3 ^ t = sample 512 p t * Real.log 512 -
        p.coeff 7 * node 512 7 ^ t - p.coeff 5 * node 512 5 ^ t by
      rw [scaled_sample hp ht, add_sub_cancel_right, add_sub_cancel_right]]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (norm_sub_le _ _) le_rfl).trans
    rw [norm_mul (p.coeff 7), norm_mul (p.coeff 5), unit_node, unit_node]
    linarith only [h5, h7, scaled_bound h]
  have h := mul_le_mul_of_nonneg_left (pair_gap hv huv (hsu.symm.trans hsv))
    (norm_nonneg (linear p s))
  rw [← norm_mul, mul_sub, ← add_sub_add_left_eq_sub _ _ (cubic p s)] at h
  linarith only [h.trans ((norm_sub_le _ _).trans (add_le_add (ha v hsv hv') (ha u hsu hu')))]

/-- One complete row and one pair on another row already control all four
nonperiodic coefficients, even without ten samples. -/
theorem row_pair_bound {p : ℂ[X]} (hp : Valid 8 p) {δ : ℝ} (hδ : 0 ≤ δ)
    {s u v : ℕ} (hs : s < 9) (hv : v < 36) (huv : u < v) (hm : u % 9 = v % 9)
    (hne : s ≠ u % 9) (hrow : ∀ k : Fin 4, ‖sample 512 p (↑(s + 9 * k.val) : ℤ)‖ ≤ δ)
    (hu' : ‖sample 512 p u‖ ≤ δ) (hv' : ‖sample 512 p v‖ ≤ δ) :
    OddBound p (768000 * Real.log 512 * δ) := by
  obtain ⟨hs', h5, h7⟩ := row_bound hp hs hrow
  have ht := second_linear hp hv huv rfl hm hu' hv' h5 h7
  have h6 : ‖p.coeff 6‖ ≤ 41484 * (Real.log 512 * δ) := by
    have h := mul_le_mul_of_nonneg_left (phase_gap hs (Nat.mod_lt _ (by decide)) hne)
      (norm_nonneg (p.coeff 6))
    rw [← norm_mul, mul_sub, ← add_sub_add_left_eq_sub _ _ (p.coeff 3)] at h
    linarith only [h.trans ((norm_sub_le _ _).trans (add_le_add hs' ht))]
  have h3 : ‖p.coeff 3‖ ≤ 43020 * (Real.log 512 * δ) := by
    rw [← add_sub_cancel_right (p.coeff 3) (p.coeff 6 * root 2 9 s)]
    apply (norm_sub_le _ _).trans
    rw [norm_mul, unit_phase]
    unfold linear at hs'
    linarith only [hs', h6]
  have hl := mul_nonneg log_pos.le hδ
  exact ⟨by linarith only [h3, hl], by linarith only [h5, hl],
    by linarith only [h6, hl], by linarith only [h7, hl]⟩


end
end PhaseStability
end TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512

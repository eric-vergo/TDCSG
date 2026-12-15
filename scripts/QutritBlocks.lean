/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.QutritGap
import Mathlib.Tactic

/-!
# Block computations for the exact-erasure boundary

The reference has dimension three. In the chosen bases the unused direction in the
remaining two qubits has Schmidt coefficients `s` and `t`. We check the trace and two
entries of the commutator for the explicit witness. The scalar problem below concerns
the two eigenvalue gaps for a diagonal target. Reduction of an arbitrary encoder to
this form and the trace-norm interpretation are separate steps.
-/

open Matrix
open scoped Matrix Kronecker ComplexConjugate

noncomputable section

namespace QutritBlocks

/-- Amplitudes indexed by the erased qubit and reference, then the surviving qubit. -/
def amp (s t : ℝ) : Matrix (Fin 6) (Fin 2) ℂ :=
  !![0, 1; 0, 0; t, 0; 0, 0; 1, 0; 0, -s]

/-- The Hermitian test multiplied by its normalizing factor `L`. -/
def witness (h L : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  !![1, 0, 0, 0, 0, -(2 * h);
     0, -L, 0, 0, 0, 0;
     0, 0, -1, 0, 2 * h, 0;
     0, 0, 0, -L, 0, 0;
     0, 0, 2 * h, 0, 1, 0;
     -(2 * h), 0, 0, 0, 0, -1]

/-- The product indices of the six rows, in computational basis order. -/
def index : Fin 6 → Fin 2 × Fin 3 := ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)]

/-- The erased-reference difference multiplied by three. -/
def diff (s t : ℝ) (σ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  amp s t * (amp s t)ᴴ - (σ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)).submatrix index index

variable (s t h L : ℝ) (σ : Matrix (Fin 2) (Fin 2) ℂ)

/-- An off-diagonal target entry occurs by itself in this commutator entry. -/
theorem off_diagonal :
    (witness h L * diff s t σ - diff s t σ * witness h L) 5 3 =
      2 * h * σ 0 1 := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ,
    diff, conjTranspose_apply, Matrix.submatrix_apply]
  norm_num [amp, witness, index]

/-- A second entry tests the diagonal of a trace-one target. -/
theorem diagonal_test (ht : σ.trace = 1) :
    (witness h L * diff s t σ - diff s t σ * witness h L) 4 2 =
      2 * t - 2 * h * (2 * σ 0 0 - (t : ℂ) ^ 2) := by
  simp [Matrix.trace, Fin.sum_univ_succ] at ht
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ,
    diff, conjTranspose_apply, Matrix.submatrix_apply]
  norm_num [amp, witness, index]
  linear_combination 2 * (h : ℂ) * ht

/-- The trace pairing is independent of the target when its trace is one. -/
theorem trace_witness (ht : σ.trace = 1) (hn : s ^ 2 + t ^ 2 = 1) :
    (witness h L * diff s t σ).trace =
      L + 1 + 4 * (h : ℂ) * (s + t : ℂ) := by
  simp [Matrix.trace, Fin.sum_univ_succ] at ht
  have hc : (s : ℂ) ^ 2 + (t : ℂ) ^ 2 = 1 := by exact_mod_cast hn
  simp only [Matrix.trace, diag_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ,
    diff, conjTranspose_apply, Matrix.submatrix_apply]
  norm_num [amp, witness, index]
  linear_combination (L : ℂ) * ht - hc

/-- Commutation forces the displayed entries of every trace-one target. -/
theorem commuting_target (ht : σ.trace = 1) (hh : h ≠ 0)
    (hc : witness h L * diff s t σ = diff s t σ * witness h L) :
    σ 0 1 = 0 ∧ 2 * σ 0 0 = (t : ℂ) ^ 2 + (t : ℂ) / h := by
  have hu : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have h₁ := off_diagonal s t h L σ
  have h₂ := diagonal_test s t h L σ ht
  rw [hc, sub_self, Matrix.zero_apply] at h₁ h₂
  constructor
  · exact (mul_eq_zero.mp h₁.symm).resolve_left (mul_ne_zero (by norm_num) hu)
  · field_simp
    linear_combination h₂ / 2

/-- The candidate first diagonal entry of the target. -/
def weight (t s : ℝ) : ℝ := (t ^ 2 + t / (s + t)) / 2

/-- The normalizing factor of the two blocks. -/
def scale (h : ℝ) : ℝ := Real.sqrt (1 + 4 * h ^ 2)

/-- Eigenvalue gap for one of the two real symmetric blocks. -/
def gap (z weight : ℝ) : ℝ := Real.sqrt ((2 * weight - z ^ 2) ^ 2 + 4 * z ^ 2)

/-- Sum of the two gaps when the first diagonal entry is `a`. -/
def score (t s a : ℝ) : ℝ := gap t a + gap s (1 - a)

/-- Linear lower bound for an eigenvalue gap, with the equality condition. -/
theorem support (z a h : ℝ) :
    2 * a - z ^ 2 + 4 * h * z ≤ scale h * gap z a ∧
    (2 * a - z ^ 2 + 4 * h * z = scale h * gap z a → z = h * (2 * a - z ^ 2)) := by
  have hn : 0 ≤ scale h * gap z a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have key : (scale h * gap z a) ^ 2 =
      (2 * a - z ^ 2 + 4 * h * z) ^ 2 + 4 * (z - h * (2 * a - z ^ 2)) ^ 2 := by
    unfold scale gap
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  constructor
  · nlinarith [sq_nonneg (z - h * (2 * a - z ^ 2))]
  intro e
  rw [e] at key
  have h0 : (z - h * (2 * a - z ^ 2)) ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)

/-- The eigenvalue gap at the proposed minimizer. -/
theorem gap_weight (z v : ℝ) (hz : 0 ≤ z) (hv : 0 < v + z) :
    gap z (weight z v) = z / (v + z) * scale (v + z) := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by unfold scale; positivity)).mp
  unfold weight scale
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- The diagonal gap sum attains its minimum at a unique weight. -/
theorem envelope (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (h : t ^ 2 + s ^ 2 = 1) :
    0 ≤ weight t s ∧ weight t s + weight s t = 1 ∧
    (∀ a : ℝ, scale (s + t) ≤ score t s a) ∧
    (∀ a : ℝ, scale (s + t) = score t s a ↔ a = weight t s) ∧
    score t s (weight t s) = Real.sqrt (5 + 8 * s * t) := by
  have hp : 0 < s + t := by nlinarith
  have hp' : 0 < t + s := by linarith
  have hsum : weight t s + weight s t = 1 := by
    unfold weight
    rw [add_comm t s]
    field_simp
    linear_combination (s + t) * h
  have hd : 0 < scale (s + t) := by unfold scale; positivity
  have hd2 : scale (s + t) ^ 2 = 1 + 4 * (s + t) ^ 2 := Real.sq_sqrt (by positivity)
  have hg : score t s (weight t s) = scale (s + t) := by
    unfold score
    rw [show 1 - weight t s = weight s t by linarith, gap_weight t s ht hp, gap_weight s t hs hp',
      add_comm t s]
    field_simp
    ring
  refine ⟨by unfold weight; positivity, hsum, ?_, ?_, ?_⟩
  · intro a
    apply le_of_mul_le_mul_left _ hd
    unfold score
    rw [← sq, hd2, mul_add]
    linarith [(support t a (s + t)).1, (support s (1 - a) (s + t)).1]
  · intro a
    constructor
    · intro e
      have e' : scale (s + t) ^ 2 = scale (s + t) * score t s a := by rw [sq, ← e]
      rw [hd2, score, mul_add] at e'
      have eq := (support t a (s + t)).2 (by
        linarith [(support s (1 - a) (s + t)).1, (support t a (s + t)).1])
      unfold weight
      field_simp
      linarith
    · rintro rfl
      exact hg.symm
  · rw [hg, scale, show 1 + 4 * (s + t) ^ 2 = 5 + 8 * s * t by linarith]

#print axioms commuting_target
#print axioms trace_witness
#print axioms envelope

end QutritBlocks

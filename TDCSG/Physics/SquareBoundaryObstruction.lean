/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareBoundaryEdges
import Mathlib.Tactic.NormNum.Irrational

/-!
# Noncancellation and the natural boundary of the optimal dimensions
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift Finset
open scoped ComplexConjugate

namespace TDCSG.Physics.ActionReadout.Square.Census.Boundary

open Filter Topology
open scoped Real

private theorem rational_re (a b : ℚ) (n : ℕ) :
    ∃ p q : ℚ, (⟨a, b⟩ : ℂ) ^ n = ⟨p, q⟩ := by
  induction n with
  | zero => exact ⟨1, 0, by apply Complex.ext <;> simp⟩
  | succ n h =>
    obtain ⟨p, q, hp⟩ := h
    refine ⟨p * a - q * b, p * b + q * a, ?_⟩
    rw [pow_succ, hp]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

private theorem pair (n : ℕ) {w : ℂ} (hw : w ≠ 0) (a b : ℚ)
    (he : w ^ 2 / ↑(‖w‖ ^ 2) = (⟨a, b⟩ : ℂ)) :
    ∃ p : ℚ, mode n (blade w) + mode n (blade (conj w)) =
      ↑‖w‖ * ↑(p : ℝ) * mode n (blade 1) := by
  obtain ⟨p, q, hp⟩ := rational_re a b n
  refine ⟨2 * p, ?_⟩
  have hc := congrArg (starRingEnd ℂ) he
  rw [map_div₀, map_pow, Complex.conj_ofReal] at hc
  rw [mode_blade n hw, mode_blade n (show conj w ≠ 0 by simpa using hw),
    Complex.norm_conj, he, hc, ← map_pow, hp, ← add_mul, ← mul_add, Complex.add_conj]
  push_cast
  rfl

private theorem irrational_lengths (p q : ℚ) :
    36 + √464 * (p : ℝ) + √296 * (q : ℝ) ≠ 0 := by
  intro h
  by_cases hp : p = 0
  · have hq : q ≠ 0 := by intro hq; norm_num [hq, hp] at h
    apply (show Irrational (√296) by norm_num)
    refine ⟨-36 / q, ?_⟩
    push_cast
    rw [div_eq_iff (by exact_mod_cast hq : (q : ℝ) ≠ 0)]
    rw [hp, Rat.cast_zero] at h
    linarith
  · have hh := congrArg (fun t : ℝ ↦ t ^ 2)
      (show 36 + √464 * (p : ℝ) = -(√296 * (q : ℝ)) by linarith)
    change (36 + √464 * (p : ℝ)) ^ 2 = (-(√296 * (q : ℝ))) ^ 2 at hh
    rw [add_sq, neg_sq, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 464),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 296)] at hh
    apply (show Irrational (√464) by norm_num)
    refine ⟨(296 * q ^ 2 - 36 ^ 2 - 464 * p ^ 2) / (72 * p), ?_⟩
    push_cast
    rw [div_eq_iff (mul_ne_zero (by norm_num) (by exact_mod_cast hp : (p : ℝ) ≠ 0))]
    linarith

/-- The vertical sides survive every even frequency. -/
theorem mode_ne {n : ℕ} (hn : 0 < n) : mode n (face 0) + mode n (face 1) ≠ 0 := by
  obtain ⟨p, hp⟩ := pair n (w := edgeA) (by norm_num [edgeA, Complex.ext_iff])
    (-21 / 29) (20 / 29) (by
      rw [Complex.sq_norm]
      apply Complex.ext <;> norm_num [edgeA, sq, Complex.normSq_apply, Complex.div_re,
        Complex.div_im])
  obtain ⟨q, hq⟩ := pair n (w := edgeB) (by norm_num [edgeB, Complex.ext_iff])
    (-12 / 37) (35 / 37) (by
      rw [Complex.sq_norm]
      apply Complex.ext <;> norm_num [edgeB, sq, Complex.normSq_apply, Complex.div_re,
        Complex.div_im])
  have ha : ‖edgeA‖ = √464 := by norm_num [edgeA, Complex.norm_def, Complex.normSq_apply]
  have hb : ‖edgeB‖ = √296 := by norm_num [edgeB, Complex.norm_def, Complex.normSq_apply]
  rw [ha] at hp
  rw [hb] at hq
  intro h
  have he := mode_edges n
  rw [h, mul_zero] at he
  apply mul_ne_zero (Complex.ofReal_ne_zero.mpr (irrational_lengths p q)) (blade_one_ne hn)
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination he - hp - hq

theorem radial : Radial := by
  intro n hn h
  exact (div_ne_zero (mode_ne hn) (by norm_num : (2 : ℂ) ≠ 0))
    (tendsto_nhds_unique (radial_limit n) h)

/-- The actual projective capacity chart admits no meromorphic germ across its outer circle. -/
theorem natural_boundary {z : ℂ} (hz : rho * ‖z‖ = 1) {F : ℂ → ℂ}
    (hf : MeromorphicAt F z) : ¬ F =ᶠ[𝓝[{u | rho * ‖u‖ < 1}] z] chart :=
  no_chart_germ radial hz hf

end TDCSG.Physics.ActionReadout.Square.Census.Boundary

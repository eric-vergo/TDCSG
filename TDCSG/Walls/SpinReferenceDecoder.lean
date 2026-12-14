/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SpinReferencePath

/-!
# Coherent decoding by discarding total charge

Keep the data bit, sending the charge index to the environment. The two
basis populations are unchanged. Each coherence acquires exactly the
overlap of the reference with its one-step shift.
-/

@[expose] public noncomputable section

open TDCSG.CriticalRadius TDCSG.Family TDCSG.Supercritical
open scoped ComplexConjugate

namespace TDCSG.SpinDoublet.Reference

open GoldenBridge

variable {m : ℕ}

/-- Keep the data bit and record total charge minus one in the environment. -/
def keep : Decoder where
  n := 10
  col b j e o := if j = e ∧ b = o then 1 else 0
  gram := by
    intro b j c k
    by_cases h : b = c
    · subst c
      by_cases h : j = k
      · subst k
        fin_cases b <;> simp [Fin.sum_univ_two]
      · fin_cases b <;> simp [Fin.sum_univ_two, h]
    · fin_cases b <;> fin_cases c <;> simp_all [Fin.sum_univ_two]

/-- Amplitude after a collective slope z on a basis input b, up to the
common phase, in environment coordinate e and output spin o. -/
def branch (A : Profile m) (D : Decoder) (z : ℂ) (b : Fin 2) (e : Fin D.n) (o : Fin 2) : ℂ :=
  ∑ j : Charge, z ^ j.val * (if b = 0 then A.a j else A.a (j + 1)) * D.col b j e o

/-- Output matrix entry on a logical matrix unit after the environment trace. -/
def entry (A : Profile m) (D : Decoder) (z : ℂ) (b c o t : Fin 2) : ℂ :=
  ∑ e, branch A D z b e o * conj (branch A D z c e t)

private theorem keep_branch (A : Profile m) (z : ℂ) (b : Fin 2) (e : Charge) (o : Fin 2) :
    branch A keep z b e o =
      if b = o then z ^ e.val * (if b = 0 then A.a e else A.a (e + 1)) else 0 := by
  by_cases h : b = o <;> simp [branch, keep, h]

/-- Exact matrix-unit action, including both off-diagonals. -/
theorem keep_entry (A : Profile m) {z : ℂ} (hz : ‖z‖ = 1) (b c o t : Fin 2) :
    entry A keep z b c o t =
      if b = o ∧ c = t then if b = c then 1 else A.overlap else 0 := by
  change (∑ e : Charge, branch A keep z b e o * conj (branch A keep z c e t)) = _
  by_cases hb : b = o
  · subst o
    by_cases hc : c = t
    · subst t
      have h (e : Charge) (x y : ℝ) :
          z ^ e.val * x * conj (z ^ e.val * y) = ((x * y : ℝ) : ℂ) := by
        rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
        have he : z ^ e.val * conj (z ^ e.val) = 1 := by
          rw [Complex.mul_conj', norm_pow, hz]
          simp
        linear_combination (x : ℂ) * y * he
      fin_cases b <;> fin_cases c <;>
        simp only [keep_branch, ↓reduceIte, h, ← Complex.ofReal_sum] <;>
        simp [← sq, A.unit, A.shift_unit, Profile.overlap, mul_comm]
    · simp [keep_branch, hc]
  · simp [keep_branch, hb]

private theorem keep_project (A : Profile m) (v : SpinFiber) (e j : Charge) :
    project A keep v e j =
      if j = e then ((A.a j * Complex.normSq (v 0) +
        A.a (j + 1) * Complex.normSq (v 1) : ℝ) : ℂ) else 0 := by
  by_cases h : j = e
  · simp [project, keep, h, ← Complex.mul_conj]
    ring
  · simp [project, keep, h]

/-- Fidelity for every input, even before imposing unit normalization. -/
theorem keep_score (A : Profile m) {z : ℂ} (hz : ‖z‖ = 1) (v : SpinFiber) :
    score A keep z v = Complex.normSq (v 0) ^ 2 + Complex.normSq (v 1) ^ 2 +
      2 * A.overlap * Complex.normSq (v 0) * Complex.normSq (v 1) := by
  let x := Complex.normSq (v 0)
  let y := Complex.normSq (v 1)
  have he (e : Charge) :
      Complex.normSq (∑ j : Charge, z ^ j.val * project A keep v e j) =
        A.a e ^ 2 * x ^ 2 + A.a (e + 1) ^ 2 * y ^ 2 +
        2 * (A.a e * A.a (e + 1)) * x * y := by
    simp only [keep_project, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, map_mul, Complex.normSq_ofReal]
    rw [Complex.normSq_eq_norm_sq, norm_pow, hz, one_pow]
    dsimp [x, y]
    ring
  unfold score
  change (∑ e : Charge, _) = _
  simp only [he, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, A.unit, A.shift_unit,
    Profile.overlap, x, y, one_mul]

/-- All equatorial inputs are worst cases. -/
theorem keep_lower (A : Profile m) {z : ℂ} (hz : ‖z‖ = 1) {v : SpinFiber} (hv : IsPure v) :
    (1 + A.overlap) / 2 ≤ score A keep z v := by
  rw [keep_score A hz]
  rw [IsPure, Fin.sum_univ_two] at hv
  have h := mul_nonneg (sub_nonneg.mpr A.overlap_le_one)
    (sq_nonneg (Complex.normSq (v 0) - Complex.normSq (v 1)))
  linear_combination h / 2 - (1 + A.overlap) *
    (Complex.normSq (v 0) + Complex.normSq (v 1) + 1) / 2 * hv

end TDCSG.SpinDoublet.Reference

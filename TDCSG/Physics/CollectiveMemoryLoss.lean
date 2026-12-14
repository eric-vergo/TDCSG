/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.CollectiveMemorySector
public import Mathlib.Analysis.Real.Sqrt

/-!
# Finite certificates for collective erasure codes

An all-odd alphabet determines a single erased letter from the survivors.
A weighted partition with the same feature averages in each class gives
scalar compression of every diagonal test in the feature span.
-/

@[expose] public noncomputable section

open scoped ComplexConjugate

namespace TDCSG.Physics.CollectiveMemory

/-- Distinct erased letters cannot give the same surviving list when both
original rows have odd multiplicity of every alphabet letter. -/
theorem erased_letter_eq_of_odd {X : Type*} [DecidableEq X] (a b : X) (u : List X)
    (ha : (a :: u).count a % 2 = 1) (hb : (b :: u).count a % 2 = 1) : a = b := by
  by_contra h
  have h' : b ≠ a := Ne.symm h
  simp [h'] at ha hb
  omega

variable {L X F : Type*} [Fintype X] [Fintype F]

/-- The error test on a diagonal in the separated row basis. -/
def diagonalGram (amplitude : L → X → ℂ) (cost : X → ℂ) (i j : L) : ℂ :=
  ∑ x, amplitude i x * conj (amplitude j x) * cost x

/-- Coherent amplitudes of a weighted class of rows. -/
def ofWeights (w : L → X → ℝ) : L → X → ℂ :=
  fun i x ↦ (Real.sqrt (w i x) : ℂ)

/-- Disjoint classes with identical feature averages compress each diagonal
in the feature span to the same scalar on every logical column. The constant
feature certifies normalization when the common average is one. -/
theorem diagonalGram_of_balanced [DecidableEq L] (feature : X → F → ℂ)
    (w : L → X → ℝ) (i₀ : L) (h₀ : ∀ i x, 0 ≤ w i x)
    (hd : ∀ i j, i ≠ j → ∀ x, w i x = 0 ∨ w j x = 0)
    (hbal : ∀ i f, ∑ x, (w i x : ℂ) * feature x f =
      ∑ x, (w i₀ x : ℂ) * feature x f)
    (coeff : F → ℂ) (i j : L) :
    diagonalGram (ofWeights w) (fun x ↦ ∑ f, feature x f * coeff f) i j =
      if i = j then ∑ f, (∑ x, (w i₀ x : ℂ) * feature x f) * coeff f else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    have hweight (x : X) :
        ofWeights w i x * conj (ofWeights w i x) = (w i x : ℂ) := by
      rw [ofWeights, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (h₀ i x)]
    simp only [diagonalGram, hweight, eq_self, ite_true]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [← hbal i f, Finset.sum_mul]
    simp only [mul_assoc]
  · simp only [diagonalGram, hij, ite_false]
    apply Finset.sum_eq_zero
    intro x _
    rcases hd i j hij x with hx | hx <;> simp [ofWeights, hx]

end TDCSG.Physics.CollectiveMemory

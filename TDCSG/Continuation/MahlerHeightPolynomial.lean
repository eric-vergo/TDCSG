/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MahlerBasic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.MvPolynomial

/-!
# Height of a bivariate polynomial value

Each evaluation is a linear map on the products of two lists of powers.
Consequently each degree contributes only once to the bound.
-/

@[expose] public section

noncomputable section

namespace TDCSG.Continuation.Mahler

open Height Polynomial

variable {K : Type*} [Field K] [NumberField K]

/-- The homogeneous coordinates `1, x, …, x^d`. -/
def powerTuple (d : ℕ) (x : K) : Fin (d + 1) → K := fun i ↦ x ^ i.val

private theorem powerTuple_ne_zero (d : ℕ) (x : K) : powerTuple d x ≠ 0 := by
  intro h
  simpa [powerTuple] using congrFun h 0

/-- Multiplication by either `x` or `1` generates all the powers at the next degree. -/
theorem logHeight_powerTuple_le (d : ℕ) (x : K) :
    logHeight (powerTuple d x) ≤ d * logHeight₁ x := by
  induction d with
  | zero =>
    have he : powerTuple 0 x = 1 := by
      ext i
      rw [show i = 0 by omega]
      simp [powerTuple]
    simp [he]
  | succ d ih =>
    let f : Fin (d + 2) → Fin (d + 1) × Fin 2 := Fin.cases (0, 1) (fun i ↦ (i, 0))
    let v : Fin (d + 1) × Fin 2 → K := fun p ↦ powerTuple d x p.1 * ![x, 1] p.2
    have he : powerTuple (d + 1) x = v ∘ f := by
      ext i
      cases i using Fin.cases with
      | zero => simp [powerTuple, f, v]
      | succ i => simp [powerTuple, f, v, pow_succ]
    have hne : ![x, (1 : K)] ≠ 0 := by
      intro h
      simpa using congrFun h 1
    rw [he]
    apply (logHeight_comp_le f v).trans
    rw [show logHeight v = logHeight (powerTuple d x) + logHeight ![x, (1 : K)] from
      logHeight_fun_mul_eq (powerTuple_ne_zero d x) hne, ← logHeight₁_eq_logHeight,
      Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left ih _

private theorem height_sum_le {ι : Type*} [Fintype ι] (i : ι) (w : ι → K) :
    ∃ c : ℝ, ∀ v : ι → K, v i = 1 → logHeight₁ (∑ j, w j * v j) ≤ c + logHeight v := by
  classical
  let A : Fin 2 × ι → K := fun p ↦ if p.1 = 0 then w p.2 else if p.2 = i then 1 else 0
  refine ⟨totalWeight K * Real.log (Nat.card ι) + logHeight A, fun v hv ↦ ?_⟩
  have he : ![∑ j, w j * v j, (1 : K)] = fun k ↦ ∑ j, A (k, j) * v j := by
    ext k
    fin_cases k <;> simp [A, ite_mul, hv]
  rw [logHeight₁_eq_logHeight, he]
  exact logHeight_linearMap_apply_le A v

/-- Bidegree controls the growth in the two arguments, with a constant depending on
the polynomial and the number field. -/
theorem logHeight_eval₂_le (K : Type*) [Field K] [NumberField K]
    {D E : ℕ} {P : (ℚ[X])[X]} (hP : P.natDegree ≤ E)
    (hcoeff : ∀ i, (P.coeff i).natDegree ≤ D) :
    ∃ c : ℝ, ∀ x y : K, logHeight₁ (P.eval₂ (aeval x).toRingHom y) ≤
      c + D * logHeight₁ x + E * logHeight₁ y := by
  let w : Fin (E + 1) × Fin (D + 1) → K :=
    fun p ↦ algebraMap ℚ K ((P.coeff p.1.val).coeff p.2.val)
  obtain ⟨c, hc⟩ := height_sum_le (0, 0) w
  refine ⟨c, fun x y ↦ ?_⟩
  let v : Fin (E + 1) × Fin (D + 1) → K :=
    fun p ↦ powerTuple E y p.1 * powerTuple D x p.2
  have he : P.eval₂ (aeval x).toRingHom y = ∑ j, w j * v j := by
    rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hP), ← Fin.sum_univ_eq_sum_range,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (P.coeff i.val).eval₂ (algebraMap ℚ K) x * y ^ i.val = _
    rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (hcoeff _)), ← Fin.sum_univ_eq_sum_range,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [w, v, powerTuple]
    ring
  rw [he]
  apply (hc v (by simp [v, powerTuple])).trans
  have hv : logHeight v = logHeight (powerTuple E y) + logHeight (powerTuple D x) :=
    logHeight_fun_mul_eq (powerTuple_ne_zero E y) (powerTuple_ne_zero D x)
  rw [hv, add_comm (logHeight _), add_assoc]
  exact add_le_add_right (add_le_add (logHeight_powerTuple_le ..) (logHeight_powerTuple_le ..)) _

end TDCSG.Continuation.Mahler

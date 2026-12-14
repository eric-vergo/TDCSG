/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.Ring

/-!
# Polynomial interpolation from blocks of vectors

A degree bound of `d` requires only `d` spanning blocks. In each block one
may make one choice or skip the block. The blocks need not coincide.
-/

@[expose] public section

open MvPolynomial

namespace TDCSG.Continuation.JetObstruction

noncomputable section

variable {K σ : Type*} [Field K]

private def shift (v : σ → K) : MvPolynomial σ K →+* MvPolynomial σ K :=
  eval₂Hom C (fun i ↦ X i + C (v i))

private theorem eval_shift (p : MvPolynomial σ K) (b v : σ → K) :
    eval b (shift v p) = eval (b + v) p := by
  have he : (eval b).comp (shift v) = eval (b + v) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [shift]
  exact DFunLike.congr_fun he p

/-- Taking one finite difference reduces every positive degree bound by one. -/
private theorem degree_sub (p : MvPolynomial σ K) (v : σ → K) {d : ℕ}
    (hd : p.totalDegree ≤ d + 1) : (shift v p - p).totalDegree ≤ d := by
  have hm (s : σ →₀ ℕ) (c : K) : ∀ n : ℕ, (monomial s c).totalDegree ≤ n + 1 →
      (shift v (monomial s c) - monomial s c).totalDegree ≤ n := by
    refine MvPolynomial.induction_on_monomial (motive := fun q : MvPolynomial σ K ↦
      ∀ n : ℕ, q.totalDegree ≤ n + 1 → (shift v q - q).totalDegree ≤ n) ?_ ?_ s c
    · intro a; simp [shift]
    · intro q i ih n hn
      by_cases hq : q = 0
      · simp [hq]
      rw [totalDegree_mul_of_isDomain hq (X_ne_zero _), totalDegree_X] at hn
      have hqn := Nat.le_of_succ_le_succ hn
      have he : shift v (q * X i) - q * X i =
          (shift v q - q) * (X i + C (v i)) + q * C (v i) := by
        rw [map_mul, show shift v (X i) = X i + C (v i) by simp [shift]]
        ring
      rw [he]
      apply (totalDegree_add ..).trans
      refine max_le ?_ ((totalDegree_mul ..).trans (by simpa using hqn))
      cases n with
      | zero =>
        have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hqn)
        rw [hc]
        simp [shift]
      | succ n =>
        apply (totalDegree_mul ..).trans
        exact Nat.add_le_add (ih n hqn) ((totalDegree_add ..).trans (by simp))
  rw [p.as_sum, map_sum, ← Finset.sum_sub_distrib]
  exact totalDegree_finsetSum_le fun s hs ↦ hm s _ d
    ((totalDegree_monomial_le s _).trans ((le_totalDegree hs).trans hd))

variable [CharZero K]

/-- A period of a polynomial gives a whole line of periods. -/
private theorem period_smul (p : MvPolynomial σ K) (v : σ → K)
    (hv : ∀ b, eval (b + v) p = eval b p) (t : K) (b : σ → K) :
    eval (b + t • v) p = eval b p := by
  let L : MvPolynomial σ K →+* Polynomial K := eval₂Hom Polynomial.C
    (fun i ↦ Polynomial.C (b i) + Polynomial.X * Polynomial.C (v i))
  have he (x : K) : (L p).eval x = eval (b + x • v) p := by
    have hl : (Polynomial.evalRingHom x).comp L = eval (b + x • v) := by
      apply MvPolynomial.ringHom_ext
      · intro i; simp [L]
      intro i
      suffices v i * x = x * v i by simpa [L] using this
      exact mul_comm _ _
    exact DFunLike.congr_fun hl p
  have hn (n : ℕ) : eval (b + (n : K) • v) p = eval b p := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, hv, ih]
  have hl : L p = Polynomial.C (eval b p) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono ?_
    rintro _ ⟨n, rfl⟩
    exact (he n).trans ((hn n).trans Polynomial.eval_C.symm)
  rw [← he t, hl, Polynomial.eval_C]

/-- Sums of zero or one vector from each of `d` spanning blocks, offset by
any base point, determine a polynomial of total degree at most `d`. -/
theorem eq_zero_of_blocks {d : ℕ} (p : MvPolynomial σ K) (b : σ → K)
    (B : Fin d → Set (σ → K)) (hd : p.totalDegree ≤ d)
    (hs : ∀ i, Submodule.span K (B i) = ⊤)
    (h : ∀ v : Fin d → σ → K, (∀ i, v i = 0 ∨ v i ∈ B i) →
      eval (b + ∑ i, v i) p = 0) : p = 0 := by
  induction d generalizing p with
  | zero =>
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd)
    have hz := h 0 (fun _ ↦ Or.inl rfl)
    rw [hc, eval_C] at hz
    rw [hc, hz, C_0]
  | succ d ih =>
    have hp (v : σ → K) (hv : v ∈ B 0) (x : σ → K) : eval (x + v) p = eval x p := by
      have he : shift v p - p = 0 := by
        apply ih _ (fun i ↦ B i.succ) (degree_sub p v hd) (fun i ↦ hs i.succ)
        intro w hw
        have hz (u : σ → K) (hu : u = 0 ∨ u ∈ B 0) :
            eval (b + (u + ∑ i, w i)) p = 0 := by
          have hh := h (Fin.cons u w) (Fin.cases (by simpa using hu)
            (fun i ↦ by simpa using hw i))
          simpa [Fin.sum_univ_succ] using hh
        rw [map_sub, eval_shift, add_assoc, add_comm (∑ i, w i) v, hz v (Or.inr hv),
          ← zero_add (∑ i, w i), hz 0 (Or.inl rfl), sub_zero]
      rw [← eval_shift, sub_eq_zero.mp he]
    have hall (v : σ → K) (hv : v ∈ Submodule.span K (B 0)) :
        ∀ x, eval (x + v) p = eval x p := by
      induction hv using Submodule.span_induction with
      | mem v hv => exact hp v hv
      | zero => simp
      | add u v _ _ hu hv => intro x; rw [← add_assoc, hv, hu]
      | smul a v _ hv => exact period_smul p v hv a
    let : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
    apply MvPolynomial.funext
    intro x
    have hx := hall (x - b) (by rw [hs]; trivial) b
    rw [add_sub_cancel] at hx
    rw [map_zero, hx]
    simpa using h 0 (fun _ ↦ Or.inl rfl)

end

end TDCSG.Continuation.JetObstruction

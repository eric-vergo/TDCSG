/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.MarkerRateFrame
import Mathlib.Tactic

/-! # A complete decoder with quadratic entanglement infidelity -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.MarkerRate

open PairedLoss.Examples

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- Project onto the ray of `u` and resolve the complement in ambient coordinates. -/
def ray (u : Z → ℂ) : Option Z → Z → ℂ
  | none => u
  | some z => fun i ↦ (if z = i then 1 else 0) - u i * conj (u z)

theorem ray_frame (u : Z → ℂ) (hu : ∑ z, conj (u z) * u z = 1) : Frame (ray u) := by
  intro i j
  rw [Fintype.sum_option]
  have he (z : Z) : ray u (some z) i * conj (ray u (some z) j) =
      (if z = i then (if i = j then 1 else 0) - conj (u j) * u i else 0) -
      (if z = j then u i * conj (u j) else 0) +
      u i * conj (u j) * (conj (u z) * u z) := by
    by_cases hi : z = i
    · subst z
      by_cases hj : i = j
      · subst j
        simp [ray]
        ring
      · simp [ray, hj]
        ring
    · by_cases hj : z = j
      · subst z
        simp [ray, hi]
        ring
      · simp [ray, hi, hj]
        ring
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hu,
    Fintype.sum_ite_eq']
  rw [ray]
  ring

/-- On a hit guess `t`, otherwise guess the opposite route. -/
def guess (t : Bool) (s : Option Z) : Bool := if s.isNone then t else !t

theorem miss_hit (u : Z → ℂ) (hu : ∑ z, conj (u z) * u z = 1) (t : Bool)
    (v : Bool → Z → ℂ) (hv : ∀ r, ∑ z, conj (v r z) * v r z = 1) :
    miss (ray u) (guess t) v t = 1 - prob u (v t) := by
  have h := (ray_frame u hu).total (v t) (hv t)
  rw [Fintype.sum_option, add_comm, ← eq_sub_iff_add_eq] at h
  cases t <;> simpa [miss, Fintype.sum_option, guess, ray] using h

theorem miss_other (u : Z → ℂ) (t : Bool) (v : Bool → Z → ℂ) :
    miss (ray u) (guess t) v (!t) = prob u (v (!t)) := by
  cases t <;> simp [miss, guess, ray]

omit [DecidableEq Z] in
theorem cross_prob (t : Bool) (v : Bool → Z → ℂ) :
    prob (v t) (v (!t)) = overlap v ^ 2 := by
  have he : ∑ z, conj (v true z) * v false z =
      conj (∑ z, conj (v false z) * v true z) := by simp [mul_comm]
  cases t
  · rfl
  · have h := congrArg (fun x : ℂ ↦ ‖x‖) he
    rw [Complex.norm_conj] at h
    simpa [prob, overlap] using h

/-- A complete decoder on the full joint register, including markers beyond
the span of the two signal vectors. It tests the more probable route's ray. -/
theorem upper (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    (v : Bool → Z → ℂ) (hv : ∀ r, ∑ z, conj (v r z) * v r z = 1) :
    ∃ d : Option Z × (Bool ⊕ Fin 27) → Matrix (Fin 10) (Z × Fin 27) ℂ,
      (∑ i, (d i)ᴴ * d i = 1) ∧
        infidelity lost kept a v encoder d = 9 / 50 * (pMin a * overlap v ^ 2) := by
  obtain ⟨t, ht⟩ : ∃ t : Bool, ‖a (!t)‖ ^ 2 = pMin a := by
    rcases le_total (‖a false‖ ^ 2) (‖a true‖ ^ 2) with h | h
    · exact ⟨true, (min_eq_left h).symm⟩
    · exact ⟨false, (min_eq_right h).symm⟩
  have hf := ray_frame (v t) (hv t)
  refine ⟨_, guess_complete hf (guess t), ?_⟩
  rw [guess_infidelity hf _ a ha v hv, ← ht]
  have hm := (miss_other (v t) t v).trans (cross_prob t v)
  have hh := miss_hit (v t) (hv t) t v hv
  rw [prob, hv, norm_one, one_pow, sub_self] at hh
  cases t <;> simp_all only [Fintype.sum_bool, Bool.not_true, Bool.not_false, mul_zero, add_zero,
    zero_add]

end TDCSG.Physics.MarkerRate

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.Attainment

/-!
# Rotations and cyclotomic translations

Reading a word from its last letter to its first keeps the translation
coefficients fixed except for at most one signed contribution at each step.
-/

@[expose] public section

open Metric TDCSG.Letter

namespace TDCSG.Continuation

/-- The displacement of a left inverse followed by a right turn, rotated by
the indicated power of the common phase. -/
noncomputable def translationVector (n : ℕ) (j : Fin n) : ℂ :=
  a.factor n ^ j.val * (2 * (1 - a.factor n))

theorem norm_translationVector_le (n : ℕ) (j : Fin n) : ‖translationVector n j‖ ≤ 4 := by
  rw [translationVector, norm_mul, norm_pow, norm_factor, one_pow, one_mul, norm_mul,
    Complex.norm_two]
  have h := norm_sub_le (1 : ℂ) (a.factor n)
  rw [norm_one, norm_factor] at h
  linarith

namespace NormalForm

variable {n : ℕ} {x : ℂ} {r : ℝ}

private noncomputable def turn (n k : ℕ) (z : ℂ) : ℂ := a.factor n ^ k * (z + 1) - 1

private theorem turn_norm (n k : ℕ) (x : ℂ) : ‖turn n k x‖ ≤ ‖x‖ + 2 := by
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_pow, norm_factor, one_pow, one_mul, norm_one]
  have h := norm_add_le x 1
  rw [norm_one] at h
  linarith

private theorem turn_active (n k : ℕ) (hx : ‖x‖ + 1 ≤ r) : Active n r (turn n k) x := by
  have aux (m : ℕ) (z : ℂ) (hz : dist z a.center ≤ r) :
      Active n r (turn n m) z := by
    induction m generalizing z with
    | zero =>
      refine ⟨[], ?_, trivial⟩
      funext y
      simp [globalWord, turn]
    | succ m ih =>
      have h : Active n r (a.glob n) z := ⟨[a], rfl, hz, hz, trivial⟩
      have he : turn n (m + 1) = turn n m ∘ a.glob n := by
        funext y
        simp only [Function.comp_apply, turn, Letter.glob, Letter.center, leftCenter, pow_succ]
        ring
      rw [he]
      exact h.comp (ih _ (by rwa [Letter.dist_glob]))
  apply aux
  rw [Letter.center, leftCenter, dist_eq_norm, sub_neg_eq_add]
  exact (norm_add_le _ _).trans (by rwa [norm_one])

private theorem phase_inv (n : ℕ) : a.factor n * aInv.factor n = 1 := by
  rw [factor, factor, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private theorem phase_pow (hn : 4 ≤ n) : a.factor n ^ (n - 1) = aInv.factor n := by
  have h : a.factor n ^ (n - 1) * a.factor n = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    exact exp_rotationAngle_pow_self (by omega)
  rw [← mul_one (a.factor n ^ _), ← phase_inv n, ← mul_assoc, h, one_mul]

private theorem add_vector (hn : 4 ≤ n) (b : Fin n → ℤ) (k : ℕ) (m : ℤ) :
    ∃ c : Fin n → ℤ, ∑ j, (c j : ℂ) * translationVector n j =
      ∑ j, (b j : ℂ) * translationVector n j +
        (m : ℂ) * (a.factor n ^ k * (2 * (1 - a.factor n))) := by
  let i : Fin n := ⟨k % n, Nat.mod_lt k (by omega)⟩
  refine ⟨fun j ↦ b j + if j = i then m else 0, ?_⟩
  simp only [Int.cast_add, add_mul, Finset.sum_add_distrib, Int.cast_ite, Int.cast_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [pow_eq_pow_mod k (show a.factor n ^ n = 1 from exp_rotationAngle_pow_self (by omega))]
  rfl

private theorem normal (hn : 4 ≤ n) (w : List Letter) :
    ∃ (k : ℕ) (c : Fin n → ℤ), ∀ z, globalWord n w z =
      turn n k z + ∑ j, (c j : ℂ) * translationVector n j := by
  induction w with
  | nil => exact ⟨0, fun _ ↦ 0, by simp [turn, globalWord]⟩
  | cons l w ih =>
    obtain ⟨k, c, he⟩ := ih
    cases l with
    | a =>
      refine ⟨k + 1, c, fun z ↦ ?_⟩
      rw [globalWord, he, turn, turn, Letter.glob, Letter.center, leftCenter, pow_succ]
      ring
    | aInv =>
      refine ⟨k + (n - 1), c, fun z ↦ ?_⟩
      rw [globalWord, he, turn, turn, Letter.glob, Letter.center, leftCenter, pow_add, phase_pow hn]
      ring
    | b =>
      obtain ⟨d, hd⟩ := add_vector hn c k 1
      refine ⟨k + 1, d, fun z ↦ ?_⟩
      rw [globalWord, he, turn, turn, Letter.glob, Letter.center, rightCenter, pow_succ, hd,
        show b.factor n = a.factor n from rfl, Int.cast_one]
      ring
    | bInv =>
      obtain ⟨d, hd⟩ := add_vector hn c (k + (n - 1)) (-1)
      refine ⟨k + (n - 1), d, fun z ↦ ?_⟩
      rw [globalWord, he, turn, turn, Letter.glob, Letter.center, rightCenter, hd, pow_add,
        phase_pow hn, show bInv.factor n = aInv.factor n from rfl, Int.cast_neg, Int.cast_one]
      linear_combination -2 * a.factor n ^ k * phase_inv n

end NormalForm

open NormalForm

/-- A rotation about the left centre followed by an integral sum of elementary
translations, with a word realizing the rotation near the seed. -/
theorem exists_normalForm {n : ℕ} (hn : 4 ≤ n) (w : List Letter) (x : ℂ) :
    ∃ (u : List Letter) (b : Fin n → ℤ), wordCost n u x ≤ ‖x‖ + 1 ∧
      ‖globalWord n u x‖ ≤ ‖x‖ + 2 ∧
      ∀ z, globalWord n w z = globalWord n u z + ∑ j, (b j : ℂ) * translationVector n j := by
  obtain ⟨k, c, he⟩ := normal hn w
  obtain ⟨u, hu, hv⟩ := turn_active n k (x := x) le_rfl
  refine ⟨u, c, (wordCost_le_iff (by positivity)).mpr hv, ?_⟩
  rw [hu]
  exact ⟨turn_norm n k x, he⟩

private theorem positive_translation {n : ℕ} (hn : 4 ≤ n) (j : Fin n) {x : ℂ} {r : ℝ}
    (hx : ‖x‖ + 12 ≤ r) : Active n r (fun z ↦ z + translationVector n j) x := by
  let T := turn n (n - j.val)
  let U := turn n (n - 1)
  have ht (z : ℂ) : ‖T z‖ ≤ ‖z‖ + 2 := turn_norm _ _ _
  have hu (z : ℂ) : ‖U z‖ ≤ ‖z‖ + 2 := turn_norm _ _ _
  have h₁ : Active n r T x := turn_active _ _ (by linarith)
  have h₂ : Active n r U (T x) := turn_active _ _ (by linarith [ht x])
  have hd : dist (U (T x)) b.center ≤ r := by
    rw [Letter.center, rightCenter, dist_eq_norm]
    apply (norm_sub_le _ _).trans
    rw [norm_one]
    linarith [hu (T x), ht x]
  have h₃ : Active n r (b.glob n) (U (T x)) := ⟨[b], rfl, hd, hd, trivial⟩
  have hb (z : ℂ) : b.glob n (U z) = z + 2 * (1 - a.factor n) := by
    unfold U turn
    rw [phase_pow hn, Letter.glob, Letter.center, rightCenter,
      show b.factor n = a.factor n from rfl]
    linear_combination (z + 1) * phase_inv n
  have h₄ : Active n r (turn n j.val) (b.glob n (U (T x))) := by
    apply turn_active
    rw [hb]
    have h := norm_sub_le (1 : ℂ) (a.factor n)
    rw [norm_factor, norm_one] at h
    have h' := norm_add_le (T x) (2 * (1 - a.factor n))
    rw [norm_mul, Complex.norm_two] at h'
    linarith [ht x]
  have he : (fun z ↦ z + translationVector n j) = (turn n j.val ∘ b.glob n) ∘ U ∘ T := by
    funext z
    simp only [Function.comp_apply, hb]
    have h : a.factor n ^ j.val * a.factor n ^ (n - j.val) = 1 := by
      rw [← pow_add, Nat.add_sub_of_le j.isLt.le]
      exact exp_rotationAngle_pow_self (by omega)
    unfold translationVector T turn
    linear_combination -(z + 1) * h
  rw [he]
  exact (h₁.comp h₂).comp (h₃.comp h₄)

/-- Both signs of every rotated displacement are active with a uniform margin,
independent of the rotation exponent. -/
theorem active_translationVector {n : ℕ} (hn : 4 ≤ n) (j : Fin n) {x : ℂ} {r : ℝ}
    (hx : ‖x‖ + 16 ≤ r) :
    Active n r (fun z ↦ z + translationVector n j) x ∧
    Active n r (fun z ↦ z - translationVector n j) x := by
  refine ⟨positive_translation hn j (by linarith), ?_⟩
  have h := positive_translation hn j (x := x - translationVector n j) (r := r)
    (by linarith [norm_sub_le x (translationVector n j), norm_translationVector_le n j])
  obtain ⟨f, hf, he, _⟩ := h.exists_inverse
  have he' : f = fun z ↦ z - translationVector n j := by
    funext z
    simpa using he (z - translationVector n j)
  simpa [he'] using hf

end TDCSG.Continuation

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ThermalCoverDisk
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Polynomial tensor readings of logistic probes

The chart can be any infinite set missing the poles. One factor is one
scalar reading on the common input. Addition is free. Multiplication
adds the required number of parallel copies.
-/

@[expose] public section

namespace TDCSG.Continuation.ThermalTensor

open Polynomial ThermalCover

noncomputable section

/-- Common denominator for the two directions. Setting the scale to
zero removes the second direction. -/
def frame (r : ℂ) (m : ℕ) : ℂ[X] := (1 + X ^ m) * (1 + C r * X ^ m)

/-- At most `d` factors in every term. The two inverse widths in the
chosen coordinate are one and `m`. The optional opposite directions
have complemented gains `r` and `t` in odds coordinates. -/
inductive Reads (s : Set ℂ) (r t : ℂ) (m : ℕ) : ℕ → (ℂ → ℂ) → Prop
  | const (a : ℂ) (d : ℕ) : Reads s r t m d (fun _ ↦ a)
  | slow (a : ℂ) (ha : a = 1 ∨ a = r) : Reads s r t m 1 (fun x ↦ fermi (a * x))
  | fast (a : ℂ) (ha : a = 1 ∨ a = t) : Reads s r t m 1 (fun x ↦ fermi (a * x ^ m))
  | add {d : ℕ} {f g : ℂ → ℂ} (hf : Reads s r t m d f) (hg : Reads s r t m d g) :
      Reads s r t m d (fun x ↦ f x + g x)
  | mul {d e : ℕ} {f g : ℂ → ℂ} (hf : Reads s r t m d f) (hg : Reads s r t m e g) :
      Reads s r t m (d + e) (fun x ↦ f x * g x)
  | congr {d : ℕ} {f g : ℂ → ℂ} (hf : Reads s r t m d f) (h : Set.EqOn f g s) :
      Reads s r t m d g

/-- Regularity of all readings on the observed chart. -/
def Regular (s : Set ℂ) (r t : ℂ) (m : ℕ) : Prop :=
  ∀ x ∈ s, (frame r 1).eval x ≠ 0 ∧ (frame t m).eval x ≠ 0

/-- Arithmetic test for a budget of `d + 1` factors. -/
def Gap (p : ℂ[X]) (r : ℂ) (m d : ℕ) : Prop :=
  ∀ j, d * (frame r 1).natDegree < j → j < m → (p * frame r 1 ^ d).coeff j = 0

/-- The alternating periodic kernel with first block `p`. -/
def target (p : ℂ[X]) (m : ℕ) (x : ℂ) : ℂ := p.eval x / (1 + x ^ m)

variable {s : Set ℂ} {r t : ℂ} {m d : ℕ} {p : ℂ[X]}

theorem frame_ne (r : ℂ) {n : ℕ} (hn : n ≠ 0) : frame r n ≠ 0 := by
  intro h
  have := congrArg (eval 0) h
  simp [frame, hn] at this

@[simp] theorem frame_plain : frame 0 1 = 1 + X := by simp [frame]

@[simp] theorem degree_plain : (frame 0 1).natDegree = 1 := by simp

theorem degree_two (hr : r ≠ 0) : (frame r 1).natDegree = 2 := by
  have h : (1 + C r * X).natDegree = 1 := by simp [hr]
  have h' : 1 + C r * X ≠ 0 := by
    intro he
    simp [he] at h
  rw [frame, pow_one, natDegree_mul (by simpa using frame_ne 0 (n := 1) one_ne_zero) h', h]
  simp

private theorem bounds (r : ℂ) :
    (C 1 * X * (1 + C r * X)).natDegree ≤ (frame r 1).natDegree ∧
    (C r * X * (1 + X)).natDegree ≤ (frame r 1).natDegree := by
  by_cases h : r = 0
  · simp [h]
  rw [degree_two h]
  constructor <;> compute_degree!

/-- In the common denominator, every term using a fast reading supplies
both `X^m` from the numerator and one unused slow denominator. -/
theorem Reads.clear {f : ℂ → ℂ} (hf : Reads s r t m d f) (hs : Regular s r t m) :
    ∃ P Q : ℂ[X], P.natDegree ≤ d * (frame r 1).natDegree ∧
      ∀ x ∈ s, f x * ((frame r 1).eval x * (frame t m).eval x) ^ d =
        (P * frame t m ^ d + X ^ m * frame r 1 * Q).eval x := by
  induction hf with
  | const a d =>
    refine ⟨C a * frame r 1 ^ d, 0, natDegree_mul_le.trans ?_, ?_⟩
    · simp [natDegree_pow]
    · intro x _
      simp [mul_pow, mul_assoc]
  | slow a ha =>
    rcases ha with ha | ha <;> subst a
    · refine ⟨_, 0, (bounds r).1.trans (by simp), ?_⟩
      intro x hx
      have h := (hs x hx).1
      simp [frame] at h
      simp [fermi, frame]
      field_simp [h.1, h.2]
    · refine ⟨_, 0, (bounds r).2.trans (by simp), ?_⟩
      intro x hx
      have h := (hs x hx).1
      simp [frame] at h
      simp [fermi, frame]
      field_simp [h.1, h.2]
  | fast a ha =>
    rcases ha with ha | ha <;> subst a
    · refine ⟨0, 1 + C t * X ^ m, by simp, ?_⟩
      intro x hx
      have h := (hs x hx).2
      simp [frame] at h
      simp [fermi, frame]
      field_simp [h.1, h.2]
    · refine ⟨0, C t * (1 + X ^ m), by simp, ?_⟩
      intro x hx
      have h := (hs x hx).2
      simp [frame] at h
      simp [fermi, frame]
      field_simp [h.1, h.2]
  | add _ _ ih ik =>
    obtain ⟨P, Q, hP, h⟩ := ih
    obtain ⟨A, B, hA, k⟩ := ik
    refine ⟨P + A, Q + B, (natDegree_add_le _ _).trans (max_le hP hA), ?_⟩
    intro x hx
    rw [add_mul, h x hx, k x hx]
    simp only [eval_add, eval_mul]
    ring
  | @mul d e f g _ _ ih ik =>
    obtain ⟨P, Q, hP, h⟩ := ih
    obtain ⟨A, B, hA, k⟩ := ik
    refine ⟨P * A, Q * (A * frame t m ^ e + X ^ m * frame r 1 * B) +
      P * frame t m ^ d * B, natDegree_mul_le.trans ?_, ?_⟩
    · rw [add_mul]
      exact Nat.add_le_add hP hA
    intro x hx
    rw [pow_add, mul_mul_mul_comm, h x hx, k x hx, pow_add]
    simp only [eval_add, eval_mul]
    ring
  | congr _ h ih =>
    obtain ⟨P, Q, hP, k⟩ := ih
    exact ⟨P, Q, hP, fun x hx ↦ by rw [← h hx, k x hx]⟩


private theorem fast_dvd (t : ℂ) (m d : ℕ) : (X : ℂ[X]) ^ m ∣ frame t m ^ d - 1 := by
  have h : (X : ℂ[X]) ^ m ∣ frame t m - 1 := by
    refine ⟨1 + C t * (1 + X ^ m), ?_⟩
    unfold frame
    ring
  simpa using h.trans (sub_dvd_pow_sub_pow _ _ d)

/-- Necessity of the coefficient test. The fast probe with complementary
gain `t` is allowed in every monomial, even though synthesis will omit it. -/
theorem Reads.gap (hs : s.Infinite) (hreg : Regular s r t m)
    (hc : IsCoprime (frame r 1) (frame t m))
    (hf : Reads s r t m (d + 1) (target p m)) : Gap p r m d := by
  obtain ⟨P, Q, hP, h⟩ := hf.clear hreg
  let D := frame r 1
  let B := frame t m
  have hD : D ≠ 0 := frame_ne _ one_ne_zero
  have he : P * B ^ (d + 1) =
      D * (p * (1 + C t * X ^ m) * D ^ d * B ^ d - X ^ m * Q) := by
    apply eq_of_infinite_eval_eq
    refine hs.mono ?_
    intro x hx
    have hn := (hreg x hx).2
    simp only [frame, eval_mul, eval_pow, eval_add, eval_one, eval_C, eval_X,
      ne_eq, mul_eq_zero, not_or] at hn
    change eval x _ = eval x _
    have h' := h x hx
    simp only [target, eval_add, eval_mul, eval_pow, eval_X, pow_succ, mul_pow] at h'
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_sub, eval_C, eval_one, pow_succ, D, B]
    rw [eq_sub_iff_add_eq.mpr h'.symm]
    rw [show (frame t m).eval x = (1 + x ^ m) * (1 + t * x ^ m) by simp [frame]]
    field_simp [hn.1]
  have hd : D ∣ P * B ^ (d + 1) := ⟨_, he⟩
  obtain ⟨A, rfl⟩ := hc.pow_right.dvd_of_dvd_mul_right hd
  have hA : A.natDegree ≤ d * D.natDegree := by
    by_cases hA : A = 0
    · simp [hA]
    rw [natDegree_mul hD hA, add_mul, one_mul] at hP
    change D.natDegree + A.natDegree ≤ d * D.natDegree + D.natDegree at hP
    omega
  rw [mul_assoc] at he
  have ha := mul_left_cancel₀ hD he
  have hdvd : X ^ m ∣ p * D ^ d - A := by
    obtain ⟨u, hu⟩ := fast_dvd t m d
    obtain ⟨v, hv⟩ := fast_dvd t m (d + 1)
    refine ⟨A * v + Q - p * D ^ d * (u + C t * B ^ d), ?_⟩
    change B ^ d - 1 = _ at hu
    change B ^ (d + 1) - 1 = _ at hv
    linear_combination A * hv - p * D ^ d * hu - ha
  intro j hj hm
  have hj' := X_pow_dvd_iff.mp hdvd j hm
  rwa [coeff_sub, coeff_eq_zero_of_natDegree_lt (hA.trans_lt hj), sub_zero] at hj'

end

end TDCSG.Continuation.ThermalTensor

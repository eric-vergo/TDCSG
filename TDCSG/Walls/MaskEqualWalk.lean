/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MaskPowerBound
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Sums over sets of prescribed size

A nonempty finite set differs from each of its nontrivial translates.
Moving one point between these sets controls the second differences of
the largest possible sums at consecutive sizes.
-/

namespace TDCSG.Walls.MaskEqual

open Finset

/-- A nonempty finite set gains a point under any nonzero translation. -/
public theorem moves {s : Finset ℂ} (hs : s.Nonempty) {a : ℂ} (ha : a ≠ 0) :
    ∃ y ∈ s.image (· + a), y ∉ s := by
  by_contra! h
  have hinj : Function.Injective (· + a) := fun _ _ he ↦ add_right_cancel he
  have he : s.image (· + a) = s := eq_of_subset_of_card_le h
    (card_image_of_injective s hinj).ge
  have ht := sum_image (f := id) (s := s) hinj.injOn
  rw [he] at ht
  simp only [id_eq, sum_add_distrib, sum_const, nsmul_eq_mul] at ht
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne') ha)
    (add_left_cancel (ht.symm.trans (add_zero _).symm))

private theorem interpolate {p M d : ℝ} (hd : 0 ≤ d)
    (h : ∀ n : ℕ, n * p ≤ M + ((n : ℝ) ^ 3 - n) * d / 6)
    {t : ℝ} (ht : 0 ≤ t) : t * p ≤ M + t ^ 3 * d / 6 := by
  let n := ⌊t⌋₊
  let r := t - n
  have hr : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le ht)
  have hr' : 0 ≤ 1 - r := by
    dsimp only [r, n]
    linarith only [Nat.lt_floor_add_one t]
  have h₀ := mul_le_mul_of_nonneg_left (h n) hr'
  have h₁ := mul_le_mul_of_nonneg_left (h (n + 1)) hr
  rw [Nat.cast_succ] at h₁
  have h₂ : 0 ≤ ((n : ℝ) * (3 * (r - 1 / 2) ^ 2 + 1 / 4) + r ^ 3) * d := by positivity
  rw [show t = (n : ℝ) + r by unfold r; ring]
  linarith only [h₀, h₁, h₂]

/-- The shift may depend on the whole test set. No uniform lower bound
on its length is needed. -/
public theorem transfer {f : ℂ → ℝ} {d M : ℝ} (hs : Summable f) (h₀ : ∀ z, 0 ≤ f z)
    (hm : (∑' z, f z) ≤ M) (hd : 0 ≤ d)
    (hf : ∀ s : Finset ℂ, ∃ a : ℂ, a ≠ 0 ∧
      (∑ z ∈ s, f z) ≤ s.card * d + ∑ z ∈ s, f (z + a)) (x : ℂ) :
    f x ^ 3 ≤ 9 / 8 * d * M ^ 2 := by
  let S (n : ℕ) := ⨆ s : {s : Finset ℂ // s.card = n}, ∑ z ∈ s.val, f z
  have hne (n : ℕ) : Nonempty {s : Finset ℂ // s.card = n} :=
    (exists_card_eq n).elim fun s h ↦ ⟨s, h⟩
  have hbound (n : ℕ) (s : {s : Finset ℂ // s.card = n}) : (∑ z ∈ s.val, f z) ≤ M :=
    (hs.sum_le_tsum s.val (fun i _ ↦ h₀ i)).trans hm
  have hS (n : ℕ) (s : Finset ℂ) (h : s.card = n) : (∑ z ∈ s, f z) ≤ S n :=
    le_ciSup (f := fun t : {t : Finset ℂ // t.card = n} ↦ ∑ z ∈ t.val, f z)
      ⟨M, by rintro _ ⟨t, rfl⟩; exact hbound n t⟩ ⟨s, h⟩
  have hstep (n : ℕ) : S (n + 1) ≤ (S n + S (n + 2) + (n + 1 : ℝ) * d) / 2 := by
    let := hne (n + 1)
    apply ciSup_le
    rintro ⟨s, hcard⟩
    obtain ⟨a, ha, h⟩ := hf s
    obtain ⟨y, hy, hy'⟩ := moves (card_pos.mp (by omega : 0 < s.card)) ha
    have hinj : Function.Injective (· + a) := fun _ _ he ↦ add_right_cancel he
    have h₁ := hS (n + 2) (insert y s) (by rw [card_insert_of_notMem hy', hcard])
    have h₂ := hS n ((s.image (· + a)).erase y)
      (by rw [card_erase_of_mem hy, card_image_of_injective _ hinj, hcard]; omega)
    have h₃ := sum_erase_add _ f hy
    rw [sum_image hinj.injOn] at h₃
    rw [sum_insert hy'] at h₁
    rw [hcard, Nat.cast_succ] at h
    dsimp only
    linarith only [h, h₁, h₂, h₃]
  have hzero : S 0 = 0 := by
    refine le_antisymm ?_ (by simpa using hS 0 ∅ rfl)
    let := hne 0
    apply ciSup_le
    rintro ⟨s, h⟩
    simp [card_eq_zero.mp h]
  have hdiff (n : ℕ) : f x ≤ S (n + 1) - S n + n * (n + 1 : ℝ) * d / 2 := by
    induction n with
    | zero => simpa [hzero] using hS 1 {x} rfl
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith only [ih, hstep n]
  have hsum (n : ℕ) : n * f x ≤ S n + ((n : ℝ) ^ 3 - n) * d / 6 := by
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith only [ih, hdiff n]
  by_cases hx : f x = 0
  · rw [hx, zero_pow (by decide : (3 : ℕ) ≠ 0)]
    positivity
  have hp := lt_of_le_of_ne (h₀ x) (Ne.symm hx)
  have hM := hp.trans_le ((hs.le_tsum x (fun i _ ↦ h₀ i)).trans hm)
  have h := interpolate (p := f x) (M := M) hd (fun n ↦
    (hsum n).trans (add_le_add (by let := hne n; exact ciSup_le (hbound n)) le_rfl))
    (t := 3 * M / (2 * f x)) (by positivity)
  field_simp at h
  linarith only [h]

end TDCSG.Walls.MaskEqual

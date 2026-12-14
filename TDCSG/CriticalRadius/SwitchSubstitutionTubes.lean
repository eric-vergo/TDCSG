/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite obstruction to covering substitution endpoints by tubes

Two embeddings with distinct expansion rates can send nested substitution
endpoints to a sequence of the form `(a ^ i, b ^ i)`. After blocking, every
late sample of size `2 * M + 1` escapes a cover by `M` strips of fixed width,
even when the directions can vary with the sample.
-/

public section

open Finset

namespace TDCSG.CriticalRadius.SwitchSubstitution

variable {a b B u v : ℝ} {i j k : ℕ}

private theorem gap (ha : 4 ≤ a) (hij : i < j) : 4 * a ^ i ≤ a ^ j := by
  have h : 1 ≤ a := by linarith
  have he := pow_le_pow_right₀ h (show i + 1 ≤ j from hij)
  rw [pow_succ'] at he
  exact (mul_le_mul_of_nonneg_right ha (pow_nonneg (zero_le_one.trans h) _)).trans he

private theorem split_gap (ha : 4 ≤ a) (hb : 4 * a ≤ b) (hjk : j < k) :
    4 * a ^ k * b ^ j ≤ a ^ j * b ^ k := by
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := by linarith
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hjk
  have he : 4 * a ^ (d + 1) ≤ b ^ (d + 1) := by
    have hm := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (show 1 ≤ d + 1 by omega))
      (pow_nonneg ha₀.le (d + 1))
    rw [pow_one, ← mul_pow] at hm
    exact hm.trans (pow_le_pow_left₀ (by positivity) hb _)
  rw [show k = j + (d + 1) by omega, pow_add a j, pow_add b j]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ a ^ j * b ^ j by positivity)]

private theorem det_bound {x y X Y L : ℝ} (hB : 0 ≤ B)
    (hx : |x| ≤ L) (hy : |y| ≤ L) (hX : |X| ≤ L) (hY : |Y| ≤ L)
    (hn : |u| = 1 ∨ |v| = 1) (h₁ : |u * x + v * y| ≤ B) (h₂ : |u * X + v * Y| ≤ B) :
    x * Y - X * y ≤ 2 * B * L := by
  have haux {s t : ℝ} (hs : |s| ≤ L) (ht : |t| ≤ L) :
      |(u * x + v * y) * s - (u * X + v * Y) * t| ≤ 2 * B * L := by
    apply (abs_sub ..).trans
    rw [abs_mul, abs_mul]
    linarith only [mul_le_mul h₁ hs (abs_nonneg _) hB, mul_le_mul h₂ ht (abs_nonneg _) hB]
  apply (le_abs_self _).trans
  rcases hn with hu | hv
  · have h := haux hY hy
    rw [show (u * x + v * y) * Y - (u * X + v * Y) * y =
      u * (x * Y - X * y) by ring, abs_mul, hu, one_mul] at h
    exact h
  · have h := haux hX hx
    rw [show (u * x + v * y) * X - (u * X + v * Y) * x =
      -(v * (x * Y - X * y)) by ring, abs_neg, abs_mul, hv, one_mul] at h
    exact h

/-- Any strip containing three different samples has projected diameter
at least one eighth of the smaller coordinate of the middle sample. -/
theorem triple_width (ha : 4 ≤ a) (hb : 4 * a ≤ b) (hB : 0 ≤ B)
    (hij : i < j) (hjk : j < k) (hn : |u| = 1 ∨ |v| = 1)
    (h₁ : |u * (a ^ j - a ^ i) + v * (b ^ j - b ^ i)| ≤ B)
    (h₂ : |u * (a ^ k - a ^ i) + v * (b ^ k - b ^ i)| ≤ B) :
    a ^ j ≤ 8 * B := by
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := by linarith
  have haux {t : ℝ} {m : ℕ} (ht : 4 ≤ t) (htb : t ≤ b) (him : i < m) (hm : m ≤ k) :
      |t ^ m - t ^ i| ≤ b ^ k := by
    have ht₀ : 0 ≤ t := by linarith
    rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_right₀ (by linarith : 1 ≤ t) him.le))]
    exact (sub_le_self _ (pow_nonneg ht₀ _)).trans ((pow_le_pow_left₀ ht₀ htb m).trans
      (pow_le_pow_right₀ (by linarith) hm))
  have hab : a ≤ b := by linarith
  have hb₄ : 4 ≤ b := ha.trans hab
  have hik := hij.trans hjk
  have hd := det_bound hB (haux ha hab hij hjk.le)
    (haux hb₄ le_rfl hij hjk.le) (haux ha hab hik le_rfl) (haux hb₄ le_rfl hik le_rfl)
    hn h₁ h₂
  have hx := gap ha hij
  have hy := gap hb₄ hik
  have hxy := mul_le_mul (show 3 * a ^ j ≤ 4 * (a ^ j - a ^ i) by linarith)
    (show 3 * b ^ k ≤ 4 * (b ^ k - b ^ i) by linarith) (by positivity)
    (by linarith [show 0 < a ^ i by positivity])
  have hyx := mul_le_mul (sub_le_self (a ^ k) (pow_nonneg ha₀.le i))
    (sub_le_self (b ^ j) (pow_nonneg hb₀.le i))
    (sub_nonneg.mpr (pow_le_pow_right₀ (by linarith : 1 ≤ b) hij.le)) (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < b ^ k by positivity)
  linarith only [hd, hxy, hyx, split_gap ha hb hjk, show 0 < a ^ j * b ^ k by positivity]

/-- For arbitrary colors and normalized strip normals, two points of one
color break the prescribed diameter bound in a finite tail window. -/
theorem escape_strips {N M : ℕ} (ha : 4 ≤ a) (hb : 4 * a ≤ b) (hB : 0 ≤ B)
    (hN : 8 * B < a ^ N) (color : ℕ → Fin M) (u v : Fin M → ℝ)
    (hn : ∀ t, |u t| = 1 ∨ |v t| = 1) :
    ∃ i ∈ Icc N (N + 2 * M), ∃ j ∈ Icc N (N + 2 * M), color i = color j ∧
      B < |u (color i) * (a ^ j - a ^ i) + v (color i) * (b ^ j - b ^ i)| := by
  let S := Icc N (N + 2 * M)
  obtain ⟨t, _, ht⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := S) (t := univ) (n := 2) (f := color) (fun _ _ ↦ mem_univ _)
    (by simp only [card_univ, Fintype.card_fin, S, Nat.card_Icc]; omega)
  let A := S.filter fun i ↦ color i = t
  let f := A.orderEmbOfFin rfl
  let i : Fin A.card := ⟨0, by change 2 < A.card at ht; omega⟩
  let j : Fin A.card := ⟨1, by change 2 < A.card at ht; omega⟩
  let k : Fin A.card := ⟨2, ht⟩
  have hm (l : Fin A.card) : f l ∈ S ∧ color (f l) = t :=
    mem_filter.mp (A.orderEmbOfFin_mem rfl l)
  have hij : f i < f j := f.strictMono (show i < j by exact Nat.zero_lt_one)
  have hjk : f j < f k := f.strictMono (show j < k by exact Nat.lt_succ_self 1)
  by_contra! h
  have h₁ := h (f i) (hm i).1 (f j) (hm j).1 ((hm i).2.trans (hm j).2.symm)
  have h₂ := h (f i) (hm i).1 (f k) (hm k).1 ((hm i).2.trans (hm k).2.symm)
  exact (hN.trans_le (pow_le_pow_right₀ (by linarith : 1 ≤ a)
    (mem_Icc.mp (hm j).1).1)).not_ge (triple_width ha hb hB hij hjk (hn _) h₁ h₂)

end TDCSG.CriticalRadius.SwitchSubstitution

end

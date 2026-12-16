/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.TriangleUniformAngle
public import TDCSG.Walls.TriangleUniformQuadratic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Uniform quadratic stability at independent addresses
-/

@[expose] public section

namespace TDCSG.Walls.TriangleUniform

open TriangleFilter Finset AddMonoidAlgebra
open scoped ComplexConjugate

noncomputable section

variable {u v w p q : ℂ} {f : ℂ → ℂ} {M ε K : ℝ}

/-- On successive levels of the translation lattice the largest available
value falls by at most one residual, in units of the leading weight. -/
theorem levels (hd : ‖v‖ + ‖w‖ ≤ ‖u‖)
    (he : ∀ z, ‖u * f z + v * f (z + p) + w * f (z + q)‖ ≤ ε) (x : ℂ) (n : ℕ) :
    ∃ i : Index, i.1 + i.2 = n ∧
      ‖u‖ * ‖f x‖ ≤ ‖u‖ * ‖f (x + address p q i)‖ + n * ε := by
  induction n with
  | zero => exact ⟨(0, 0), by simp, by simp [address]⟩
  | succ n ih =>
    obtain ⟨i, hi, hx⟩ := ih
    let z := x + address p q i
    let R := max ‖f (z + p)‖ ‖f (z + q)‖
    have hR : 0 ≤ R := (norm_nonneg _).trans (le_max_left ..)
    have h : ‖u‖ * ‖f z‖ ≤ ε + ‖u‖ * R := by
      have hh := norm_le_norm_add_norm_sub
        (u * f z + v * f (z + p) + w * f (z + q)) (u * f z)
      rw [norm_mul, add_assoc, add_sub_cancel_left] at hh
      apply hh.trans
      refine add_le_add (by simpa only [add_assoc] using he z) ((norm_add_le _ _).trans ?_)
      rw [norm_mul, norm_mul]
      apply le_trans _ (mul_le_mul_of_nonneg_right hd hR)
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (le_max_right ..) (norm_nonneg _))
    have hx' : ‖u‖ * ‖f x‖ ≤ ‖u‖ * R + ((n + 1 : ℕ) : ℝ) * ε := by
      change _ ≤ ‖u‖ * ‖f z‖ + _ at hx
      push_cast
      linarith
    unfold R at hx'
    rcases le_total ‖f (z + p)‖ ‖f (z + q)‖ with hq | hp
    · rw [max_eq_right hq] at hx'
      refine ⟨(i.1, i.2 + 1), by simp [← add_assoc, hi], ?_⟩
      simpa only [z, address, add_smul, one_smul, add_assoc] using hx'
    · rw [max_eq_left hp] at hx'
      refine ⟨(i.1 + 1, i.2), by simp [add_right_comm i.1, hi], ?_⟩
      rw [show x + address p q (i.1 + 1, i.2) = z + p by
        simp only [z, address, add_smul, one_smul]
        abel]
      exact hx'

/-- The dominant case needs only separation of the successive lattice levels. -/
theorem dominant (hi : ∀ i j, address p q i = address p q j → i.1 + i.2 = j.1 + j.2)
    (hd : ‖v‖ + ‖w‖ ≤ ‖u‖) (hf : Summable f) (hm : (∑' z, ‖f z‖) ≤ M)
    (he : ∀ z, ‖u * f z + v * f (z + p) + w * f (z + q)‖ ≤ ε) (x : ℂ) :
    ‖u‖ * ‖f x‖ ^ 2 ≤ 16 * M * ε := by
  classical
  have hM := (tsum_nonneg fun _ ↦ norm_nonneg _).trans hm
  have hε := (norm_nonneg _).trans (he x)
  rcases (norm_nonneg u).eq_or_lt with hu | hu
  · rw [← hu, zero_mul]
    positivity
  choose i h₁ h₂ using levels hd he x
  let a (n : ℕ) := x + address p q (i n)
  have ha : Function.Injective a := by
    intro n m h
    have hh := hi _ _ (add_left_cancel h)
    rw [h₁, h₁] at hh
    exact_mod_cast hh
  have hbound (k : ℕ) :
      ‖u‖ * ‖f x‖ ≤ 1 * (‖u‖ * M / ((2 : ℝ) ^ k) ^ 1 + 2 ^ k * ε) := by
    let N : ℕ := 2 ^ k
    have hn : 0 < (N : ℝ) := by unfold N; positivity
    have ht := hf.norm.sum_le_tsum ((range N).image a) (fun _ _ ↦ norm_nonneg _)
    rw [sum_image ha.injOn] at ht
    have hs : ∑ _j ∈ range N, ‖u‖ * ‖f x‖ ≤
        ∑ j ∈ range N, (‖u‖ * ‖f (a j)‖ + (N : ℝ) * ε) := by
      refine sum_le_sum fun j hj ↦ (h₂ j).trans (add_le_add le_rfl ?_)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hj).le) hε
    rw [sum_add_distrib, sum_const, ← mul_sum, sum_const, card_range,
      nsmul_eq_mul, nsmul_eq_mul] at hs
    rw [one_mul, pow_one, show (2 : ℝ) ^ k = N by unfold N; push_cast; rfl,
      ← sub_le_iff_le_add, le_div_iff₀ hn]
    linarith only [hs, mul_le_mul_of_nonneg_left (ht.trans hm) hu.le]
  have h := balance (by decide : 0 < 1) (by positivity)
    (mul_le_mul_of_nonneg_left ((hf.norm.le_tsum x (fun _ _ ↦ norm_nonneg _)).trans hm) hu.le)
    hε zero_lt_one hbound
  apply le_of_mul_le_mul_left _ hu
  norm_num at h
  linarith only [h]
private def Estimate (u v w : ℂ) (K : ℝ) : Prop :=
  ∀ {p q}, Function.Injective (address p q) →
    ∀ {f : ℂ → ℂ} {M ε : ℝ}, Summable f → (∑' z, ‖f z‖) ≤ M →
      (∀ z, ‖u * f z + v * f (z + p) + w * f (z + q)‖ ≤ ε) →
      ∀ x, (‖u‖ + ‖v‖ + ‖w‖) * ‖f x‖ ^ 2 ≤ K * M * ε

private theorem Estimate.right (h : Estimate u w v K) : Estimate u v w K := by
  intro p q hi f M ε hf hm he x
  have h' : Function.Injective (address q p) := by
    intro i j h
    have hh : address p q i.swap = address p q j.swap := by
      simpa only [address, Prod.fst_swap, Prod.snd_swap, add_comm] using h
    exact Prod.swap_injective (hi hh)
  rw [add_right_comm]
  exact h h' hf hm (fun z ↦ by rw [add_right_comm]; exact he z) x

private theorem Estimate.left (h : Estimate v u w K) : Estimate u v w K := by
  intro p q hi f M ε hf hm he x
  have h' : Function.Injective (address (-p) (q - p)) := by
    intro i j h
    have hid (l : Index) :
        address p q (-l.1 - l.2, l.2) = address (-p) (q - p) l := by
      simp only [address, sub_smul, neg_smul, smul_neg, smul_sub]
      abel
    have hh := hi ((hid i).trans (h.trans (hid j).symm))
    simp only [Prod.mk.injEq] at hh
    exact Prod.ext (by omega) hh.2
  rw [add_comm ‖u‖]
  refine h h' hf hm (ε := ε) (fun z ↦ ?_) x
  have ht := he (z - p)
  rw [sub_add_cancel, show z - p + q = z + (q - p) by abel, add_comm (u * _)] at ht
  exact ht

private theorem order (h : ∀ u v w, ‖w‖ ≤ ‖v‖ → ‖v‖ ≤ ‖u‖ → Estimate u v w K)
    (u v w : ℂ) : Estimate u v w K := by
  rcases le_total ‖v‖ ‖u‖ with hv | hu
  · rcases le_total ‖w‖ ‖v‖ with hw | hw
    · exact h u v w hw hv
    rcases le_total ‖w‖ ‖u‖ with he | he
    · exact Estimate.right (h u w v hw he)
    · exact Estimate.right (Estimate.left (h w u v hv he))
  · rcases le_total ‖w‖ ‖u‖ with hw | hw
    · exact Estimate.left (h v u w hw hu)
    rcases le_total ‖w‖ ‖v‖ with he | he
    · exact Estimate.left (Estimate.right (h v w u hw he))
    · exact Estimate.left (Estimate.right (Estimate.left (h w v u hu he)))

/-- Independent addresses give a quadratic estimate with one constant for
every weight function, including zero and dominant taps. -/
theorem independent : ∃ K : ℝ, 0 < K ∧ ∀ {p q : ℂ},
    Function.Injective (address p q) → Quadratic p q K := by
  obtain ⟨A, _, ha, _, h⟩ := angle
  have ho : ∀ u v w : ℂ, ‖w‖ ≤ ‖v‖ → ‖v‖ ≤ ‖u‖ → Estimate u v w (max 32 A) := by
    intro u v w hwv hvu p q hi f M ε hf hm he x
    have hM := (tsum_nonneg fun _ ↦ norm_nonneg _).trans hm
    have hε := (norm_nonneg _).trans (he x)
    rcases le_or_gt (‖v‖ + ‖w‖) ‖u‖ with hd | hg
    · have hh := dominant (p := p) (q := q) (fun i j e ↦ by rw [hi e]) hd hf hm he x
      linarith only [hh, mul_le_mul_of_nonneg_right hd (sq_nonneg ‖f x‖),
        mul_le_mul_of_nonneg_right (le_max_left 32 A) (mul_nonneg hM hε)]
    have hp : p ≠ 0 := by
      intro hp
      exact (by decide : ((1, 0) : Index) ≠ (0, 0)) (hi (by simp [address, hp]))
    let S := ‖u‖ + ‖v‖ + ‖w‖
    have hw : 0 < ‖w‖ := by linarith
    have hs : 0 < S := by unfold S; positivity
    have hS (z : ℂ) : ‖z / S‖ = ‖z‖ / S := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le]
    have he' (z : ℂ) :
        ‖u / S * f z + v / S * f (z + p) + w / S * f (z + q)‖ ≤ ε / S := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div, hS]
      exact div_le_div_of_nonneg_right (he z) hs.le
    have hh := (h hp (q := q) (u := u / S) (v := v / S) (w := w / S)
      (by rw [hS]; positivity)
      (by rw [hS, hS]; exact div_le_div_of_nonneg_right hwv hs.le)
      (by rw [hS, hS]; exact div_le_div_of_nonneg_right hvu hs.le)
      (by rw [hS, hS, hS, ← add_div]; exact div_lt_div_of_pos_right hg hs)
      (by rw [hS, hS, hS, ← add_div, ← add_div]; exact div_self hs.ne') hf hm he' x).2 hi
    have hh' := hh.1
    rw [← mul_div_assoc, le_div_iff₀ hs, mul_comm] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) hM) hε)
  refine ⟨max 32 A, ha.trans_le (le_max_right ..), ?_⟩
  intro p q hi u v w
  exact order ho u v w hi

end

end TDCSG.Walls.TriangleUniform

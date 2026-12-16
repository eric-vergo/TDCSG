/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.MaskVarianceWalk
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A phased walk with four weighted steps

The walk holds with probability one half. Retaining the distance between
the holding term and any of the four other terms gives a smoothing estimate.
-/

namespace TDCSG.Walls.MaskRight

open MaskVariance

noncomputable section

variable (S : Fin 4 → Step)

/-- Average with holding weight eight and moving weights one, one, two and four. -/
@[expose] public def walk (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  (8 * f x + (S 0).phase * f (x + (S 0).shift) + (S 1).phase * f (x + (S 1).shift) +
    2 * ((S 2).phase * f (x + (S 2).shift)) + 4 * ((S 3).phase * f (x + (S 3).shift))) / 16

private def average (f : ℂ → ℝ) (x : ℂ) : ℝ :=
  (8 * f x + f (x + (S 0).shift) + f (x + (S 1).shift) +
    2 * f (x + (S 2).shift) + 4 * f (x + (S 3).shift)) / 16

private theorem commute (i : Fin 4) : Function.Commute (walk S) (grad (S i)) := by
  intro f
  funext x
  simp only [walk, grad, add_right_comm x]
  ring

private theorem pair_variance (x y m : ℂ) :
    ‖x - y‖ ^ 2 / 2 ≤ ‖x - m‖ ^ 2 + ‖y - m‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub x m y) 2
  rw [norm_sub_rev m y] at h
  linarith only [h, sq_nonneg (‖x - m‖ - ‖y - m‖)]

private theorem energy (f : ℂ → ℂ) (i : Fin 4) (x : ℂ) :
    ‖walk S f x‖ ^ 2 + ‖grad (S i) f x‖ ^ 2 / 32 ≤ average S (fun z ↦ ‖f z‖ ^ 2) x := by
  let y (j : Fin 4) := (S j).phase * f (x + (S j).shift)
  let m := walk S f x
  have hm : 16 * ‖m‖ ^ 2 + 8 * ‖f x - m‖ ^ 2 + ‖y 0 - m‖ ^ 2 + ‖y 1 - m‖ ^ 2 +
      2 * ‖y 2 - m‖ ^ 2 + 4 * ‖y 3 - m‖ ^ 2 =
      8 * ‖f x‖ ^ 2 + ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 + 2 * ‖y 2‖ ^ 2 + 4 * ‖y 3‖ ^ 2 := by
    have h : m = (8 * f x + y 0 + y 1 + 2 * y 2 + 4 * y 3) / 16 := rfl
    rw [h]
    simp only [div_eq_mul_inv, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.inv_re, Complex.inv_im]
    norm_num [Complex.normSq_apply]
    ring
  have hpair := pair_variance (f x) (y i) m
  have hnorm (j : Fin 4) : ‖y j‖ = ‖f (x + (S j).shift)‖ := by simp [y, (S j).unit]
  rw [hnorm, hnorm, hnorm, hnorm] at hm
  change ‖m‖ ^ 2 + ‖f x - y i‖ ^ 2 / 32 ≤ _
  unfold average
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;> linarith only [hm, hpair, sq_nonneg ‖f x - m‖,
    sq_nonneg ‖y 0 - m‖, sq_nonneg ‖y 1 - m‖, sq_nonneg ‖y 2 - m‖, sq_nonneg ‖y 3 - m‖]

private theorem contract (f : ℂ → ℂ) (x : ℂ) :
    ‖walk S f x‖ ^ 2 ≤ average S (fun z ↦ ‖f z‖ ^ 2) x :=
  (le_add_of_nonneg_right (by positivity)).trans (energy S f 0 x)

/-- An inverse square root bound for each translated difference. -/
public theorem smoothing {f : ℂ → ℂ} {L : ℝ} (hf : ∀ z, ‖f z‖ ≤ L) (i : Fin 4)
    (n : ℕ) (x : ℂ) :
    32 * ‖(walk S)^[n + 1] f x‖ ^ 2 +
      (n + 1 : ℝ) * ‖(walk S)^[n] (grad (S i) f) x‖ ^ 2 ≤ 32 * L ^ 2 := by
  induction n generalizing f x with
  | zero =>
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Nat.cast_zero]
    have hh (z : ℂ) := pow_le_pow_left₀ (norm_nonneg _) (hf z) 2
    have he := energy S f i x
    unfold average at he
    linarith only [he, hh x, hh (x + (S 0).shift), hh (x + (S 1).shift),
      hh (x + (S 2).shift), hh (x + (S 3).shift)]
  | succ n ih =>
    let F := (walk S)^[n + 1] f
    let G := (walk S)^[n] (grad (S i) f)
    have comm : walk S G = grad (S i) F := by
      rw [show walk S G = (walk S)^[n + 1] (grad (S i) f) by rw [Function.iterate_succ_apply']]
      exact ((commute S i).iterate_left (n + 1)) f
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ n (grad (S i) f),
      Nat.cast_succ]
    change 32 * ‖walk S F x‖ ^ 2 + _ * ‖walk S G x‖ ^ 2 ≤ _
    have hG := contract S G x
    have hF := energy S F i x
    rw [← comm] at hF
    unfold average at hF hG
    have h (z : ℂ) : 32 * ‖F z‖ ^ 2 + (n + 1 : ℝ) * ‖G z‖ ^ 2 ≤ 32 * L ^ 2 := ih hf z
    linarith only [hF, mul_le_mul_of_nonneg_left hG (show (0 : ℝ) ≤ n + 1 by positivity),
      h x, h (x + (S 0).shift), h (x + (S 1).shift),
      h (x + (S 2).shift), h (x + (S 3).shift)]

/-- A nonzero step suffices to smooth a summable signal. -/
public theorem decay (i : Fin 4) (hi : (S i).shift ≠ 0) {c : ℂ → ℂ} {M : ℝ}
    (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M) (n : ℕ) (x : ℂ) :
    (n + 1 : ℝ) * ‖(walk S)^[n] c x‖ ^ 2 ≤ 8 * M ^ 2 := by
  obtain ⟨f, rfl, hf⟩ := primitive (S i) hi hc hm
  linarith only [smoothing S hf i n x, sq_nonneg ‖(walk S)^[n + 1] f x‖]

end

end TDCSG.Walls.MaskRight

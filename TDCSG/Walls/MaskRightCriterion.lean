/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.MaskRightWalk

/-!
# A quadratic bound from two differences for the weighted walk
-/

namespace TDCSG.Walls.MaskRight

open MaskVariance (Step grad)

variable (S : Fin 4 → Step) {c f g : ℂ → ℂ} {i j : Fin 4}

private theorem propagate
    (hid : ∀ x, c x - walk S c x = grad (S i) f x + grad (S j) g x)
    (n : ℕ) (x : ℂ) :
    (walk S)^[n] c x - (walk S)^[n + 1] c x =
      (walk S)^[n] (grad (S i) f) x + (walk S)^[n] (grad (S j) g) x := by
  induction n generalizing x with
  | zero => exact hid x
  | succ n ih =>
    have linear {u v p q : ℂ → ℂ} (hu : ∀ z, u z - v z = p z + q z) :
        walk S u x - walk S v x = walk S p x + walk S q x := by
      unfold walk
      simp only [fun z ↦ eq_add_of_sub_eq (hu z)]
      ring
    simpa only [Function.iterate_succ_apply'] using linear ih

private theorem increment {L₁ L₂ : ℝ} (hf : ∀ z, ‖f z‖ ≤ L₁) (hg : ∀ z, ‖g z‖ ≤ L₂)
    (hid : ∀ x, c x - walk S c x = grad (S i) f x + grad (S j) g x)
    (n : ℕ) (x : ℂ) :
    (n + 1 : ℝ) * ‖(walk S)^[n] c x - (walk S)^[n + 1] c x‖ ^ 2 ≤ 32 * (L₁ + L₂) ^ 2 := by
  let r := Real.sqrt (n + 1)
  have hr : r ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
  have h32 : (Real.sqrt 32) ^ 2 = 32 := Real.sq_sqrt (by norm_num)
  have h {u : ℂ → ℂ} {L : ℝ} (hu : ∀ z, ‖u z‖ ≤ L) (k : Fin 4) :
      r * ‖(walk S)^[n] (grad (S k) u) x‖ ≤ Real.sqrt 32 * L := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
      (mul_nonneg (Real.sqrt_nonneg _) ((norm_nonneg _).trans (hu x)))
    rw [mul_pow, mul_pow, hr, h32]
    exact (le_add_of_nonneg_left (by positivity)).trans (smoothing S hu k n x)
  have hh : r * ‖(walk S)^[n] c x - (walk S)^[n + 1] c x‖ ≤ Real.sqrt 32 * (L₁ + L₂) := by
    rw [propagate S hid, mul_add]
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (Real.sqrt_nonneg _)).trans ?_
    rw [mul_add]
    exact add_le_add (h hf i) (h hg j)
  have hh' := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hh 2
  rwa [mul_pow, mul_pow, hr, h32] at hh'

private theorem telescope {L₁ L₂ : ℝ} (hf : ∀ z, ‖f z‖ ≤ L₁) (hg : ∀ z, ‖g z‖ ≤ L₂)
    (hid : ∀ x, c x - walk S c x = grad (S i) f x + grad (S j) g x)
    (n : ℕ) (x : ℂ) :
    ‖c x - (walk S)^[n] c x‖ ^ 2 ≤ 128 * n * (L₁ + L₂) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    let p := ‖c x - (walk S)^[n] c x‖
    let q := ‖(walk S)^[n] c x - (walk S)^[n + 1] c x‖
    have hq : (n + 1 : ℝ) * q ^ 2 ≤ 32 * (L₁ + L₂) ^ 2 := increment S hf hg hid n x
    have hcut : 2 * p * q + q ^ 2 ≤ 128 * (L₁ + L₂) ^ 2 := by
      apply le_of_mul_le_mul_left _ (show 0 < 2 * (n + 1 : ℝ) by positivity)
      linarith only [ih, mul_le_mul_of_nonneg_left hq (show 0 ≤ 4 * (n + 1 : ℝ) + 2 by positivity),
        sq_nonneg (p - 2 * (n + 1 : ℝ) * q), sq_nonneg (L₁ + L₂)]
    have hb : (p + q) ^ 2 ≤ 128 * (n + 1 : ℝ) * (L₁ + L₂) ^ 2 := by linarith only [ih, hcut]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub ..) _).trans hb

/-- If the departure from the walk is a sum of two differences, stability
is quadratic in the peak of an absolutely summable signal. -/
public theorem criterion (hs : ∃ k, (S k).shift ≠ 0) {M L₁ L₂ : ℝ}
    (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (hf : ∀ z, ‖f z‖ ≤ L₁) (hg : ∀ z, ‖g z‖ ≤ L₂)
    (hid : ∀ x, c x - walk S c x = grad (S i) f x + grad (S j) g x) (x : ℂ) :
    ‖c x‖ ^ 2 ≤ 128 * (L₁ + L₂) * M := by
  obtain ⟨k, hk⟩ := hs
  let L := L₁ + L₂
  have hL : 0 ≤ L := add_nonneg ((norm_nonneg _).trans (hf x)) ((norm_nonneg _).trans (hg x))
  have hM := (tsum_nonneg fun _ ↦ norm_nonneg _).trans hm
  have ht (n : ℕ) := telescope S hf hg hid n x
  have hd (n : ℕ) := decay S k hk hc hm n x
  change ‖c x‖ ^ 2 ≤ 128 * L * M
  have hsplit (n : ℕ) : ‖c x‖ ^ 2 ≤ (‖c x - (walk S)^[n] c x‖ + ‖(walk S)^[n] c x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add ..) _
  rcases hL.eq_or_lt with hL | hL
  · rw [← hL, mul_zero, zero_mul]
    by_contra! hp
    obtain ⟨n, hn⟩ := exists_nat_gt (8 * M ^ 2 / ‖c x‖ ^ 2)
    have ht' := ht n
    change _ ≤ 128 * n * L ^ 2 at ht'
    rw [← hL] at ht'
    have hz : ‖c x - (walk S)^[n] c x‖ = 0 := by nlinarith
    have hsplit' := hsplit n
    rw [hz, zero_add] at hsplit'
    linarith only [mul_le_mul_of_nonneg_left hsplit' (show (0 : ℝ) ≤ n + 1 by positivity),
      hd n, (div_lt_iff₀ hp).mp hn, hp]
  let n := ⌊M / (4 * L)⌋₊
  have hn : n * (4 * L) ≤ M := (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hn' : M ≤ (n + 1 : ℝ) * (4 * L) :=
    ((div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)).le
  have ht' : ‖c x - (walk S)^[n] c x‖ ^ 2 ≤ 32 * L * M := by
    linarith only [ht n, mul_le_mul_of_nonneg_left hn hL.le]
  have hd' : ‖(walk S)^[n] c x‖ ^ 2 ≤ 32 * L * M := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n + 1 by positivity)
    linarith only [hd n, mul_le_mul_of_nonneg_left hn' hM]
  linarith only [ht', hd', hsplit n, sq_nonneg (‖c x - (walk S)^[n] c x‖ - ‖(walk S)^[n] c x‖)]

end TDCSG.Walls.MaskRight

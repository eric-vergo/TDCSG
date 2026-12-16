/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MaskVarianceWalk

/-!
# A quadratic estimate from three bounded differences

An identity for the departure from the lazy average gives control of the
change after any number of iterations. Balance this against decay on the
arithmetic line.
-/

namespace TDCSG.Walls.MaskVariance

variable (A B D : Step) {c f g h : ℂ → ℂ} {M δ : ℝ}

private theorem propagate
    (hid : ∀ x, c x - walk A B D c x = (grad A f x + grad B g x + grad D h x) / 6)
    (n : ℕ) (x : ℂ) :
    (walk A B D)^[n] c x - (walk A B D)^[n + 1] c x =
      ((walk A B D)^[n] (grad A f) x + (walk A B D)^[n] (grad B g) x +
        (walk A B D)^[n] (grad D h) x) / 6 := by
  induction n generalizing x with
  | zero => exact hid x
  | succ n ih =>
    have linear {u v p q r : ℂ → ℂ} (hu : ∀ z, u z - v z = (p z + q z + r z) / 6) :
        walk A B D u x - walk A B D v x =
          (walk A B D p x + walk A B D q x + walk A B D r x) / 6 := by
      unfold walk
      simp only [fun z ↦ eq_add_of_sub_eq (hu z)]
      ring
    simpa only [Function.iterate_succ_apply'] using linear ih

private theorem three_sq {p q r : ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hp : t * ‖p‖ ^ 2 ≤ 8 * δ ^ 2) (hq : t * ‖q‖ ^ 2 ≤ 8 * δ ^ 2)
    (hr : t * ‖r‖ ^ 2 ≤ 8 * δ ^ 2) :
    t * ‖(p + q + r) / 6‖ ^ 2 ≤ 2 * δ ^ 2 := by
  rw [norm_div, show ‖(6 : ℂ)‖ = 6 by norm_num]
  have h₁ : ‖p + q + r‖ ≤ ‖p‖ + ‖q‖ + ‖r‖ :=
    (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
  have h₂ : ‖p + q + r‖ ^ 2 ≤ 3 * (‖p‖ ^ 2 + ‖q‖ ^ 2 + ‖r‖ ^ 2) := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) h₁ 2, sq_nonneg (‖p‖ - ‖q‖),
      sq_nonneg (‖q‖ - ‖r‖), sq_nonneg (‖r‖ - ‖p‖)]
  linarith only [mul_le_mul_of_nonneg_left h₂ ht, hp, hq, hr]

private theorem increment
    (hf : ∀ z, ‖f z‖ ≤ δ) (hg : ∀ z, ‖g z‖ ≤ δ) (hh : ∀ z, ‖h z‖ ≤ δ)
    (hid : ∀ x, c x - walk A B D c x = (grad A f x + grad B g x + grad D h x) / 6)
    (n : ℕ) (x : ℂ) :
    (n + 1 : ℝ) * ‖(walk A B D)^[n] c x - (walk A B D)^[n + 1] c x‖ ^ 2 ≤ 2 * δ ^ 2 := by
  rw [propagate A B D hid]
  have H (A B D : Step) (f : ℂ → ℂ) (hf : ∀ z, ‖f z‖ ≤ δ) :
      (n + 1 : ℝ) * ‖(walk A B D)^[n] (grad A f) x‖ ^ 2 ≤ 8 * δ ^ 2 :=
    (le_add_of_nonneg_left (by positivity)).trans (smoothing A B D hf n x)
  refine three_sq (by positivity) (H A B D f hf) ?_ ?_
  · rw [rotate A B D]
    exact H B D A g hg
  · rw [rotate A B D, rotate B D A]
    exact H D A B h hh

private theorem combine {p q n : ℝ} (hn : 0 ≤ n) (hp : p ^ 2 ≤ 8 * n * δ ^ 2)
    (hq : (n + 1) * q ^ 2 ≤ 2 * δ ^ 2) :
    (p + q) ^ 2 ≤ 8 * (n + 1) * δ ^ 2 := by
  have h : 2 * p * q + q ^ 2 ≤ 8 * δ ^ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * (n + 1) by positivity)
    linarith only [hp, mul_le_mul_of_nonneg_left hq (show 0 ≤ 4 * (n + 1) + 2 by positivity),
      sq_nonneg (p - 2 * (n + 1) * q), sq_nonneg δ]
  linarith only [hp, h]

/-- Telescoping the three differences costs at most a square root in the number of steps. -/
public theorem telescope
    (hf : ∀ z, ‖f z‖ ≤ δ) (hg : ∀ z, ‖g z‖ ≤ δ) (hh : ∀ z, ‖h z‖ ≤ δ)
    (hid : ∀ x, c x - walk A B D c x = (grad A f x + grad B g x + grad D h x) / 6)
    (n : ℕ) (x : ℂ) :
    ‖c x - (walk A B D)^[n] c x‖ ^ 2 ≤ 8 * n * δ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    refine le_trans ?_ (combine (by positivity) ih (increment A B D hf hg hh hid n x))
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub ..) _

private theorem balance {p : ℝ} (hM : 0 ≤ M) (hd : 0 ≤ δ)
    (h : ∀ n : ℕ, ∃ q r : ℝ, p ≤ (q + r) ^ 2 ∧ q ^ 2 ≤ 8 * n * δ ^ 2 ∧
      (n + 1 : ℝ) * r ^ 2 ≤ 2 * M ^ 2) :
    p ≤ 16 * δ * M := by
  rcases hd.eq_or_lt with hd | hd
  · subst δ
    simp only [mul_zero, zero_mul] at *
    by_contra! hp
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * M ^ 2 / p)
    obtain ⟨q, r, hpq, hq, hr⟩ := h n
    have hq' : q = 0 := by nlinarith
    rw [hq', zero_add] at hpq
    linarith only [mul_le_mul_of_nonneg_left hpq (show (0 : ℝ) ≤ n + 1 by positivity),
      hr, (div_lt_iff₀ hp).mp hn, hp]
  let n := ⌊M / (2 * δ)⌋₊
  have hn : n * (2 * δ) ≤ M := (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hn' : M ≤ (n + 1 : ℝ) * (2 * δ) :=
    ((div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)).le
  obtain ⟨q, r, hpq, hq, hr⟩ := h n
  have hq' : q ^ 2 ≤ 4 * δ * M := by linarith only [hq, mul_le_mul_of_nonneg_left hn hd.le]
  have hr' : r ^ 2 ≤ 4 * δ * M := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n + 1 by positivity)
    linarith only [hr, mul_le_mul_of_nonneg_left hn' hM]
  linarith only [hq', hr', hpq, sq_nonneg (q - r)]

/-- A summable signal satisfies a quadratic estimate if its departure from
the walk is a sum of three differences of uniformly bounded functions. -/
public theorem criterion (ha : A.shift ≠ 0 ∨ B.shift ≠ 0 ∨ D.shift ≠ 0)
    (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (hf : ∀ z, ‖f z‖ ≤ δ) (hg : ∀ z, ‖g z‖ ≤ δ) (hh : ∀ z, ‖h z‖ ≤ δ)
    (hid : ∀ x, c x - walk A B D c x = (grad A f x + grad B g x + grad D h x) / 6)
    (x : ℂ) : ‖c x‖ ^ 2 ≤ 16 * δ * M := by
  apply balance ((tsum_nonneg fun _ ↦ norm_nonneg _).trans hm) ((norm_nonneg _).trans (hf x))
  intro n
  refine ⟨_, ‖(walk A B D)^[n] c x‖, ?_, telescope A B D hf hg hh hid n x, ?_⟩
  · exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add ..) _
  rcases ha with ha | hb | hd
  · exact decay A B D ha hc hm n x
  · rw [rotate A B D]
    exact decay B D A hb hc hm n x
  · rw [rotate A B D, rotate B D A]
    exact decay D A B hd hc hm n x

end TDCSG.Walls.MaskVariance

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.Windows
public import TDCSG.Smoothing.Shell

/-!
# Nonexistence of locally finite forward orbits

With continuous injective profiles, the upper and lower counts in a
distant shell contradict each other regardless of the decay rate.
-/

@[expose] public section

open Set

namespace TDCSG.Smoothing

variable {f g : ℝ → ℝ} {S : Set ℂ}

/-- Cutting a forward-invariant set below an unvisited shell leaves a finite
forward-invariant subset. Each of the two turns changes the norm by at most two. -/
theorem FiniteOnBalls.exists_mem_window (h : FiniteOnBalls S) (hf : SmallTurns f)
    (hg : SmallTurns g) (hs : Forward f g S) {R : ℝ} {z : ℂ} (hz : z ∈ S) (hr : ‖z‖ ≤ R) :
    ∃ p ∈ S, ‖p‖ ∈ Icc R (R + 2) := by
  by_contra! hmiss
  let A := {w ∈ S | ‖w - 0‖ ≤ R}
  have hn : A.Nonempty := ⟨z, hz, by simpa using hr⟩
  have ha : Forward f g A := by
    constructor
    · rintro w ⟨hw, hw'⟩
      exact ⟨hs.1 hw, by rw [norm_twist_sub]; exact hw'⟩
    · rintro w ⟨hw, hw'⟩
      refine ⟨hs.2 hw, ?_⟩
      rw [sub_zero]
      by_contra! hlt
      apply hmiss _ (hs.2 hw)
      refine ⟨hlt.le, ?_⟩
      have h₁ := norm_sub_le_norm_sub_add_norm_sub (twist 1 g w) 1 0
      have h₂ := norm_sub_le_norm_sub_add_norm_sub w 0 1
      rw [norm_twist_sub, sub_zero, sub_zero, norm_one] at h₁
      simp only [sub_zero, zero_sub, norm_neg, norm_one] at h₂ hw'
      linarith
  exact ha.infinite hf hg hn (h 0 R)

private theorem sum_shells (N : ℝ → ℝ) {C : ℝ} (hC : 0 < C)
    (hs : ∀ j : ℕ, 6 ≤ j → N j - N (j - 1 : ℝ) ≤ C * j)
    (a m : ℕ) (ha : 5 ≤ a) : N ((a : ℝ) + m) - N a ≤ m * C * (a + (m : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hh := hs (a + m + 1) (by omega)
    push_cast at hh ⊢
    rw [add_sub_cancel_right, add_assoc] at hh
    linarith only [hh, ih, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hC.le]

/-- Ten unit increments bound the number of point-centre pairs in this shell. -/
theorem FiniteOnBalls.shell_upper (h : FiniteOnBalls S) (hs : Forward f g S)
    (hf : SmallTurns f) (hg : SmallTurns g) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 10 ≤ j →
      h.pairCount (j + 5 : ℝ) - h.pairCount (j - 5 : ℝ) ≤ 10 * C * (j + 5 : ℝ) := by
  obtain ⟨C, hC, hh⟩ := h.pairCount_growth hs hf hg
  refine ⟨C, hC, fun j hj ↦ ?_⟩
  have hu := sum_shells h.pairCount hC (fun j hj ↦ (hh j hj).2) (j - 5) 10 (by omega)
  rw [Nat.cast_sub (by omega : 5 ≤ j)] at hu
  norm_num at hu
  rw [show (j : ℝ) - 5 + 10 = j + 5 by ring] at hu
  exact sub_le_iff_le_add.mpr hu

/-- Every nonempty forward-invariant set has infinitely many points in some ball.
The turn functions may have nonzero limits at infinity. -/
theorem not_finiteOnBalls_of_injOn (hcf : Continuous f) (hcg : Continuous g)
    (hif : InjOn f (Ioi 0)) (hig : InjOn g (Ioi 0)) (hf : SmallTurns f) (hg : SmallTurns g)
    (hs : Forward f g S) (hne : S.Nonempty) : ¬ FiniteOnBalls S := by
  intro h
  obtain ⟨C, hC, hupper⟩ := h.shell_upper hs hf hg
  obtain ⟨D, hD⟩ := exists_nat_gt (max 6 (1000 * C))
  obtain ⟨hD₁, hD₂⟩ := max_lt_iff.mp hD
  have hD' : 6 ≤ D := by exact_mod_cast hD₁.le
  have hbig : 1000 * C < (D : ℝ) ^ 2 := by nlinarith [sq_nonneg ((D : ℝ) - 1)]
  obtain ⟨z, hz⟩ := hne
  obtain ⟨k, j, hk, hj₁, hj₂, hr, hof, hog⟩ :=
    exists_small_window hcf hcg hif hig hf hg (D := D) (by omega) ‖z‖
  obtain ⟨p, hp, hp'⟩ := h.exists_mem_window hf hg hs hz hr
  have hK : 6 ≤ D * k := by nlinarith
  have hj : 10 ≤ j := by nlinarith
  have hl := h.shell_lower hf hg hs hif hig (by exact_mod_cast hj) hK hof hog hp hp'
  have hu := hupper j hj
  have hj' : (j : ℝ) ≤ 20 * (k : ℝ) ^ 2 := by exact_mod_cast hj₂
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hw : (j : ℝ) + 5 ≤ 25 * (k : ℝ) ^ 2 := by nlinarith
  have hkp : 0 < (k : ℝ) ^ 2 := pow_pos (by linarith) _
  rw [Nat.cast_mul] at hl
  linarith only [hl, hu, mul_le_mul_of_nonneg_left hw hC.le,
    mul_lt_mul_of_pos_right hbig hkp]

theorem not_finiteOnBalls_forwardOrbit_of_injOn (hcf : Continuous f) (hcg : Continuous g)
    (hif : InjOn f (Ioi 0)) (hig : InjOn g (Ioi 0)) (hf : SmallTurns f) (hg : SmallTurns g)
    (p : ℂ) : ¬ FiniteOnBalls (forwardOrbit f g p) :=
  not_finiteOnBalls_of_injOn hcf hcg hif hig hf hg (forward_forwardOrbit _ _ _)
    (forwardOrbit_nonempty _ _ _)

end TDCSG.Smoothing

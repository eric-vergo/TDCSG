/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.ProjectionHeight

/-!
# Nondegenerate applications of the projection estimates

Test a mixed-order threshold above one, an inactive letter followed by a rim turn,
and the recovery of two visible marks from a tenfold scan.
-/

@[expose] public section

open Metric Set TDCSG.Continuation TDCSG.Tensor.StripRecovery
open TDCSG.Supercritical TDCSG.Supercritical.GoldenIsotropy

namespace TDCSG.CriticalRadius.ProjectionHeight

/-- Some finite support already needs radius greater than one. -/
theorem exists_threshold_one_lt {m n : ℕ} (h : Admissible m n) : ∃ k, 1 < threshold m n k := by
  by_contra! hle
  have ht := one_lt_firstRadius h
  rw [firstRadius_eq_iSup_threshold h] at ht
  exact ht.not_ge (ciSup_le hle)

theorem mixed_support :
    ∃ k, 1 < threshold 5 10 k ∧ (threshold 5 10 k : ℂ) ^ 2 ∈ cyclotomicField 10 ∧
      ∃ A : Finset ℂ, A.card ≤ k + 1 ∧ ((k + 2 : ℕ) : ℕ∞) ≤ (frames 5 10 A).encard ∧
        IsLeast {r : ℝ | ∃ x : ℂ, (A : Set ℂ) ⊆ closedBall x r} (threshold 5 10 k) ∧
        ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
          1 ≤ |coord (slope 10 2) a - coord (slope 10 2) b| *
            scale 10 2 (4 * k + 2) (2 * firstRadius 5 10) := by
  have h : Admissible 5 10 := by unfold Admissible; decide
  obtain ⟨k, hk⟩ := exists_threshold_one_lt h
  exact ⟨k, hk, threshold_sq_mem h k, separated_support h (p := 2)
    (by simpa using sqrt_two_notMem (n := Nat.lcm 5 10) (by decide)) k⟩

private theorem zero_left : dist (0 : ℂ) Letter.a.center = 1 := by
  simp [Letter.center, leftCenter]

private theorem moves_zero {n : ℕ} (hn : 3 ≤ n) : Letter.a.glob n 0 ≠ 0 := by
  have h := (isPrimitiveRoot_factor (n := n) (by omega)).pow_ne_one_of_pos_of_lt
    (l := 1) (by decide) (by omega)
  rw [pow_one] at h
  simp only [Letter.glob, Letter.center, leftCenter, sub_neg_eq_add, zero_add, mul_one]
  exact fun he ↦ h (by linear_combination he)

/-- The right inverse is inactive. The left turn is active exactly on the rim. -/
theorem mixed_rim_gap :
    1 ≤ |coord (slope 10 2) (word 5 10 1 0 [.bInv, .a] 0)| *
      (4608 * (1 + 2 * Real.sqrt 2) * 2 * (2 : ℝ) ^ 2) := by
  have he : word 5 10 1 0 [.bInv, .a] 0 = Letter.a.glob 5 0 := by
    have hb : Letter.bInv.perm 10 0 0 = 0 := by
      apply Equiv.Perm.inv_eq_iff_eq.mpr
      exact (diskRotation_of_notMem (n := 10) (by
        simp [rightCenter] : (0 : ℂ) ∉ closedBall rightCenter 0)).symm
    change Letter.a.perm 5 1 (Letter.bInv.perm 10 0 0) = _
    rw [hb, Letter.perm_apply_of_mem (mem_closedBall.mpr zero_left.le)]
  have hne : word 5 10 1 0 [.bInv, .a] 0 ≠ word 5 10 1 0 [] 0 := by
    rw [he]
    exact moves_zero (by decide)
  have h := word_separation_five_ten (L := 2) (.inr (by decide)) (by norm_num)
    (by decide) (by decide) hne
  change 1 ≤ |coord (slope 10 2) (word 5 10 1 0 [.bInv, .a] 0) - coord (slope 10 2) 0| *
    (4608 * (1 + 2 * Real.sqrt 2) * (max 1 0 + 1) * ((2 : ℕ) : ℝ) ^ 2) at h
  rw [show coord (slope 10 2) 0 = 0 by simp [coord], sub_zero] at h
  norm_num at h ⊢
  exact h

/-- One point at rest and its nonreal first image. -/
noncomputable def marks (b : Bool) : ℂ := if b then Letter.a.glob 10 0 else 0

/-- The exact rank scan recovers both marks with the stated spacing. -/
theorem marks_scan :
    let t := slope 10 2
    let S := scan 3 marks 10 (coord t ∘ marks)
    locate (affineSites 10 0) t S = range marks ∧
      Gap S (1 / (4608 * (1 + 2 * Real.sqrt 2) * (3 + 1) * (1 : ℝ) ^ 2)) := by
  intro t S
  have hm : Motion 10 3 (marks false) (marks true) := by
    refine ⟨Letter.factor 10 .a, 1, by norm_num, ?_⟩
    have hs := ReachableFrame.step (ReachableFrame.one (n := 10) (r := 1) (p := 0))
      (c := leftCenter) (by simp) (by
        rw [one_mul, add_zero]
        exact mem_closedBall.mpr zero_left.le)
    simpa only [marks, Bool.false_eq_true, ite_false, ite_true, Letter.glob, Letter.center,
      mul_one, mul_zero, sub_zero] using hs
  have hv : ∀ i, Visible 3 marks i := by
    rintro (_ | _)
    · exact ⟨true, by decide, ⟨hm⟩⟩
    · exact ⟨false, by decide, ⟨hm.symm (by decide)⟩⟩
  have hi : Function.Injective marks := by
    have hn := moves_zero (n := 10) (by decide)
    rintro (_ | _) (_ | _) <;> simp [marks, hn, hn.symm]
  have hx : ∀ i, marks i ∈ earlierCore 3 := by
    intro i
    rw [earlierCore_eq_openUnion (by norm_num : (2 : ℝ) < 3)]
    left
    have hd : dist (marks i) Letter.a.center = 1 := by
      cases i
      · exact zero_left
      · exact (Letter.dist_glob 10 .a 0).trans zero_left
    exact mem_ball.mpr (hd.trans_lt (by norm_num))
  have hu : range marks ⊆ affineSites 10 0 := by
    rintro _ ⟨(_ | _), rfl⟩
    · exact ⟨[], rfl⟩
    · exact ⟨[.a], rfl⟩
  have hw : ∀ i, ∃ w : List Letter, w.length ≤ 1 ∧ applyWord 10 3 w 0 = marks i := by
    rintro (_ | _)
    · exact ⟨[], by decide, rfl⟩
    · exact ⟨[.a], by decide, Letter.perm_apply_of_mem
        (mem_closedBall.mpr (zero_left.trans_le (by norm_num)))⟩
  have he := locate_ten hx hi hu
  rw [show {i | Visible 3 marks i} = univ from eq_univ_of_forall hv, image_univ] at he
  exact ⟨he, by simpa only [Nat.cast_one] using scan_gap_ten (by norm_num) hx hi hw⟩

end TDCSG.CriticalRadius.ProjectionHeight

end

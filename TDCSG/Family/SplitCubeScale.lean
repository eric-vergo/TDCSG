/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.SplitCube
import TDCSG.Family.RepeatWord
import TDCSG.Family.ShiftWord

/-!
# Repeating finite word covers inside a ball

If three small translations satisfy the split cube relations and have finite word covers
on a common ball, take a common positive integer multiple of them. The multiple gives
a split cube with width bounded below in terms of the radius of the ball.
-/

@[expose] public section

open Metric Set

namespace TDCSG.Family

variable {n M : ℕ} {r ρ : ℝ} {p v w d : ℂ}

/-- A translation can be repeated `k` times if every intermediate starting point
belongs to the covered set. At most `M ^ k` words are needed. -/
theorem HasWordCover.nsmul {S T : Set ℂ} (h : HasWordCover n r M T d) (k : ℕ)
    (hS : ∀ x ∈ S, ∀ j : ℕ, j < k → x + j • d ∈ T) :
    HasWordCover n r (M ^ k) S (k • d) := by
  classical
  induction k with
  | zero =>
    refine ⟨{[]}, by simp, fun x _ ↦ ?_⟩
    exact ⟨[], Finset.mem_singleton_self _, fun z ↦ by simp [globalWord], trivial⟩
  | succ k ih =>
    obtain ⟨U, hU, hcov⟩ := ih fun x hx j hj ↦ hS x hx j (Nat.lt_succ_of_lt hj)
    obtain ⟨V, hV, hbase⟩ := h
    refine ⟨(U ×ˢ V).image (fun z ↦ z.1 ++ z.2), Finset.card_image_le.trans ?_, ?_⟩
    · rw [Finset.card_product, pow_succ]
      exact Nat.mul_le_mul hU hV
    intro x hx
    obtain ⟨u, hu, hut, huv⟩ := hcov x hx
    obtain ⟨v, hv, hvt, hvv⟩ := hbase _ (hS x hx k k.lt_succ_self)
    refine ⟨u ++ v, Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩,
      fun z ↦ ?_, (wordValid_append_iff _ _ _).2 ⟨huv, ?_⟩⟩
    · rw [globalWord_append, hut, hvt, succ_nsmul, add_assoc]
    · rwa [hut]

private theorem norm_smul_le_of_mem_Icc {a : ℝ} (ha : a ∈ Icc 0 1) (v : ℂ) :
    ‖a • v‖ ≤ ‖v‖ := by
  rw [norm_smul, Real.norm_of_nonneg ha.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ha.2

private theorem HasWordCover.nsmul_cubeFace (h : HasWordCover n r M (closedBall p ρ) d)
    (k : ℕ) (hbound : ‖k • v‖ + ‖k • w‖ + ‖k • d‖ ≤ ρ) :
    HasWordCover n r (M ^ k) (cubeFace p (k • v) (k • w)) (k • d) := by
  apply h.nsmul
  rintro _ ⟨a, b, ha, hb, rfl⟩ j hj
  have hjk : ‖j • d‖ ≤ ‖k • d‖ := by
    simp only [nsmul_eq_mul, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) (norm_nonneg _)
  rw [mem_closedBall, dist_eq_norm, add_sub_right_comm, add_sub_right_comm,
    add_sub_cancel_left]
  exact norm_add₃_le.trans ((add_le_add (add_le_add (norm_smul_le_of_mem_Icc ha _)
    (norm_smul_le_of_mem_Icc hb _)) hjk).trans hbound)

private theorem exists_scale_of_small_width {L : ℝ} (hL : 0 < L) (hsmall : L < ρ / 10) :
    ∃ k : ℕ, 0 < k ∧ ρ / 10 ≤ k * L ∧ k * L ≤ ρ / 4 := by
  have hpos := div_pos (hL.trans hsmall) hL
  refine ⟨⌈ρ / 10 / L⌉₊, Nat.ceil_pos.mpr hpos, (div_le_iff₀ hL).mp (Nat.le_ceil _), ?_⟩
  have hlt := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hpos.le) hL
  rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at hlt
  linarith

/-- Finite word covers on a common ball for three small shifts satisfying the split cube
relations give a split cube of width at least one tenth the radius of the ball. -/
theorem hasSplitCube_of_hasWordCover_closedBall (hρ : 0 < ρ) (hsmall : ‖v‖ + ‖w‖ < ρ / 10)
    (hv : ∃ M, HasWordCover n r M (closedBall p ρ) v)
    (hw : ∃ M, HasWordCover n r M (closedBall p ρ) w)
    (hd : ∃ M, HasWordCover n r M (closedBall p ρ) d)
    (hspan : ∃ a b : ℝ, a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 ∧ d = a • v + b • w)
    (hne : ∀ k : ℕ, 0 < k → ∀ i j : ℤ, k • d ≠ i • v + j • w) :
    ∃ M, HasSplitCube n r M (ρ / 10) := by
  obtain ⟨a, b, ha, hb, he⟩ := hspan
  have hdle : ‖d‖ ≤ ‖v‖ + ‖w‖ := by
    rw [he]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_smul_le_of_mem_Icc ha _) (norm_smul_le_of_mem_Icc hb _))
  have hdne : d ≠ 0 := fun h ↦ hne 1 one_pos 0 0 (by simp [h])
  obtain ⟨k, hk, hlo, hhi⟩ :=
    exists_scale_of_small_width ((norm_pos_iff.mpr hdne).trans_le hdle) hsmall
  have hwidth : ρ / 10 ≤ ‖k • v‖ + ‖k • w‖ := by
    simpa only [nsmul_eq_mul, norm_mul, Complex.norm_natCast, mul_add] using hlo
  have hbound : ‖k • v‖ + ‖k • w‖ + ‖k • d‖ ≤ ρ := by
    simp only [nsmul_eq_mul, norm_mul, Complex.norm_natCast]
    linarith only [hρ, hhi, mul_le_mul_of_nonneg_left hdle (Nat.cast_nonneg (α := ℝ) k)]
  obtain ⟨A, hA⟩ := hv
  obtain ⟨B, hB⟩ := hw
  obtain ⟨C, hC⟩ := hd
  refine ⟨max (A ^ k) (max (B ^ k) (C ^ k)), p, k • v, k • w, k • d, hwidth, ?_, ?_, ?_,
    ⟨a, b, ha, hb, ?_⟩, ?_⟩
  · exact (hA.nsmul_cubeFace k (by linarith only [hbound])).mono_card (le_max_left _ _)
  · exact (hB.nsmul_cubeFace k (by linarith only [hbound])).mono_card
      (le_max_of_le_right (le_max_left _ _))
  · exact (hC.nsmul_cubeFace k hbound).mono_card (le_max_of_le_right (le_max_right _ _))
  · rw [he, smul_add, smul_comm k a, smul_comm k b]
  intro m hm i j h
  apply hne m hm i j
  apply (nsmul_right_inj hk.ne').mp
  rw [smul_add, smul_comm k m, smul_comm k i, smul_comm k j]
  exact h

end TDCSG.Family

end

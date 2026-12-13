/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.Sheets
public import TDCSG.Continuation.GermTaylor
public import TDCSG.Continuation.GermRadius

/-!
# Transport between arbitrary sheets by actual disk words

Undo the source rotation, execute the chord word, and rotate to the prescribed
destination. The two rotation blocks test the right disk at constant distances.
-/

@[expose] public section

open Metric Set
open TDCSG.Continuation TDCSG.Family TDCSG.CriticalRadius.IntervalWalk

namespace TDCSG.Suspension

local notation "ζ" => Five.zeta

/-- The prescribed source and target determine the two blocks of right turns. -/
noncomputable def sheetWord (j k : Fin 5) (t : ℝ) : List Letter :=
  List.replicate j.val .b ++ fiveChord.word t ++ List.replicate k.val .bInv

/-- Linear part of the sheet change. -/
noncomputable def sheetSlope (j k : Fin 5) : ℂ := ζ ^ k.val * (ζ ^ j.val)⁻¹

private theorem block_global (l : Letter) (m : ℕ) (z : ℂ) :
    globalWord 5 (List.replicate m l) z = l.center + l.factor 5 ^ m * (z - l.center) := by
  induction m generalizing z with
  | zero => simp [globalWord]
  | succ m ih =>
    rw [List.replicate_succ, globalWord, ih, Letter.glob, pow_succ]
    ring

private theorem block_cost (l : Letter) (m : ℕ) (z : ℂ) :
    wordCost 5 (List.replicate m l) z = if m = 0 then 0 else dist z l.center := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, wordCost_cons, ih, Letter.dist_glob]
    split <;> simp

private theorem undo (j : Fin 5) (t : ℝ) (z : ℂ) :
    globalWord 5 (List.replicate j.val .b) z =
      fiveChord.point t + (ζ ^ j.val)⁻¹ * (z - sheet j t) := by
  have hn := pow_ne_zero j.val (Five.isPrimitiveRoot_zeta.ne_zero (by decide))
  rw [block_global, show Letter.b.center = 1 by rfl,
    show Letter.b.factor 5 = ζ⁻¹ by
      simp [Letter.factor, Five.exp_rotationAngle_five, Five.zeta_inv],
    inv_pow, sheet]
  linear_combination (fiveChord.point t - 1) * inv_mul_cancel₀ hn

/-- The global representative, including its action off the source section. -/
theorem sheetWord_global (j k : Fin 5) (t : ℝ) (z : ℂ) :
    globalWord 5 (sheetWord j k t) z =
      sheet k (fiveChord.next t) + sheetSlope j k * (z - sheet j t) := by
  rw [sheetWord, globalWord_append, globalWord_append, undo j t, fiveChord.globalWord_eq,
    block_global, show Letter.bInv.center = 1 by rfl, show Letter.bInv.factor 5 = ζ by
      simp [Letter.factor, Five.zeta], sheetSlope, sheet, sheet]
  ring

/-- Cost of the rotation block for sheet `j`, zero for the empty block. -/
noncomputable def sheetCost (j : Fin 5) (t : ℝ) : ℝ :=
  if j.val = 0 then 0 else dist (fiveChord.point t) 1

theorem sheetWord_cost (j k : Fin 5) (t : ℝ) :
    wordCost 5 (sheetWord j k t) (sheet j t) =
      max (max (sheetCost j t) (wordCost 5 (fiveChord.word t) (fiveChord.point t)))
        (sheetCost k (fiveChord.next t)) := by
  have ha (u v : List Letter) (z : ℂ) : wordCost 5 (u ++ v) z =
      max (wordCost 5 u z) (wordCost 5 v (globalWord 5 u z)) := by
    simp only [wordCost, System.price_append, run_disks]
  rw [sheetWord, ha, ha, globalWord_append, undo j t, sub_self, mul_zero, add_zero,
    fiveChord.globalWord_eq, add_sub_cancel, block_cost, block_cost,
    show Letter.b.center = 1 by rfl, show Letter.bInv.center = 1 by rfl, sheet_dist]
  rfl

private theorem sheetCost_le (j : Fin 5) {t : ℝ} (ht : t ∈ Ico (-1) 1) :
    sheetCost j t ≤ criticalRadius 5 := by
  unfold sheetCost
  split
  · exact fiveChord.radius_pos.le
  · rw [← sheet_dist j]
    exact sheet_mem j ht

theorem sheetWord_valid (j k : Fin 5) {t : ℝ} (ht : t ∈ Ico (-1) 1) :
    WordValid 5 (criticalRadius 5) (sheetWord j k t) (sheet j t) (sheet j t) := by
  rw [← wordCost_le_iff fiveChord.radius_pos.le, sheetWord_cost]
  exact max_le (max_le (sheetCost_le j ht) (fiveChord.cost_le ht))
    (sheetCost_le k (fiveChord.next_mem ht))

theorem sheetWord_apply (j k : Fin 5) {t : ℝ} (ht : t ∈ Ico (-1) 1) :
    applyWord 5 (criticalRadius 5) (sheetWord j k t) (sheet j t) = sheet k (fiveChord.next t) := by
  rw [applyWord_eq_globalWord_of_valid (sheetWord_valid j k ht), sheetWord_global, sub_self,
    mul_zero, add_zero]

private theorem sheetCost_lt (j : Fin 5) {t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    sheetCost j t < criticalRadius 5 := by
  unfold sheetCost
  split
  · exact fiveChord.radius_pos
  · rw [← sheet_dist j]
    exact sheet_mem_ball j ht

theorem sheetWord_cost_lt (j k : Fin 5) {t : ℝ} (ht : fiveChord.Regular t) :
    wordCost 5 (sheetWord j k t) (sheet j t) < criticalRadius 5 := by
  rw [sheetWord_cost]
  refine max_lt (max_lt (sheetCost_lt j ht.1) (fiveChord.cost_lt ht)) (sheetCost_lt k ?_)
  have hn := fiveChord.next_mem (show t ∈ Ico (-fiveChord.half) fiveChord.half from
    ⟨ht.1.1.le, ht.1.2⟩)
  refine ⟨?_, hn.2⟩
  change -fiveChord.half < fiveChord.next t
  have h := fiveChord.cut_eq
  unfold Chord.next
  split
  · linarith [fiveChord.cut_lt, ht.1.1]
  next hc => linarith [lt_of_le_of_ne (not_lt.mp hc) ht.2.2.symm]

/-- Germ transport is available above the exact cost of this particular sheet word. -/
noncomputable def sheetMotion {j k : Fin 5} {t r : ℝ}
    (h : wordCost 5 (sheetWord j k t) (sheet j t) < r) :
    Motion 5 r (sheet j t) (sheet k (fiveChord.next t)) where
  slope := sheetSlope j k
  legal := by
    refine ⟨_, h, (active_iff_reachableFrame (by decide : 5 ≠ 0)).mp
      ⟨sheetWord j k t, ?_, (wordCost_le_iff (wordCost_nonneg _ _ _)).mp le_rfl⟩⟩
    funext z
    rw [sheetWord_global]
    ring

theorem sheetMotion_coeff {j k : Fin 5} {t r : ℝ}
    (h : wordCost 5 (sheetWord j k t) (sheet j t) < r) (p : HolGerm (sheet j t)) (m : ℕ) :
    ((sheetMotion h).transport p).coeff m = p.coeff m * (sheetSlope j k)⁻¹ ^ m :=
  Continuation.coeff_transport _ _ _

theorem sheetSlope_trans (j k l : Fin 5) :
    sheetSlope k l * sheetSlope j k = sheetSlope j l := by
  have hn := pow_ne_zero k.val (Five.isPrimitiveRoot_zeta.ne_zero (by decide))
  unfold sheetSlope
  rw [mul_assoc, ← mul_assoc (ζ ^ k.val)⁻¹, inv_mul_cancel₀ hn, one_mul]

end TDCSG.Suspension
end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGExamples.Bridge

/-!
# The running examples, in the terms of the proof

The two running examples of the finite half (`TDCSGFigures.Data.RunningExamples`), at the radius
`r = 213/100` below the critical radius `√(3 + φ)`, stated for `TDCSG.Five.centerGraph`,
`TDCSG.Five.IsGoodLevel` and `TDCSG.applyWord`: the short walk at the window centre `x = 93/100` and
the long walk at `x = 1/5`. The third component, at `r = 107/50` and `x = 7/100`, follows them. Each
statement is the statement of the figures' data carried over by `TDCSGExamples.Bridge`.

## Main statements

* `TDCSGExamples.short_reachable_iff`, `TDCSGExamples.long_reachable_iff`,
  `TDCSGExamples.narrow_reachable_iff`: the components of `0`; `TDCSGExamples.short_ncard`,
  `TDCSGExamples.long_ncard`: they have 6 and 131 labels.
* `TDCSGExamples.short_goodCrossing_iff`, `TDCSGExamples.long_goodCrossing_iff`,
  `TDCSGExamples.narrow_goodCrossing_iff`: the edges of the component that cross a good level.
* `TDCSGExamples.long_leaf_adj_iff`, `TDCSGExamples.long_dist_leaf`: the leaf of the long walk and
  its distance from `0`.
* `TDCSGExamples.short_applyWord`, `TDCSGExamples.short_applyWord_idle`: the two words of the short
  walk return the point `43/50` to its place.
-/

open PILean.Exact TDCSGFigures TDCSGFigures.Examples
open TDCSG.Five (IsGoodLevel CenterEdge CenterReach centerGraph)
open TDCSG.Five.Label (basis)
open scoped goldenRatio

namespace TDCSGExamples

/-! ### The radii -/

/-- The square of `r = 213/100`. -/
theorem toReal_radiusSq : toReal radiusSq = (213 / 100 : ℝ) ^ 2 := by
  rw [radiusSq, toReal_rat, radius]
  norm_num

/-- The square of `r = 107/50`. -/
theorem toReal_narrowRadiusSq : toReal narrowRadiusSq = (107 / 50 : ℝ) ^ 2 := by
  rw [narrowRadiusSq, toReal_rat]
  norm_num

/-- Both radii lie below the critical radius `√(3 + φ)`. -/
theorem radii_lt_critical : (213 / 100 : ℝ) < √(3 + φ) ∧ (107 / 50 : ℝ) < √(3 + φ) := by
  have h₁ := (lt_iff radiusSq threePlusPhi).1 (by decide +kernel)
  have h₂ := (lt_iff narrowRadiusSq threePlusPhi).1 (by decide +kernel)
  rw [toReal_threePlusPhi] at h₁ h₂
  rw [toReal_radiusSq] at h₁
  rw [toReal_narrowRadiusSq] at h₂
  exact ⟨Real.lt_sqrt_of_sq_lt h₁, Real.lt_sqrt_of_sq_lt h₂⟩

/-- A pair of listed edges, read as labels of `ℤ⁵`. -/
private theorem exists_mem_pair_iff {a b : Label} {v w n : TDCSG.Five.Label} {i k j : Fin 5}
    (ha : toLabel a = v) (hb : toLabel b = w) :
    (∃ m, (m, (j : ℕ)) ∈ [(a, (i : ℕ)), (b, (k : ℕ))] ∧ toLabel m = n) ↔
      (n = v ∧ j = i) ∨ (n = w ∧ j = k) := by
  subst ha hb
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Fin.val_inj]
  constructor
  · rintro ⟨m, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩ <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [⟨_, .inl ⟨rfl, rfl⟩, rfl⟩, ⟨_, .inr ⟨rfl, rfl⟩, rfl⟩]

/-! ### The short walk -/

private theorem shortX_cast : ((shortX : ℚ) : ℂ) = 93 / 100 := by
  rw [shortX]
  norm_num

/-- The component of `0` in the center graph at `r = 213/100`, `x = 93/100` consists of the labels
`shortLabels`: `0`, `e₀` and `e₀ - eₖ` for `k = 1, 2, 3, 4`. -/
theorem short_reachable_iff {w : TDCSG.Five.Label} :
    (centerGraph (213 / 100) (93 / 100)).Reachable 0 w ↔ ∃ n ∈ shortLabels, toLabel n = w := by
  rw [← shortX_cast]
  exact reachable_zero_iff (by norm_num) toReal_radiusSq short_component.1

/-- The labels of the proof's walks for the point `z = 43/50` are the same labels. -/
theorem short_centerReach_iff {w : TDCSG.Five.Label} :
    CenterReach (213 / 100) (93 / 100) w ↔ ∃ n ∈ shortLabels, toLabel n = w := by
  rw [← short_reachable_iff, ← shortX_cast]
  refine centerReach_iff ?_
  rw [shortX_cast]
  exact short_reachable_iff.2 ⟨#[1, 0, 0, 0, 0], by decide, by decide⟩

/-- The component of the short walk has six labels. -/
theorem short_ncard : {w | (centerGraph (213 / 100) (93 / 100)).Reachable 0 w}.ncard = 6 := by
  rw [← shortX_cast]
  exact ncard_reachable_zero (by norm_num) toReal_radiusSq short_component.1 (by decide +kernel)

/-- The edges of the component of the short walk that cross a good level are the two at the level
`-1` of the coordinates `2` and `3`, from `e₀ - e₂` and `e₀ - e₃` to `e₀`. -/
theorem short_goodCrossing_iff {n : TDCSG.Five.Label} {j : Fin 5} :
    ((centerGraph (213 / 100) (93 / 100)).Reachable 0 n ∧
      CenterEdge (213 / 100) (93 / 100) n (n + basis j) ∧
        IsGoodLevel (213 / 100) (93 / 100) j (n j)) ↔
      (n = ![1, 0, -1, 0, 0] ∧ j = 2) ∨ (n = ![1, 0, 0, -1, 0] ∧ j = 3) := by
  rw [← shortX_cast, goodCrossing_iff (by norm_num) toReal_radiusSq short_component.1
    (by rw [edges, inWindow_radiusSq]; decide +kernel)]
  change (∃ m, _ ∈ goodCrossings radiusSq shortX shortLabels ∧ _) ↔ _
  rw [short_goodCrossings.2]
  refine exists_mem_pair_iff (i := 2) (k := 3) ?_ ?_ <;> decide

/-- Of the levels `-9, …, 9` of the coordinate `2`, only `-1` is good. -/
theorem short_isGoodLevel_iff {m : ℤ} (h₁ : -9 ≤ m) (h₂ : m ≤ 9) :
    IsGoodLevel (213 / 100) (93 / 100) 2 m ↔ m = -1 := by
  have h : ∀ i ∈ List.range 19, isGoodLevel radiusSq shortX 2 ((i : ℤ) - 9) =
      some (decide ((i : ℤ) - 9 = -1)) := by
    decide +kernel
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m + 9 by omega)
  have hi' := h i (List.mem_range.2 (by omega))
  rw [show (i : ℤ) - 9 = m by omega] at hi'
  rw [← shortX_cast]
  simpa using isGoodLevel_iff (j := 2) toReal_radiusSq hi'

/-- The word `b b a a a a a b b b` returns the point `43/50` to its place at `r = 213/100`. -/
theorem short_applyWord :
    TDCSG.applyWord 5 (213 / 100) [.b, .b, .a, .a, .a, .a, .a, .b, .b, .b] (43 / 50) =
      43 / 50 := by
  have hz : toC (pointOf shortX (zeroLabel, 0)) = 43 / 50 := by
    rw [toC_pointOf_zero, shortX_cast]
    norm_num
  have h := applyWord_pointOf (x := shortX) (by norm_num) toReal_radiusSq shortWord
    (f := (zeroLabel, 0)) ⟨rfl, by norm_num⟩
  rw [show shortWord.foldl (fun f l ↦ stepFrame radiusSq shortX l f) (zeroLabel, 0) =
    (zeroLabel, 0) by decide +kernel, hz] at h
  exact h

/-- The word `b b a b a a a a b b b`, whose fourth letter does not act, returns `43/50` to its place
at `r = 213/100`. -/
theorem short_applyWord_idle :
    TDCSG.applyWord 5 (213 / 100) [.b, .b, .a, .b, .a, .a, .a, .a, .b, .b, .b] (43 / 50) =
      43 / 50 := by
  have hz : toC (pointOf shortX (zeroLabel, 0)) = 43 / 50 := by
    rw [toC_pointOf_zero, shortX_cast]
    norm_num
  have h := applyWord_pointOf (x := shortX) (by norm_num) toReal_radiusSq shortWordIdle
    (f := (zeroLabel, 0)) ⟨rfl, by norm_num⟩
  rw [show shortWordIdle.foldl (fun f l ↦ stepFrame radiusSq shortX l f) (zeroLabel, 0) =
    (zeroLabel, 0) by decide +kernel, hz] at h
  exact h

/-! ### The long walk -/

private theorem longX_cast : ((longX : ℚ) : ℂ) = 1 / 5 := by
  rw [longX]
  norm_num

private theorem layers_long : layers radiusSq longX = some longLayers := by
  rw [longLayers, long_layers_eq]
  rfl

private theorem nodup_long : longLayers.flatten.Nodup := by
  rw [longLayers, long_layers_eq]
  decide +kernel

/-- The component of `0` in the center graph at `r = 213/100`, `x = 1/5` consists of the labels
`longLabels`, listed in `TDCSGFigures.Examples.long_layers_eq`. -/
theorem long_reachable_iff {w : TDCSG.Five.Label} :
    (centerGraph (213 / 100) (1 / 5)).Reachable 0 w ↔ ∃ n ∈ longLabels, toLabel n = w := by
  rw [← longX_cast]
  exact reachable_zero_iff (by norm_num) toReal_radiusSq layers_long

/-- The labels of the proof's walks for the point `z = -3/5` are the same labels. -/
theorem long_centerReach_iff {w : TDCSG.Five.Label} :
    CenterReach (213 / 100) (1 / 5) w ↔ ∃ n ∈ longLabels, toLabel n = w := by
  rw [← long_reachable_iff, ← longX_cast]
  refine centerReach_iff ?_
  rw [longX_cast]
  refine long_reachable_iff.2 ⟨#[1, 0, 0, 0, 0], ?_, by decide⟩
  rw [longLabels, longLayers, long_layers_eq]
  decide +kernel

/-- The component of the long walk has 131 labels. -/
theorem long_ncard : {w | (centerGraph (213 / 100) (1 / 5)).Reachable 0 w}.ncard = 131 := by
  rw [← longX_cast]
  exact (ncard_reachable_zero (by norm_num) toReal_radiusSq layers_long nodup_long).trans
    long_component.1

/-- The layer `i` of the long walk consists of labels at distance `i` from `0`. -/
theorem long_dist {i : ℕ} {n : Label} (hn : n ∈ longLayers.getD i []) :
    (centerGraph (213 / 100) (1 / 5)).dist 0 (toLabel n) = i := by
  rw [← longX_cast]
  exact dist_zero_of_mem_layers (by norm_num) toReal_radiusSq layers_long nodup_long hn

/-- Every label of the component of the long walk is at most 23 steps from `0`. -/
theorem long_dist_le {w : TDCSG.Five.Label}
    (hw : (centerGraph (213 / 100) (1 / 5)).Reachable 0 w) :
    (centerGraph (213 / 100) (1 / 5)).dist 0 w ≤ 23 := by
  obtain ⟨n, hn, rfl⟩ := long_reachable_iff.1 hw
  have h : ∀ n ∈ longLabels, ∃ i ∈ List.range 24, n ∈ longLayers.getD i [] := by
    rw [longLabels, longLayers, long_layers_eq]
    decide +kernel
  obtain ⟨i, hi, hni⟩ := h n hn
  rw [long_dist hni]
  exact Nat.le_of_lt_succ (List.mem_range.1 hi)

/-- The edges of the component of the long walk that cross a good level are the two at the level
`-5` of the coordinates `2` and `3`. -/
theorem long_goodCrossing_iff {n : TDCSG.Five.Label} {j : Fin 5} :
    ((centerGraph (213 / 100) (1 / 5)).Reachable 0 n ∧
      CenterEdge (213 / 100) (1 / 5) n (n + basis j) ∧
        IsGoodLevel (213 / 100) (1 / 5) j (n j)) ↔
      (n = ![0, 3, -5, 4, -2] ∧ j = 2) ∨ (n = ![0, -2, 4, -5, 3] ∧ j = 3) := by
  rw [← longX_cast, goodCrossing_iff (by norm_num) toReal_radiusSq layers_long
    (by rw [edges, inWindow_radiusSq, longLayers, long_layers_eq]; decide +kernel)]
  change (∃ m, _ ∈ goodCrossings radiusSq longX longLabels ∧ _) ↔ _
  rw [long_goodCrossings]
  refine exists_mem_pair_iff (i := 2) (k := 3) ?_ ?_ <;> decide

/-- Both ends at which an edge of the long walk crosses a good level are 14 steps from `0`. -/
theorem long_dist_leaf :
    (centerGraph (213 / 100) (1 / 5)).dist 0 ![0, 3, -5, 4, -2] = 14 ∧
      (centerGraph (213 / 100) (1 / 5)).dist 0 ![0, -2, 4, -5, 3] = 14 := by
  have h : #[0, 3, -5, 4, -2] ∈ longLayers.getD 14 [] ∧
      #[0, -2, 4, -5, 3] ∈ longLayers.getD 14 [] := by
    rw [longLayers, long_layers_eq]
    decide +kernel
  have h₁ := long_dist h.1
  have h₂ := long_dist h.2
  rw [show toLabel #[0, 3, -5, 4, -2] = ![0, 3, -5, 4, -2] by decide] at h₁
  rw [show toLabel #[0, -2, 4, -5, 3] = ![0, -2, 4, -5, 3] by decide] at h₂
  exact ⟨h₁, h₂⟩

/-- The label `(0, 3, -5, 4, -2)` is a leaf: its only neighbour is `(0, 3, -4, 4, -2)`. -/
theorem long_leaf_adj_iff {w : TDCSG.Five.Label} :
    (centerGraph (213 / 100) (1 / 5)).Adj ![0, 3, -5, 4, -2] w ↔ w = ![0, 3, -4, 4, -2] := by
  have h := adj_iff (x := longX) (w := w) (by norm_num) toReal_radiusSq
    (n := longLeaf) ⟨rfl, .inl (by decide)⟩
  rw [long_leaf.1, longX_cast, show toLabel longLeaf = ![0, 3, -5, 4, -2] by decide] at h
  rw [h]
  simp only [List.mem_singleton, exists_eq_left]
  rw [show toLabel #[0, 3, -4, 4, -2] = ![0, 3, -4, 4, -2] by decide]
  exact eq_comm

/-- The levels that `long_walls` lists are good levels of the proof. -/
theorem long_isGoodLevel_walls :
    ∀ p ∈ [((0 : Fin 5), (-87 : ℤ)), (0, 57), (1, -16), (1, 128), (2, -5), (2, 139), (3, -5),
      (3, 139), (4, -16), (4, 128)], IsGoodLevel (213 / 100) (1 / 5) p.1 p.2 := by
  have h : ∀ p ∈ [((0 : Fin 5), (-87 : ℤ)), (0, 57), (1, -16), (1, 128), (2, -5), (2, 139),
      (3, -5), (3, 139), (4, -16), (4, 128)],
      isGoodLevel radiusSq longX (p.1 : Fin 5) p.2 = some true := by
    decide +kernel
  intro p hp
  rw [← longX_cast]
  exact (isGoodLevel_iff toReal_radiusSq (h p hp)).2 rfl

/-! ### The component at `r = 107/50`, `x = 7/100` -/

private theorem narrowX_cast : ((narrowX : ℚ) : ℂ) = 7 / 100 := by
  rw [narrowX]
  norm_num

/-- The component of `0` in the center graph at `r = 107/50`, `x = 7/100` is `0` and its five
neighbours `eₖ`. -/
theorem narrow_reachable_iff {w : TDCSG.Five.Label} :
    (centerGraph (107 / 50) (7 / 100)).Reachable 0 w ↔ w = 0 ∨ ∃ k, w = basis k := by
  rw [← narrowX_cast, reachable_zero_iff (by norm_num) toReal_narrowRadiusSq narrow_component]
  have h (k : Fin 5) : basis k = toLabel (shift zeroLabel k 1) := by
    rw [toLabel_shift rfl, toLabel_zeroLabel, zero_add, one_smul]
  simp only [Fin.exists_fin_succ, h, ← toLabel_zeroLabel]
  simp [zeroLabel, shift, eq_comm]

/-- The edges of this component that cross a good level are those from `0` to `e₂` and `e₃`, at the
level `0`. -/
theorem narrow_goodCrossing_iff {n : TDCSG.Five.Label} {j : Fin 5} :
    ((centerGraph (107 / 50) (7 / 100)).Reachable 0 n ∧
      CenterEdge (107 / 50) (7 / 100) n (n + basis j) ∧
        IsGoodLevel (107 / 50) (7 / 100) j (n j)) ↔
      (n = 0 ∧ j = 2) ∨ (n = 0 ∧ j = 3) := by
  rw [← narrowX_cast, goodCrossing_iff (by norm_num) toReal_narrowRadiusSq narrow_component
    (by decide +kernel)]
  change (∃ m, _ ∈ goodCrossings narrowRadiusSq narrowX [#[0, 0, 0, 0, 0], #[1, 0, 0, 0, 0],
    #[0, 1, 0, 0, 0], #[0, 0, 1, 0, 0], #[0, 0, 0, 1, 0], #[0, 0, 0, 0, 1]] ∧ _) ↔ _
  rw [narrow_goodCrossings]
  refine exists_mem_pair_iff (i := 2) (k := 3) ?_ ?_ <;> decide

end TDCSGExamples

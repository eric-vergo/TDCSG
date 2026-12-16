/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.SampleDistanceApproximants
import Mathlib.Data.List.Sublists

/-!
# Integer arithmetic for the four-column sample certificate
-/

@[expose] public section

open Finset

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512

/-- A determinant computed by expansion down the first column. -/
private def integerDet : (n : ℕ) → Matrix (Fin n) (Fin n) GaussianInt → GaussianInt
  | 0, _ => 1
  | n + 1, A => ∑ i : Fin (n + 1),
      (-1) ^ (i : ℕ) * A i 0 * integerDet n (A.submatrix i.succAbove Fin.succ)

private theorem integerDet_eq_det (n : ℕ) (A : Matrix (Fin n) (Fin n) GaussianInt) :
    integerDet n A = A.det := by
  induction n with
  | zero => simp [integerDet]
  | succ n ih => simp only [integerDet, Matrix.det_succ_column_zero, ih]

private def scaledPower (j : Fin 4) (t : Fin 12) : GaussianInt :=
  roundedNumerator j ^ (t : ℕ) * (1000000 : GaussianInt) ^ (11 - (t : ℕ))

private def orderedDifferences (S : Finset (Fin 12)) : List (Fin 12) :=
  (List.finRange 12).filter fun t ↦ t ∈ differences S

private def integerMatrix (S : Finset (Fin 12)) :
    Matrix (Fin 4) (Fin 4) GaussianInt :=
  fun i j ↦
    let t := (orderedDifferences S)[(i : ℕ)]?.getD 0
    scaledPower j t - scaledPower j (anchor S t)

private def coordinateCheck (S : Finset (Fin 12)) : Bool :=
  if SevenPattern S then
    let d := integerDet 4 (integerMatrix S)
    decide (2 * (1000000 : ℤ) ^ 44 < |d.re| ∨ 2 * (1000000 : ℤ) ^ 44 < |d.im|)
  else true

private def allLists : List (List (Fin 12)) := (List.finRange 12).sublistsLen 7

private def patternChunk (k : ℕ) : List (List (Fin 12)) := (allLists.drop (16 * k)).take 16

set_option maxHeartbeats 0 in
-- Kernel reduction of the 50 finite chunks exceeds the default heartbeat limit.
set_option maxRecDepth 16384 in
private theorem integerChunkCheck (k : Fin 50) :
    (patternChunk k).all (fun l ↦ coordinateCheck l.toFinset) = true := by
  fin_cases k <;> decide +kernel

private theorem fullIntegerCheck : allLists.all (fun l ↦ coordinateCheck l.toFinset) = true := by
  apply List.all_eq_true.mpr
  intro l hl
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
  have hlen : allLists.length = 792 := by
    rw [allLists, List.length_sublistsLen, List.length_finRange]
    decide
  let k : Fin 50 := ⟨i / 16, by omega⟩
  have hm : allLists[i] ∈ patternChunk k := by
    apply List.mem_iff_getElem.mpr
    have hb : i % 16 < (patternChunk k).length := by
      simp only [patternChunk, List.length_take, List.length_drop, lt_min_iff, k]
      omega
    refine ⟨i % 16, hb, ?_⟩
    simp only [patternChunk, List.getElem_take, List.getElem_drop, k]
    congr 1
    omega
  exact List.all_eq_true.mp (integerChunkCheck k) _ hm

private theorem checked_pattern {S : Finset (Fin 12)} (hS : SevenPattern S) :
    2 * (1000000 : ℤ) ^ 44 < |(integerMatrix S).det.re| ∨
      2 * (1000000 : ℤ) ^ 44 < |(integerMatrix S).det.im| := by
  have hm : S.sort ∈ allLists := by
    apply List.mem_sublistsLen.mpr
    refine ⟨?_, (length_sort _).trans hS.1⟩
    apply List.sublist_of_subperm_of_sortedLE _ (S.sortedLT_sort.sortedLE)
      ((List.sortedLT_finRange _).sortedLE)
    apply List.subperm_of_subset (S.sort_nodup _)
    intro t _
    simp
  have hc := List.all_eq_true.mp fullIntegerCheck _ hm
  simpa only [sort_toFinset, coordinateCheck, ite_eq_left hS, decide_eq_true_eq, integerDet_eq_det]
    using hc

private theorem orderedDifferences_eq (S : Finset (Fin 12)) :
    orderedDifferences S = (differences S).sort := by
  apply ((List.sortedLT_finRange _).pairwise.filter _).sortedLT.eq_of_mem_iff
    (differences S).sortedLT_sort
  intro i
  simp

private theorem scaledPower_eq (j : Fin 4) (t : Fin 12) :
    GaussianInt.toComplex (scaledPower j t) = (1000000 : ℂ) ^ 11 * roundedNode j ^ (t : ℕ) := by
  simp only [scaledPower, map_mul, map_pow, map_ofNat, roundedNode, div_pow]
  have ht : (t : ℕ) ≤ 11 := Nat.le_of_lt_succ t.isLt
  nth_rw 2 [← Nat.sub_add_cancel ht]
  rw [pow_add]
  field_simp

private theorem integerMatrix_eq (S : Finset (Fin 12)) (h : (differences S).card = 4) :
    GaussianInt.toComplex.mapMatrix (integerMatrix S) =
      (1000000 : ℂ) ^ 11 • roundedMatrix S h := by
  ext i j
  have he : (orderedDifferences S)[(i : ℕ)]?.getD 0 = (differences S).orderEmbOfFin h i := by
    rw [orderedDifferences_eq, orderEmbOfFin_apply, List.getElem?_eq_getElem (by
      rw [length_sort, h]; exact i.isLt), Option.getD_some]
    rfl
  simp [integerMatrix, roundedMatrix, he, scaledPower_eq, mul_sub]

/-- The four rounded nodes lie in the closed unit disk. -/
theorem norm_roundedNode_le_one (j : Fin 4) : ‖roundedNode j‖ ≤ 1 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1), Complex.sq_norm]
  fin_cases j <;>
    norm_num [roundedNode, roundedNumerator, Complex.normSq_div, Complex.normSq_apply,
      GaussianInt.toComplex_def₂]

/-- The integer certificate gives a uniform strict lower bound for the rounded determinants. -/
theorem rounded_determinant_bound {S : Finset (Fin 12)} (hS : SevenPattern S) :
    2 < ‖(roundedMatrix S hS.card_differences).det‖ := by
  have hm := (GaussianInt.toComplex.map_det (integerMatrix S)).trans
    (congrArg Matrix.det (integerMatrix_eq S hS.card_differences))
  rw [Matrix.det_smul] at hm
  rw [Fintype.card_fin, ← pow_mul, show 11 * 4 = 44 by decide] at hm
  let d := (integerMatrix S).det
  have hb : (2 : ℝ) * 1000000 ^ 44 < ‖GaussianInt.toComplex d‖ := by
    rcases checked_pattern hS with hr | hi
    · have hle := Complex.abs_re_le_norm (GaussianInt.toComplex d)
      rw [← GaussianInt.intCast_re d] at hle
      exact (by exact_mod_cast hr : (2 : ℝ) * 1000000 ^ 44 < |(d.re : ℝ)|).trans_le hle
    · have hle := Complex.abs_im_le_norm (GaussianInt.toComplex d)
      rw [← GaussianInt.intCast_im d] at hle
      exact (by exact_mod_cast hi : (2 : ℝ) * 1000000 ^ 44 < |(d.im : ℝ)|).trans_le hle
  rw [show GaussianInt.toComplex d = _ from hm, norm_mul, norm_pow,
    Complex.norm_ofNat, mul_comm (2 : ℝ)] at hb
  exact lt_of_mul_lt_mul_left hb (by positivity)

end TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512

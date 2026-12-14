/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.PenroseDefect
import TDCSG.Walls.PenrosePeriods
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Linear counting bound for the Penrose defect

A unit-normal projection on a line is constant, so the tangential coordinate
preserves distances. Partition into half-open intervals of width equal to the
separation bounds the number of changed vertices on each line.
-/

@[expose] public section

open Complex Metric
open scoped ComplexConjugate symmDiff

namespace TDCSG.Five.Label

private theorem encard_inter_line_le {A : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ ‖x - y‖)
    (c : ℂ) (R : ℝ) (l : Fin 4) (j : Fin 5) :
    (A ∩ closedBall c R ∩ penroseDefectLine l j).encard ≤ ↑(⌊2 * R / δ⌋₊ + 1) := by
  let g (x : ℂ) : ℝ := (((x - c) * conj (dir j)).im + R) / δ
  have hg (x : ℂ) (hx : x ∈ closedBall c R) : 0 ≤ g x ∧ g x ≤ 2 * R / δ := by
    have h := abs_le.mp ((abs_im_le_norm ((x - c) * conj (dir j))).trans
      (by simpa [norm_mul, norm_dir, dist_eq_norm] using hx))
    exact ⟨div_nonneg (by linarith [h.1]) hδ.le,
      div_le_div_of_nonneg_right (by linarith [h.2]) hδ.le⟩
  let f (x : ℂ) := ⌊g x⌋₊
  let B := (↑(Finset.range (⌊2 * R / δ⌋₊ + 1)) : Set ℕ)
  have hB : B.encard = ↑(⌊2 * R / δ⌋₊ + 1) := by
    dsimp only [B]
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
  rw [← hB]
  apply Set.encard_le_encard_of_injOn (f := f)
  · exact fun x hx ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hg x hx.1.2).2))
  · intro x hx y hy he
    by_contra hxy
    have hs := hsep x hx.1.1 y hy.1.1 hxy
    have hx' := hx.2
    have hy' := hy.2
    change 2 * (x * conj (dir j)).re = _ at hx'
    change 2 * (y * conj (dir j)).re = _ at hy'
    have hzero : ((x - y) * conj (dir j)).re = 0 := by
      rw [sub_mul, sub_re]
      linarith
    have hnorm := abs_im_eq_norm.mpr hzero
    rw [norm_mul, norm_conj, norm_dir, mul_one] at hnorm
    have hsub : g x - g y = ((x - y) * conj (dir j)).im / δ := by
      dsimp only [g]
      rw [← sub_div, sub_mul, sub_im, sub_mul, sub_im, sub_mul, sub_im]
      congr 1
      ring
    have hsmall : |g x - g y| < 1 := by
      change ⌊g x⌋₊ = ⌊g y⌋₊ at he
      have h₁ := Nat.floor_le (hg x hx.1.2).1
      have h₂ := Nat.floor_le (hg y hy.1.2).1
      have h₃ := Nat.lt_floor_add_one (g x)
      have h₄ := Nat.lt_floor_add_one (g y)
      rw [he] at h₁ h₃
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [hsub, abs_div, abs_of_pos hδ, hnorm, div_lt_one hδ] at hsmall
    exact hsmall.not_ge hs

/-- The number of differing vertices is at most linear in the observation
radius, with a bound uniform in the centre of the disk. -/
theorem penroseSide_symmDiff_encard_le (k m : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (c : ℂ) (R : ℝ), 0 ≤ R →
      ((penroseSide k ∆ penroseSide m) ∩ closedBall c R).encard ≤
        ↑(40 * (⌊2 * R / δ⌋₊ + 1)) := by
  obtain ⟨δk, hk, hsk⟩ := (penroseSide_delone_meyer k).1.2
  obtain ⟨δm, hm, hsm⟩ := (penroseSide_delone_meyer m).1.2
  let δ := min δk δm
  have hp : 0 < δ := lt_min hk hm
  refine ⟨δ, hp, fun c R _ ↦ ?_⟩
  let A (l : Fin 4) (j : Fin 5) := (penroseSide k ∪ penroseSide m) ∩ closedBall c R ∩
    penroseDefectLine l j
  let M := ⌊2 * R / δ⌋₊ + 1
  have hA (l : Fin 4) (j : Fin 5) : (A l j).encard ≤ (M : ℕ∞) + M := by
    simp only [A, Set.union_inter_distrib_right]
    exact (Set.encard_union_le _ _).trans (add_le_add
      (encard_inter_line_le hp (fun x hx y hy hxy ↦ (min_le_left _ _).trans (hsk x hx y hy hxy))
        c R l j)
      (encard_inter_line_le hp (fun x hx y hy hxy ↦ (min_le_right _ _).trans (hsm x hx y hy hxy))
        c R l j))
  have hsub : (penroseSide k ∆ penroseSide m) ∩ closedBall c R ⊆
      ⋃ p : Fin 4 × Fin 5, A p.1 p.2 := by
    intro x hx
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp (penroseSide_symmDiff_subset_lines k m hx.1)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hl
    have hx' : x ∈ penroseSide k ∪ penroseSide m :=
      (Set.mem_symmDiff.mp hx.1).imp And.left And.left
    exact Set.mem_iUnion.mpr ⟨(l, j), ⟨hx', hx.2⟩, hj⟩
  calc
    _ ≤ (⋃ p : Fin 4 × Fin 5, A p.1 p.2).encard := Set.encard_mono hsub
    _ ≤ ∑ p : Fin 4 × Fin 5, (A p.1 p.2).encard := Set.encard_iUnion_le_of_fintype _
    _ ≤ ∑ _ : Fin 4 × Fin 5, ((M : ℕ∞) + M) := Finset.sum_le_sum fun p _ ↦ hA p.1 p.2
    _ = ↑(40 * M) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Nat.reduceMul, nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_mul, ← two_mul, ← mul_assoc]
      rw [show (20 : ℕ∞) * 2 = 40 by rfl]

end TDCSG.Five.Label

end

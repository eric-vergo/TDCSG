/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarMeterSeparation

/-!
# Radius recovery from unlabelled internal distances

The complete squared distance set determines the radius. Above the first
radius the persistent sets order the radii exactly. For one bounded crop
with errors in squared distances we bound the spread of compatible radii
and give a one-sided estimator.
-/

@[expose] public section

open Metric Set
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Walls.StarModel

namespace TDCSG.Walls.StarMeter

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

variable {r s N ε : ℝ} {x y : ℂ} {i j : Fin 5} {D : Set ℝ}

/-- Even an inclusion from the recurrent part into the full record orders the radii. -/
theorem radius_le_of_subset (hx : T x ≤ r) (hy : T y ≤ s)
    (h : persistent (sample x i r) ⊆ lengths (sample y j s)) : r ≤ s := by
  by_contra! hrs
  obtain ⟨C, -, hC⟩ := separation
  obtain ⟨N, hN⟩ := exists_gt (max 1 (C / (r - s)))
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hN
  have hgap : C / N < r - s := by
    rw [div_lt_iff₀ (by linarith : 0 < N), mul_comm]
    exact (div_lt_iff₀ (sub_pos.mpr hrs)).mp h₂
  obtain ⟨d, -, hd, hsep⟩ := hC s r y x j i N 0 h₁.le hgap hy hx
  have := hsep d (h hd)
  norm_num at this

/-- Allow arbitrary records between the persistent and full spectra, including
different choices of whether to keep isolated occurrences. -/
theorem radius_eq_of_common_record (hx : T x ≤ r) (hy : T y ≤ s)
    (hx₁ : persistent (sample x i r) ⊆ D) (hx₂ : D ⊆ lengths (sample x i r))
    (hy₁ : persistent (sample y j s) ⊆ D) (hy₂ : D ⊆ lengths (sample y j s)) : r = s :=
  le_antisymm (radius_le_of_subset hx hy (hx₁.trans hy₂))
    (radius_le_of_subset hy hx (hy₁.trans hx₂))

theorem radius_eq_of_lengths_eq (hx : T x ≤ r) (hy : T y ≤ s)
    (h : lengths (sample x i r) = lengths (sample y j s)) : r = s :=
  radius_eq_of_common_record hx hy persistent_subset Subset.rfl (persistent_subset.trans h.ge) h.le

theorem persistent_subset_iff (hr : R < r) (hx : T x ≤ r) (hy : T y ≤ s) (i j : Fin 5) :
    persistent (sample x i r) ⊆ persistent (sample y j s) ↔ r ≤ s := by
  refine ⟨fun h ↦ radius_le_of_subset hx hy (h.trans persistent_subset), fun hrs d hd ↦ ?_⟩
  obtain ⟨a, ha, he, p, hp, hq⟩ := (mem_persistent_iff hr hx i).mp hd
  exact (mem_persistent_iff (hr.trans_le hrs) hy j).mpr
    ⟨a, ha, he, p, hp.trans_le hrs, hq.trans_le hrs⟩

theorem persistent_ssubset_iff (hr : R < r) (hs : R < s) (hx : T x ≤ r) (hy : T y ≤ s)
    (i j : Fin 5) : persistent (sample x i r) ⊂ persistent (sample y j s) ↔ r < s := by
  rw [Set.ssubset_def, persistent_subset_iff hr hx hy, persistent_subset_iff hs hy hx,
    not_le, and_iff_right_of_imp le_of_lt]

theorem persistent_eq_iff (hr : R < r) (hs : R < s) (hx : T x ≤ r) (hy : T y ≤ s)
    (i j : Fin 5) : persistent (sample x i r) = persistent (sample y j s) ↔ r = s := by
  rw [Set.Subset.antisymm_iff, persistent_subset_iff hr hx hy, persistent_subset_iff hs hy hx,
    le_antisymm_iff]

private theorem nearby {A B : Set ℝ} (ha : A.Finite) (hb : B.Finite)
    (hna : A.Nonempty) (hnb : B.Nonempty) (hn : D.Nonempty) (hd : Bornology.IsBounded D)
    (hda : hausdorffDist D A ≤ ε) (hdb : hausdorffDist D B ≤ ε) :
    ∀ d ∈ A, ∃ l ∈ B, |d - l| ≤ 2 * ε := by
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded hna hnb ha.isBounded hb.isBounded
  have hg := hausdorffEDist_ne_top_of_nonempty_of_bounded hna hn ha.isBounded hd
  intro d hm
  obtain ⟨l, hl, he⟩ := hb.isCompact.exists_infDist_eq_dist hnb d
  refine ⟨l, hl, ?_⟩
  rw [← Real.dist_eq, ← he]
  apply (infDist_le_hausdorffDist_of_mem hm hf).trans
  apply (hausdorffDist_triangle hg).trans
  rw [hausdorffDist_comm, two_mul]
  exact add_le_add hda hdb

/-- A common noisy observation bounds the distance between two candidate radii,
even for unrelated centres, seeds and rotation indices. Errors are in squared lengths. -/
theorem noisy_inverse :
    ∃ C > (0 : ℝ), ∀ (r s : ℝ) (x y : ℂ) (i j : Fin 5) (N : ℝ) (w z : ℂ),
      1 ≤ N → T x ≤ r → T y ≤ s → ∀ (ε : ℝ) (D : Set ℝ),
      2 * ε * (1 + max r s) ^ 2 < 5 →
      hausdorffDist D (lengths (sample x i r ∩ closedBall w N)) ≤ ε →
      hausdorffDist D (lengths (sample y j s ∩ closedBall z N)) ≤ ε →
      D.Nonempty → Bornology.IsBounded D →
      (sample x i r ∩ closedBall w N).Nonempty →
      (sample y j s ∩ closedBall z N).Nonempty → |s - r| ≤ C / N := by
  obtain ⟨C, hC, hsep⟩ := separation
  refine ⟨C, hC, fun r s x y i j N w z hN hx hy ε D hε hx' hy' hn hd hw hz ↦ ?_⟩
  have step (r s : ℝ) (x y : ℂ) (i j : Fin 5) (w z : ℂ) (hx : T x ≤ r) (hy : T y ≤ s)
      (h₁ : hausdorffDist D (lengths (sample x i r ∩ closedBall w N)) ≤ ε)
      (h₂ : hausdorffDist D (lengths (sample y j s ∩ closedBall z N)) ≤ ε)
      (hw : (sample x i r ∩ closedBall w N).Nonempty)
      (hz : (sample y j s ∩ closedBall z N).Nonempty)
      (hε : 2 * ε * (1 + max r s) ^ 2 < 5) : s - r ≤ C / N := by
    by_contra! hgap
    obtain ⟨d, hmem, -, h⟩ := hsep r s x y i j N z hN hgap hx hy
    obtain ⟨l, hl, hdl⟩ := nearby (lengths_finite (crop_finite hy j z N))
      (lengths_finite (crop_finite hx i w N)) (lengths_nonempty hz) (lengths_nonempty hw)
      hn hd h₂ h₁ d hmem
    have hrs : r < s := sub_pos.mp ((div_pos hC (by linarith : 0 < N)).trans hgap)
    rw [max_eq_right hrs.le, mul_comm] at hε
    exact hε.not_ge ((h l (lengths_mono inter_subset_left hl)).trans
      (mul_le_mul_of_nonneg_left hdl (sq_nonneg _)))
  rw [abs_sub_le_iff]
  exact ⟨step r s x y i j w z hx hy hx' hy' hw hz hε,
    step s r y x j i z w hy hx hy' hx' hz hw (by rwa [max_comm])⟩

/-- A radius whose nonempty crop could give the observation within the noise margin. -/
def Fits (N ε : ℝ) (D : Set ℝ) (r : ℝ) : Prop :=
  2 * ε * (1 + r) ^ 2 < 5 ∧ ∃ (x : ℂ) (i : Fin 5) (z : ℂ), T x ≤ r ∧
    (sample x i r ∩ closedBall z N).Nonempty ∧
    hausdorffDist D (lengths (sample x i r ∩ closedBall z N)) ≤ ε

/-- The lower endpoint of the compatible radii. It need not be attained. -/
noncomputable def estimate (N ε : ℝ) (D : Set ℝ) : ℝ := sInf {s | Fits N ε D s}

/-- This estimator needs just the crop radius, the tolerance and the unlabelled record. -/
theorem estimate_bounds :
    ∃ C > (0 : ℝ), ∀ N ε : ℝ, 1 ≤ N → ∀ D : Set ℝ, D.Nonempty → Bornology.IsBounded D →
      ∀ r : ℝ, Fits N ε D r → estimate N ε D ≤ r ∧ r ≤ estimate N ε D + C / N := by
  obtain ⟨C, hC, h⟩ := noisy_inverse
  refine ⟨C, hC, fun N ε hN D hn hd r hr ↦ ?_⟩
  have hlow : r - C / N ∈ lowerBounds {s | Fits N ε D s} := by
    rintro s ⟨hs, y, j, z, hy, hz, hy'⟩
    obtain ⟨hr, x, i, w, hx, hw, hx'⟩ := hr
    have hε : 2 * ε * (1 + max r s) ^ 2 < 5 := by
      rcases max_choice r s with he | he
      · rwa [he]
      · rwa [he]
    have hdist := h r s x y i j N w z hN hx hy ε D hε hx' hy' hn hd hw hz
    linarith [(abs_sub_le_iff.mp hdist).2]
  exact ⟨csInf_le ⟨_, hlow⟩ hr, sub_le_iff_le_add.mp (le_csInf ⟨r, hr⟩ hlow)⟩

end TDCSG.Walls.StarMeter

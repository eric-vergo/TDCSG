/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareBoundaryFourier

/-!
# Two leading orders of the signed square ranks
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift Finset
open scoped ComplexConjugate

namespace TDCSG.Physics.ActionReadout.Square.Census.Boundary

variable {k : ℕ} {B : Erasure} {x : Slots k} {ψ : Frequency B} {n : Counts}

/-- Amplitude of the fifteen positive-quadrant terms. -/
def amplitude (n : Counts) : ℂ := ∑ j, phase n (-leading j)

private theorem conjugate {z w : ℂ} (hu : ‖z‖ = 1) (h : z * w = 1) : w = conj z := by
  apply mul_left_cancel₀ (show z ≠ 0 from norm_ne_zero_iff.mp (by simp [hu]))
  rw [h, Complex.mul_conj', hu]
  simp

private theorem trace_neg (d : diagonal) : trace (-d) = conj (trace d) := by
  rw [trace, trace, map_sum]
  refine sum_congr rfl fun s _ ↦ conjugate (norm_root _) ?_
  rw [← root_add]
  simp

private theorem trace_center (d : diagonal) : trace (d + center) = -trace d := by
  have h (i : Site) : center.val i = 4 := rfl
  simp [trace, root_add, h, root_four]

private theorem extended_center (x : Slots k) (ψ : Frequency B) :
    extended B x ψ (-center) = (-1) ^ k := by
  have hc : -center = center := Subtype.ext (funext fun i ↦ rfl)
  have hd : (center : Residual B) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr B.scalar
  rw [hc]
  change character x center.val * ψ (center : Residual B) = _
  have h (i : Site) : center.val i = 4 := rfl
  simp [character, h, hd, root_four]

theorem peaks (h : phase n = extended B x ψ) :
    (∑ u, extended B x ψ (-peak u) * trace (peak u) ^ k) =
      2 * (6 : ℂ) ^ k + 4 * ↑(amplitude n * zeta ^ k).re := by
  let F (d : diagonal) := extended B x ψ (-d) * trace d ^ k
  have hs (d : diagonal) : F (d + center) = F d := by
    unfold F
    rw [neg_add, AddChar.map_add_eq_mul, extended_center, trace_center, mul_assoc,
      ← mul_pow, neg_one_mul, neg_neg]
  have hn (d : diagonal) : F (-d) = conj (F d) := by
    have hc : extended B x ψ (- -d) = conj (extended B x ψ (-d)) := by
      apply conjugate
      · rw [← h]
        exact norm_root _
      · rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    unfold F
    rw [hc, trace_neg, map_mul, map_pow]
  have hz : F 0 = 6 ^ k := by
    have ht : trace 0 = 6 := by simp [trace, Site]
    simp [F, ht]
  have hl : ∑ j, F (leading j) = amplitude n * zeta ^ k := by
    simp only [F, ← h, trace_leading, amplitude, sum_mul]
  change ∑ u, F (peak u) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [peak, ite_true, Bool.false_eq_true, ite_false, hs, Fintype.sum_option, base,
    Fintype.sum_prod_type, Fintype.sum_bool, hn, hz, ← map_sum, hl]
  rw [add_comm (conj _), Complex.add_conj]
  push_cast
  ring

/-- Uniform estimate for each extension, regardless of the erased subgroup. -/
theorem sector_error (h : phase n = extended B x ψ) :
    |1024 * ((sector B x ψ).card : ℝ) - 2 * 6 ^ k - 4 * (amplitude n * zeta ^ k).re|
      ≤ 1024 * (4 : ℝ) ^ k := by
  have hr := (Complex.abs_re_le_norm _).trans (remainder B x ψ)
  rw [peaks h] at hr
  rw [sub_sub]
  simpa only [← Complex.ofReal_ofNat, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.ofReal_re] using hr

/-- A nonfree string lies over a pair of sites, including the empty string. -/
theorem short_error (B : Erasure) (x : Slots k) (ψ : Frequency B) :
    (sector B x ψ).card ≤ (freeSector B x ψ).card + 15 * 2 ^ k := by
  classical
  let S := (univ : Finset Site).powersetCard 2
  let T (s : Finset Site) : Finset (Slots k) :=
    (univ : Finset (Fin k → s)).image fun y i ↦ (y i).val
  have hc (s : Finset Site) (hs : s ∈ S) : (T s).card ≤ 2 ^ k := by
    apply card_image_le.trans
    simp [(mem_powersetCard.mp hs).2]
  have hsub : {y ∈ sector B x ψ | ¬Free y} ⊆ S.biUnion T := by
    intro y hy
    have hn := (mem_filter.mp hy).2
    rw [free_iff] at hn
    obtain ⟨s, hs, hu, he⟩ := exists_subsuperset_card_eq
      (subset_univ {t | occ y t ≠ 0}) (show #{t | occ y t ≠ 0} ≤ 2 by omega) (by decide)
    have hi (i : Fin k) : y i ∈ s :=
      hs (mem_filter.mpr ⟨mem_univ _, (occ_ne_zero _ _).mpr ⟨i, rfl⟩⟩)
    exact mem_biUnion.mpr ⟨s, mem_powersetCard.mpr ⟨hu, he⟩,
      mem_image.mpr ⟨fun i ↦ ⟨y i, hi i⟩, mem_univ _, rfl⟩⟩
  have hb := (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ hc))
  have hs : S.card = 15 := by unfold S; rw [card_powersetCard]; decide
  rw [hs, smul_eq_mul] at hb
  exact (card_filter_add_card_filter_not (s := sector B x ψ) Free).symm.le.trans
    (Nat.add_le_add_left hb _)

end TDCSG.Physics.ActionReadout.Square.Census.Boundary

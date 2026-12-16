/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Maximal mechanical languages, masks and a smaller optimum -/

open TDCSG.Tensor.CrossingPower TDCSG.Tiling.ArcTest TDCSG.Tiling.ArcGrid
open TDCSG.Tiling.PatternSynthesis TDCSG.Tiling.TapDomino

namespace TDCSG.Tiling.TapDominoCheck

/-- A real slope, arbitrary fixed mask and independent phases still need span 14. -/
theorem real_span (T : Fin 16 → Word 8) (hi : Function.Injective T)
    (v : Word 8) (a : ℝ) (tap : Fin 8 → ℕ) (h : ReadsAt (masked T v) a tap) :
    ¬ SpanLE tap 13 := fun hs ↦ by
  have := span_ge (by decide) (masked_injective hi v) h hs
  omega

/-- Both small widths and complementary slopes enter the classification. -/
theorem boundaries :
    Full 1 1 2 ∧ Full 1 1 3 ∧ Full 1 2 3 ∧ ¬ Full 2 1 4 ∧ Full 4 3 8 ∧
      Full 4 5 8 ∧ ¬ Full 5 1 11 ∧ ¬ Full 5 3 11 ∧ ¬ Full 5 8 11 := by
  rw [full_even_iff (m := 1) (p := 1) (by decide) (by decide) (by decide) (by decide),
    full_even_iff (m := 2) (p := 1) (by decide) (by decide) (by decide) (by decide),
    full_even_iff (m := 4) (p := 3) (by decide) (by decide) (by decide) (by decide),
    full_even_iff (m := 4) (p := 5) (by decide) (by decide) (by decide) (by decide),
    full_iff_divisibility (m := 1) (p := 1) (by decide) (by decide) (by decide) (by decide),
    full_iff_divisibility (m := 1) (p := 2) (by decide) (by decide) (by decide) (by decide),
    full_iff_divisibility (m := 5) (p := 1) (by decide) (by decide) (by decide) (by decide),
    full_iff_divisibility (m := 5) (p := 3) (by decide) (by decide) (by decide) (by decide),
    full_iff_divisibility (m := 5) (p := 8) (by decide) (by decide) (by decide) (by decide)]
  decide

/-- The twice-through family realizes the sharp span at its central numerator. -/
theorem twice_span {m : ℕ} (hm : 0 < m) (B : ℕ) :
    (∃ t, SpanLE t B ∧ ReadsAt (row (m := m)) ((m : ℝ) / ↑(2 * m + 1 : ℕ)) t) ↔
      2 * m - 2 ≤ B := by
  constructor
  · rintro ⟨t, hs, h⟩
    exact span_ge hm (row_injective m) h hs
  · intro h
    exact ⟨fun j ↦ 2 * j.val, fun j k ↦ by dsimp; omega,
      (readsAt_iff_gridReads (by omega)).mpr twice_grid⟩

/-- At 4/11 a full table exists, but the twice-through walk fails under every mask. -/
theorem prescribed :
    Full 5 4 11 ∧ ∀ v : Word 5, ¬ ∃ t, ReadsAt (masked row v) (4 / 11) t := by
  refine ⟨(full_iff_divisibility (m := 5) (p := 4) (by decide) (by decide) (by decide)
    (by decide)).mpr (by decide), fun v h ↦ ?_⟩
  have he := (TapDomino.span_iff (B := 8) (p := 4) (q := 11) (by decide) (row_injective 5)
    (by decide) (.inr rfl) v).mpr ⟨by decide, by norm_num; exact h⟩
  have hn := (twice_iff (p := 4) (by decide) (by decide) (by decide) (by decide) v).mp he
  omega

/-- Even at the correct numerator, alternating the mask can make the table impossible. -/
theorem bad_mask :
    ¬ ∃ t, SpanLE t 6 ∧ ReadsAt (masked row ![true, false, true, false]) (4 / 9) t := by
  have h := twice_iff (B := 6) (p := 4) (m := 4) (by decide) (by decide) (by decide)
    (by decide) ![true, false, true, false]
  norm_num at h
  rw [h]
  decide

private def taps : Fin 8 → ℕ := ![0, 2, 4, 7, 9, 11, 12, 14]

private def cells : Fin 15 → Fin 17 := ![0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

private theorem distinct :
    Function.Injective (fun i j ↦ gridBit 3 17 (cells i).val (taps j)) := by
  unfold Function.Injective
  decide

/-- The canonical progression loses two rows. An overlapping pair of tap times
recovers one, which is optimal by the divisibility obstruction. -/
theorem submaximal :
    (language (3 / 17) (fun i : Fin 8 ↦ 2 * i.val)).card = 14 ∧
    (language (3 / 17) ![0, 2, 4, 7, 9, 11, 12, 14]).card = 15 ∧
      ∀ t : Fin 8 → ℕ, (language (3 / 17) t).card ≤ 15 := by
  classical
  have hn : ¬ Full 8 3 17 := by
    rw [full_iff_divisibility (m := 8) (p := 3) (by decide) (by decide) (by decide) (by decide)]
    decide
  have hu (t : Fin 8 → ℕ) : (language (3 / 17) t).card ≤ 15 := by
    by_contra! h
    apply hn
    apply (full_iff_language (by decide)).mpr
    have hl := card_language_le (by decide) (3 / 17) t
    exact ⟨t, by norm_num; omega⟩
  refine ⟨?_, (hu taps).antisymm ?_, hu⟩
  · have h := TapDomino.count (m := 8) (p := 3) (by decide) (by decide) (by decide) (by decide)
    norm_num [repeats] at h
    exact h
  · let f := fun i j ↦ gridBit 3 17 (cells i).val (taps j)
    have hs : Finset.univ.image f ⊆ language (3 / 17) taps := by
      intro w hw
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
      have hg : GridReads (fun _ : Fin 16 ↦ f i) 3 17 taps :=
        fun _ ↦ ⟨cells i, fun _ ↦ rfl⟩
      have hr := (readsAt_iff_gridReads (by decide)).mpr hg
      norm_num at hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr 0⟩
    have hc := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ distinct, Finset.card_univ, Fintype.card_fin] at hc
    exact hc

#print axioms cuts_injective
#print axioms residues_injective
#print axioms canonical
#print axioms TapDomino.span_iff
#print axioms full_even_iff
#print axioms full_iff_divisibility
#print axioms TapDomino.count
#print axioms twice_iff
#print axioms real_span
#print axioms boundaries
#print axioms twice_span
#print axioms prescribed
#print axioms bad_mask
#print axioms submaximal

end TDCSG.Tiling.TapDominoCheck

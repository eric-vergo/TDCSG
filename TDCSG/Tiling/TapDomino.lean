/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.TapDominoCount
public import TDCSG.Tiling.TapDominoTwice
public import TDCSG.Tiling.TapDominoEven

/-! # Which rational slopes attain the maximal number of mechanical readings? -/

@[expose] public section

open TDCSG.Tiling.PatternSynthesis

namespace TDCSG.Tiling.TapDomino

variable {m p q a : ℕ}

/-- Equivalent formulation using the number of distinct readings, without fixing a table. -/
theorem full_iff_language (hm : 0 < m) :
    Full m p q ↔ ∃ tap : Fin m → ℕ, (language ((p : ℝ) / q) tap).card = 2 * m := by
  classical
  constructor
  · rintro ⟨T, hi, tap, h⟩
    refine ⟨tap, (card_language_le hm _ _).antisymm ?_⟩
    have hs : Finset.univ.image T ⊆ language ((p : ℝ) / q) tap := by
      intro w hw
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i⟩
    simpa [Finset.card_image_of_injective _ hi] using Finset.card_le_card hs
  · rintro ⟨tap, ht⟩
    let e : Fin (2 * m) ≃ ↥(language ((p : ℝ) / q) tap) :=
      Fintype.equivOfCardEq (by simp [ht])
    exact ⟨fun i ↦ (e i).val, fun _ _ h ↦ e.injective (Subtype.ext h), tap,
      fun i ↦ (Finset.mem_filter.mp (e i).property).2⟩

/-- Maximality for arbitrary taps at either tight denominator is equivalent to
maximality for the single progression of even taps. -/
theorem full_iff_card (hm : 0 < m) (hpq : p < q) (hq : q = 2 * m ∨ q = 2 * m + 1) :
    Full m p q ↔
      (language ((p : ℝ) / q) (fun i : Fin m ↦ 2 * i.val)).card = 2 * m := by
  rw [full_iff hm hpq hq, language_eq hm hpq (by omega),
    show 2 * m = (Finset.univ : Finset (Fin m × Fin 2)).card by simp [mul_comm],
    Finset.card_image_iff, Finset.coe_univ, Set.injOn_univ]

private theorem repeats_le (ha : 0 < a) (ham : a ≤ m) :
    repeats m a ≤ 1 ↔ a = m ∨ ¬ a ∣ m ∧ ¬ a ∣ m + 1 := by
  by_cases h : a ∣ m
  · obtain ⟨d, hd⟩ := h
    have hd' : 0 < d := by by_contra! h; simp [show d = 0 by omega] at hd; omega
    have : a ∣ m := ⟨d, hd⟩
    rw [repeats, ite_eq_left this, Nat.div_eq_of_eq_mul_right ha hd]
    constructor
    · intro h
      left
      simpa [show d = 1 by omega] using hd.symm
    · rintro (rfl | h')
      · exact le_of_eq (Nat.eq_of_mul_eq_mul_left ha (by rw [mul_one]; exact hd.symm))
      · exact (h'.1 this).elim
  · have hne : a ≠ m := by rintro rfl; exact h (dvd_refl _)
    by_cases h' : a ∣ m + 1
    · obtain ⟨d, hd⟩ := h'
      have hd' : 1 < d := by
        by_contra! hl
        rcases show d = 0 ∨ d = 1 by omega with he | he <;> simp [he] at hd
        omega
      have : a ∣ m + 1 := ⟨d, hd⟩
      simp [repeats, h, hne, this, Nat.div_eq_of_eq_mul_right ha hd, not_le.mpr hd']
    · simp [repeats, h, h']

/-- At the first odd denominator, the shorter numerator must equal the width
or divide neither the width nor its successor. This tests existence of some table. -/
theorem full_iff_divisibility (hm : 0 < m) (hp : 0 < p) (hpq : p < 2 * m + 1)
    (hc : p.Coprime (2 * m + 1)) :
    Full m p (2 * m + 1) ↔
      let a := min p (2 * m + 1 - p)
      a = m ∨ ¬ a ∣ m ∧ ¬ a ∣ m + 1 := by
  dsimp only
  rw [full_iff_card hm hpq (.inr rfl), count hm hp hpq hc,
    ← repeats_le (by omega) (by omega)]
  omega

end TDCSG.Tiling.TapDomino

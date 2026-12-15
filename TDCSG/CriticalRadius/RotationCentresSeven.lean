/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.RotationCentresScale
import TDCSG.CriticalRadius.SevenChordCopy
import TDCSG.CriticalRadius.QuarticCosets

/-!
# Sevenfold rotation centres and fixed slopes

A shifted pair of even folded words realizes a copy of a slightly larger
sevenfold model. Its exact rotation centres accumulate at the origin.
Every strictly larger physical radius supports each irrational slope in the
real cubic field at that same base.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.RotationCentres

open Complex Equiv Set Sturmian
open scoped ComplexConjugate

local notation "B" => (1.623576155884372 : ℝ)
local notation "S" => (1.623576156 : ℝ)
local notation "ζ" => FoldedWalk.zeta 7
local notation "β" => ((0.000000424624793969362 : ℂ) * I)
local notation "u₇" => Letter.factor 7 Letter.a

/-- The shifted folded certificate fits a model of radius `1.623576156`
inside radius `1.623576155884372`. The two sizes are rational. -/
theorem seven_copy :
    ∃ (C : ℂ) (g : Perm ℂ), C ≠ 0 ∧ IsAlgebraic ℚ C ∧ g ∈ GG 7 7 B B ∧
      ∀ z ∈ rightDisk S, g (C * z) = C * permB 7 S z := by
  obtain ⟨w, v, hw, hv, hvalidw, hvalidv, hd, hres⟩ := Seven.exists_shifted_folded_words
  have hsep : 1.5636 ≤ ‖ζ ^ 1 - ζ ^ 6‖ := by
    rw [pow_one]
    exact Seven.zeta_sub_zeta_pow_six_norm_lower_strong
  have hpos := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1.5636) hsep
  have hparts := sub_ne_zero.mp (norm_pos_iff.mp hpos)
  have hrot : ζ ^ 6 = ζ ^ 1 * ζ ^ 5 := by rw [pow_one, ← pow_succ']
  have hpow : (ζ ^ 5) ^ 4 = u₇ := by
    rw [← pow_mul, show 5 * 4 = 7 * 2 + 6 by decide, pow_add, pow_mul,
      FoldedWalk.zeta_pow_order (by decide), one_pow, one_mul, ← Seven.Coeffs.conj_zeta,
      ← FoldedWalk.conj_factor_a, conj_conj]
  refine LocalCopy.exists_algebraic_scaled_right_of_shifted_words (by decide) hw hv
    hvalidw hvalidv hrot hpow hparts hd ?_
  let d := FoldedWalk.word 7 w (ζ ^ 6 / 2) - FoldedWalk.word 7 v (ζ ^ 1 / 2)
  let c := d / (ζ ^ 1 - ζ ^ 6)
  have hcb : ‖c - β‖ ≤ 0.00000000000018867 := by
    rw [show c - β = (d - (ζ ^ 1 - ζ ^ 6) * β) / (ζ ^ 1 - ζ ^ 6) by
      rw [sub_div, mul_div_cancel_left₀ _ (norm_pos_iff.mp hpos)], norm_div, div_le_iff₀ hpos]
    change ‖d - (ζ ^ 1 - ζ ^ 6) * β‖ ≤ 0.000000000000295 at hres
    linarith only [hsep, hres]
  have hb : ‖β‖ = 0.000000424624793969362 := by norm_num [norm_mul]
  have hc := (norm_le_norm_sub_add c β).trans (add_le_add hcb hb.le)
  intro x hx
  change ‖x - c‖ ≤ S * ‖c‖ at hx
  refine (norm_sub_le_norm_sub_add_norm_sub x c β).trans ?_
  linarith only [hx, hc, hcb]

/-- All powers of one algebraic contraction are legal rotation centres for
one fixed primitive seventh root. -/
theorem seven_centres :
    ∃ C : ℂ, IsAlgebraic ℚ C ∧ 0 < ‖C‖ ∧ ‖C‖ < 1 ∧
      ∀ k : ℕ, C ^ k ∈ sites 7 B u₇ := by
  obtain ⟨C, g, hC, ha, hg, h⟩ := seven_copy
  obtain ⟨hc, hp, -⟩ := scaled_centres (by decide) (by norm_num) (by norm_num) hC hg h
  exact ⟨C, ha, norm_pos_iff.mpr hC, hc, hp⟩

/-- The origin itself has infinite orbit at the certified physical radius. -/
theorem seven_zero : (orbit 7 7 B B 0).Infinite := by
  obtain ⟨C, g, hC, -, hg, h⟩ := seven_copy
  exact scaled_origin (by decide) (by norm_num) (by norm_num) hC hg h

theorem seven_upper : criticalRadius 7 ≤ B :=
  criticalRadius_le (infinite_GG_of_infinite_orbit seven_zero)

/-- The all-phase conclusion is unconditional above the certified radius.
For a fixed slope and displacement cutoff, one pair of words serves every phase. -/
theorem seven_anchored {a s : ℝ} (hs : B < s) (ha : Irrational a) (ha' : a ∈ Ioo 0 1)
    (hk : (a : ℂ) ∈ cyclotomicField 7) : Anchored 7 s 0 a := by
  obtain ⟨C, g, hC, -, hg, h⟩ := seven_copy
  exact scaled_anchored (by decide) (by decide) (by norm_num) (by norm_num) hC hg h hs ha ha' hk

/-- Algebraic two-word prices come below every strict enlargement of the
certificate, but are always strictly above the first infinite-orbit radius. -/
theorem seven_prices {s : ℝ} (hs : B < s) :
    ∃ t ∈ wordPrices 7 u₇ 11, criticalRadius 7 < t ∧ t < s ∧ IsAlgebraic ℚ t := by
  obtain ⟨C, g, hC, -, hg, h⟩ := seven_copy
  have hi := (scaled_centres (by decide) (by norm_num) (by norm_num) hC hg h).2.2
  have hroot := isPrimitiveRoot_factor (n := 7) (by decide)
  have hu := hroot.ne_one (by decide)
  obtain ⟨t, ht, hts⟩ := cheaper_words hu (by norm_num : (0 : ℝ) < 11) hi hs
  obtain ⟨r, ⟨p, -, hp⟩, hrt⟩ := cheaper_orbit (by decide)
    (mt (hroot.pow_eq_one_iff_dvd 12).mp (by decide)) le_rfl (wordPrices_subset ht)
  exact ⟨t, ht, (criticalRadius_le (infinite_GG_of_infinite_orbit hp)).trans_lt hrt, hts,
    algebraic_wordPrice (by decide) hu (isAlgebraic_natCast 11) ht⟩

end TDCSG.CriticalRadius.RotationCentres

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.RestrictedCycleWord
import TDCSG.CriticalRadius.SevenClosePair

/-!
# A sevenfold substitution with one boundary direction

Rotate the shifted folded pair into a bridge between two rotations of one point.
An antilinear map fixes the half-unit seed and transports every legal word into
the same disk. Its second iterate is a positive homothety.
-/

@[expose] public section

open Complex Set
open scoped ComplexConjugate

namespace TDCSG.CriticalRadius.RestrictedCycle

open FoldedWalk

local notation "ζ" => zeta 7
local notation "β" => ((0.000000424624793969362 : ℂ) * I)
local notation "r" => (1.6235761558844 : ℝ)
local notation "s" => (0.81178738853119 : ℝ)

private theorem gen (i : ℕ) : ∃ m : ℕ, (ζ ^ 2) ^ (m + 1) = conj (ζ ^ i) := by
  refine ⟨3 * i + 6, ?_⟩
  rw [map_pow, Seven.Coeffs.conj_zeta, ← pow_mul, ← pow_mul,
    show 2 * (3 * i + 6 + 1) = 6 * i + 7 * 2 by omega,
    pow_add, pow_mul ζ 7, zeta_pow_order (by decide), one_pow, mul_one]

private theorem bridge :
    ∃ (c : ℂ) (j : ℕ) (w : List ℕ), 0 < ‖2 * c‖ ∧ ‖2 * c‖ < 1 ∧
      ‖2 * c‖ * (r / 2) ≤ r / 2 - s ∧ Even (j :: w).length ∧
      Walk 7 s (j :: w) (1 / 2 + c) (ζ ^ 2 * (1 / 2 + c)) := by
  obtain ⟨w, v, hw, hv, hp, hq, hd, herr⟩ := Seven.exists_shifted_folded_words
  let d := word 7 w (ζ ^ 6 / 2) - word 7 v (ζ ^ 1 / 2)
  let c := d / (ζ ^ 1 - ζ ^ 6)
  have hsep : 1.5636 ≤ ‖ζ ^ 1 - ζ ^ 6‖ := by
    rw [pow_one]
    exact Seven.zeta_sub_zeta_pow_six_norm_lower_strong
  have hpos : 0 < ‖ζ ^ 1 - ζ ^ 6‖ := lt_of_lt_of_le (by norm_num) hsep
  have hne := norm_pos_iff.mp hpos
  have hc : c ≠ 0 := div_ne_zero hd hne
  have hcb : ‖c - β‖ ≤ 0.00000000000019 := by
    rw [show c - β = (d - (ζ ^ 1 - ζ ^ 6) * β) / (ζ ^ 1 - ζ ^ 6) by
      rw [sub_div, mul_div_cancel_left₀ _ hne], norm_div, div_le_iff₀ hpos]
    change ‖d - (ζ ^ 1 - ζ ^ 6) * β‖ ≤ _ at herr
    linarith only [hsep, herr]
  have hb : ‖β‖ = 0.000000424624793969362 := by norm_num [norm_mul]
  have hu := (norm_le_norm_sub_add c β).trans (add_le_add hcb hb.le)
  have shift (i : ℕ) : ‖ζ ^ i * (c - β)‖ ≤ 0.00000000000019 := by
    rwa [norm_mul, LocalCopy.norm_zeta_pow, one_mul]
  have adapt (i : ℕ) (l : List ℕ) (he : Even l.length)
      (hl : FoldedWalk.WordValid 7 0.811787388531 l (ζ ^ i / 2 + ζ ^ i * β)) :
      Walk 7 s l (ζ ^ i * (1 / 2 + c)) (word 7 l (ζ ^ i / 2) + ζ ^ i * c) := by
    refine ⟨?_, ?_⟩
    · rw [show ζ ^ i * (1 / 2 + c) = ζ ^ i / 2 + ζ ^ i * β + ζ ^ i * (c - β) by ring]
      convert LocalCopy.wordValid_add hl (shift i) using 1
      norm_num
    · rw [show ζ ^ i * (1 / 2 + c) = ζ ^ i / 2 + ζ ^ i * c by ring,
        LocalCopy.word_add, he.neg_one_pow, one_mul]
  have hp' := adapt 6 w hw hp
  have hq' := adapt 1 v hv hq
  have hab : word 7 w (ζ ^ 6 / 2) + ζ ^ 6 * c = word 7 v (ζ ^ 1 / 2) + ζ ^ 1 * c := by
    have hh : c * (ζ ^ 1 - ζ ^ 6) = d := div_mul_cancel₀ _ hne
    unfold d at hh
    linear_combination -hh
  rw [hab] at hp'
  have hh := (hp'.append hq'.reverse).rotate 1
  rw [← mul_assoc, ← pow_add, show 1 + 6 = 7 by decide, zeta_pow_order (by decide),
    one_mul, ← mul_assoc, ← pow_add] at hh
  have hlen : Even ((w ++ v.reverse).map (1 + ·)).length := by
    rw [List.length_map, List.length_append, List.length_reverse]
    exact hw.add hv
  have hnn : 1 / 2 + c ≠ (0 : ℂ) := by
    intro h
    have he : c = -(1 / 2 : ℂ) := by linear_combination h
    rw [he] at hu
    norm_num at hu
  generalize (w ++ v.reverse).map (1 + ·) = u at hlen hh
  cases u with
  | nil =>
    have he : 1 / 2 + c = ζ ^ 2 * (1 / 2 + c) := hh.2
    have hx : ζ ^ 2 = 1 := mul_right_cancel₀ hnn (by rw [one_mul]; exact he.symm)
    exact False.elim ((show ¬ 7 ∣ 2 by decide)
      (((Complex.isPrimitiveRoot_exp 7 (by decide)).pow_eq_one_iff_dvd 2).mp hx))
  | cons j l =>
    refine ⟨c, j, l, norm_pos_iff.mpr (mul_ne_zero two_ne_zero hc), ?_, ?_, hlen, hh⟩ <;>
      rw [norm_mul, Complex.norm_two] <;> linarith only [hu]

/-- Every switch has an odd palindromic replacement. Both boundary maps are constant. -/
theorem replacements_seven :
    ∃ (c : ℂ) (j : ℕ) (σ : ℕ → List ℕ), 0 < ‖2 * c‖ ∧ ‖2 * c‖ < 1 ∧
      (∀ i, ∃ u : List ℕ, σ i = j :: (u ++ [j]) ∧ (σ i).reverse = σ i ∧ Odd (σ i).length) ∧
      (∀ y, ‖y‖ ≤ r / 2 → ‖chart c y‖ ≤ r / 2) ∧ Replaces 7 (r / 2) c σ := by
  obtain ⟨c, j, w, hc, hl, hfit, he, h⟩ := bridge
  obtain ⟨σ, hb, hs⟩ := exists_replacements h he gen hfit
  refine ⟨c, j, σ, hc, hl, hb, fun y hy ↦ ?_, hs⟩
  apply (norm_sub_le ..).trans
  rw [norm_mul, norm_conj]
  linarith only [h.1.norm_le, mul_le_mul_of_nonneg_left hy hc.le, hfit]

variable {c : ℂ}

/-- The folded representative of the origin is fixed in every chart. -/
@[simp] theorem chart_half (c : ℂ) : chart c (1 / 2) = 1 / 2 := by
  simp [chart, map_ofNat]
  ring

/-- Two substitution rounds act on offsets by a positive scalar for nonzero `c`. -/
theorem chart_twice (c z : ℂ) :
    chart c (chart c z) - 1 / 2 = (‖2 * c‖ : ℂ) ^ 2 * (z - 1 / 2) := by
  rw [← Complex.mul_conj']
  simp [chart, map_ofNat]
  ring

private theorem one_switch : Walk 7 (r / 2) [1] (1 / 2) (ζ - 1 / 2) := by
  have hsq : ‖ζ - 1 / 2‖ ^ 2 = 5 / 4 - (ζ).re := by
    have hz : ‖ζ‖ = 1 := Letter.norm_factor ..
    have he := Complex.sq_norm_sub_sq_re ζ
    rw [hz] at he
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num
    nlinarith only [he]
  have hnorm : ‖ζ - 1 / 2‖ ≤ r / 2 := by
    rw [Seven.Coeffs.zeta_re] at hsq
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    linarith only [hsq, Seven.Coeffs.theta_bounds.1]
  exact ⟨⟨by norm_num, by rw [wordValid_nil, step_apply, pow_one]; exact hnorm⟩, by simp⟩

/-- The images of one legal switch have nonzero, strictly shrinking lengths. -/
theorem infinite_zero_seven : (orbit 7 7 r r 0).Infinite := by
  obtain ⟨c, _, σ, hp, hl, _, hm, hs⟩ := replacements_seven
  let a := ζ - 1 / 2
  have reach (m : ℕ) :
      ∃ w : List ℕ, Walk 7 (r / 2) w (1 / 2) ((chart c)^[m] a) := by
    induction m with
    | zero => exact ⟨[1], one_switch⟩
    | succ m ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨w.flatMap σ, ?_⟩
      simpa only [Function.iterate_succ_apply', chart_half] using hs.walk hm hw
  let f (m : ℕ) := physical ((chart c)^[m] a)
  have hf (m : ℕ) : ‖f m‖ = ‖2 * c‖ ^ m * ‖physical a‖ := by
    induction m with
    | zero => simp [f]
    | succ m ih =>
      have he : f (m + 1) = -(2 * c) * conj (f m) := by
        simp [f, Function.iterate_succ_apply', physical, chart, map_ofNat]
        ring
      rw [he, norm_mul, norm_neg, norm_conj, ih, pow_succ']
      ring
  have ha : physical a ≠ 0 := by
    intro he
    apply (Complex.isPrimitiveRoot_exp 7 (by decide)).ne_one (by decide)
    change ζ = 1
    unfold physical a at he
    linear_combination (1 / 2 : ℂ) * he
  have hi : Function.Injective f := by
    intro m l h
    have he := congrArg norm h
    rw [hf, hf] at he
    exact (pow_right_strictAnti₀ hp hl).injective (mul_right_cancel₀ (norm_ne_zero_iff.mpr ha) he)
  have hsub : range f ⊆ symmetrizedOrbit 7 r 0 := by
    rintro _ ⟨m, rfl⟩
    obtain ⟨w, hw⟩ := reach m
    unfold f
    rw [← hw.2]
    refine word_mem_symmetrizedOrbit (by decide) hw.1 ?_
    rw [show physical (1 / 2) = 0 by unfold physical; ring]
    exact mem_iUnion₂.mpr ⟨_, mem_insert _ _, mem_orbit_self ..⟩
  exact fun h ↦ infinite_range_of_injective hi ((finite_symmetrizedOrbit (by decide) h).subset hsub)

/-- Radius obtained by fitting the same folded disk inside the shifted pair. -/
theorem criticalRadius_le_restricted : criticalRadius 7 ≤ r :=
  criticalRadius_le (infinite_GG_of_infinite_orbit infinite_zero_seven)

end TDCSG.CriticalRadius.RestrictedCycle

end

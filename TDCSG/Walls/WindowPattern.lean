/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.WindowLimit

/-!
# Exact stabilization of the rescaled switch patterns

On every fixed closed ball the normalized pattern at pair budget ⌊p F_{k+2}/q⌋ eventually
equals the restriction of the limiting pattern to that ball.
-/

@[expose] public section

open Filter
open scoped goldenRatio

namespace TDCSG.Five.Label

/-- The physical pattern at budget 2 F_{k+2}, in units of 2(φ − 1)^k. -/
def switchPattern (k : ℕ) : Set ℂ :=
  {z | ∃ a : Label, weight a = 0 ∧ proj a = ((φ : ℂ) - 1) ^ k * z ∧
    switchLength a ≤ 2 * Nat.fib (k + 2)}

/-- The rescaled physical pattern at pair budget ⌊3 F_{k+2}/2⌋. -/
def thirdSwitchPattern (k : ℕ) : Set ℂ :=
  {z | ∃ a : Label, weight a = 0 ∧ proj a = ((φ : ℂ) - 1) ^ k * z ∧
    switchLength a ≤ 2 * (3 * Nat.fib (k + 2) / 2)}

/-- The rescaled physical pattern at pair budget ⌊p F_{k+2}/q⌋. -/
def rationalSwitchPattern (p q k : ℕ) : Set ℂ :=
  {z | ∃ a : Label, weight a = 0 ∧ proj a = ((φ : ℂ) - 1) ^ k * z ∧
    switchLength a ≤ 2 * (p * Nat.fib (k + 2) / q)}

theorem proj_goldenStep_iterate (k : ℕ) (a : Label) :
    proj (goldenStep^[k] a) = ((φ : ℂ) - 1) ^ k * proj a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', proj_goldenStep, ih, pow_succ', mul_assoc]

theorem norm_internal_goldenStep_iterate (k : ℕ) (a : Label) :
    ‖internal (goldenStep^[k] a)‖ = φ ^ k * ‖internal a‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', norm_internal_goldenStep, ih, pow_succ', mul_assoc]

/-- Rescaling by the golden unit reindexes the entire weight-zero layer. -/
theorem goldenStep_iterate_bijOn (k : ℕ) :
    Set.BijOn (goldenStep^[k]) {a | weight a = 0} {a | weight a = 0} := by
  refine ⟨fun _ h ↦ weight_goldenStep_iterate k h, ?_, ?_⟩
  · intro a ha b hb he
    have hp := congrArg proj he
    rw [proj_goldenStep_iterate, proj_goldenStep_iterate] at hp
    have hn : (φ : ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_pos.mpr Real.one_lt_goldenRatio).ne'
    exact eq_of_weight_proj (Eq.trans ha (Eq.symm hb)) (mul_left_cancel₀ (pow_ne_zero k hn) hp)
  · intro b hb
    obtain ⟨a, ha, he, -, -⟩ := golden_preimage k hb
    exact ⟨a, ha, he⟩

theorem mem_rationalSwitchPattern_iff (p q k : ℕ) (z : ℂ) :
    z ∈ rationalSwitchPattern p q k ↔ ∃ a : Label, weight a = 0 ∧ proj a = z ∧
      switchLength (goldenStep^[k] a) ≤ 2 * (p * Nat.fib (k + 2) / q) := by
  constructor
  · rintro ⟨b, hb, hp, hl⟩
    obtain ⟨a, ha, rfl⟩ := (goldenStep_iterate_bijOn k).surjOn hb
    rw [proj_goldenStep_iterate] at hp
    have hn : (φ : ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_pos.mpr Real.one_lt_goldenRatio).ne'
    exact ⟨a, ha, mul_left_cancel₀ (pow_ne_zero k hn) hp, hl⟩
  · rintro ⟨a, ha, rfl, hl⟩
    exact ⟨_, weight_goldenStep_iterate k ha, proj_goldenStep_iterate k a, hl⟩

theorem norm_internal_le_of_switchLength {p q : ℕ} {a : Label} {k : ℕ}
    (hl : switchLength (goldenStep^[k] a) ≤ 2 * (p * Nat.fib (k + 2) / q)) :
    ‖internal a‖ ≤ 2 * p * φ := by
  apply le_of_mul_le_mul_left _ (pow_pos Real.goldenRatio_pos k)
  rw [← norm_internal_goldenStep_iterate]
  refine (norm_internal_le_switchLength _).trans ?_
  have hf : (switchLength (goldenStep^[k] a) : ℝ) ≤ 2 * (p * (Nat.fib (k + 2) : ℝ)) := by
    exact_mod_cast hl.trans (Nat.mul_le_mul_left 2 (Nat.div_le_self _ _))
  refine hf.trans ?_
  rw [Nat.fib_add_two, Nat.cast_add]
  have he := Real.goldenRatio_mul_fib_succ_add_fib k
  rw [pow_succ] at he
  have hh : (Nat.fib k : ℝ) + Nat.fib (k + 1) ≤ φ ^ k * φ := by
    linarith [mul_nonneg (sub_pos.mpr Real.one_lt_goldenRatio).le
      (Nat.cast_nonneg (α := ℝ) (Nat.fib (k + 1)))]
  linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) p)]

theorem norm_internal_le_of_labelGauge {p q : ℕ} (hq : 0 < q) {a : Label} (hw : weight a = 0)
    (hg : (q : ℝ) * labelGauge a ≤ 2 * p * (2 + (φ - 1))) : ‖internal a‖ ≤ 2 * p * φ := by
  obtain ⟨k, hk⟩ := (eventually_rational_switchLength_iff p q hq hw).exists
  exact norm_internal_le_of_switchLength (hk.mpr hg)

/-- The eventual decision is simultaneous for all labels in a fixed physical ball. -/
theorem eventually_rational_switchLength_iff_uniform (p q : ℕ) (hq : 0 < q) (R : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ a : Label, weight a = 0 → ‖proj a‖ ≤ R →
      (switchLength (goldenStep^[k] a) ≤ 2 * (p * Nat.fib (k + 2) / q) ↔
        (q : ℝ) * labelGauge a ≤ 2 * p * (2 + (φ - 1))) := by
  have hs := finite_window 0 R (2 * p * φ)
  filter_upwards [(eventually_all_finite hs).mpr
    (fun a ha ↦ eventually_rational_switchLength_iff p q hq ha.1)] with k hk
  intro a hw hr
  by_cases hu : ‖internal a‖ ≤ 2 * p * φ
  · exact hk a ⟨hw, hr, hu⟩
  · exact iff_of_false (mt norm_internal_le_of_switchLength hu)
      (mt (norm_internal_le_of_labelGauge hq hw) hu)

/-- Every bounded patch of the limiting pattern eventually occurs exactly at every level. -/
theorem eventually_rationalSwitchPattern_eq (p q : ℕ) (hq : 0 < q) (R : ℝ) :
    ∀ᶠ k : ℕ in atTop, rationalSwitchPattern p q k ∩ Metric.closedBall 0 R =
      rationalSwitchLimit p q ∩ Metric.closedBall 0 R := by
  filter_upwards [eventually_rational_switchLength_iff_uniform p q hq R] with k hk
  ext z
  simp only [Set.mem_inter_iff, mem_rationalSwitchPattern_iff, Metric.mem_closedBall,
    dist_zero_right]
  constructor
  · rintro ⟨⟨a, hw, rfl, hl⟩, hr⟩
    exact ⟨⟨a, hw, rfl, (hk a hw hr).mp hl⟩, hr⟩
  · rintro ⟨⟨a, hw, rfl, hg⟩, hr⟩
    exact ⟨⟨a, hw, rfl, (hk a hw hr).mpr hg⟩, hr⟩

theorem mem_switchPattern_iff (k : ℕ) (z : ℂ) :
    z ∈ switchPattern k ↔ ∃ a : Label, weight a = 0 ∧ proj a = z ∧
      switchLength (goldenStep^[k] a) ≤ 2 * Nat.fib (k + 2) := by
  simpa only [switchPattern, rationalSwitchPattern, one_mul, Nat.div_one] using
    mem_rationalSwitchPattern_iff 1 1 k z

theorem eventually_switchPattern_eq (R : ℝ) :
    ∀ᶠ k : ℕ in atTop, switchPattern k ∩ Metric.closedBall 0 R =
      switchLimit ∩ Metric.closedBall 0 R := by
  simpa [rationalSwitchPattern, rationalSwitchLimit, switchPattern, switchLimit] using
    eventually_rationalSwitchPattern_eq 1 1 (by decide) R

theorem thirdSwitchLimit_eq_rational : thirdSwitchLimit = rationalSwitchLimit 3 2 := by
  ext z
  simp only [thirdSwitchLimit, rationalSwitchLimit, Set.mem_ofPred_eq, Nat.cast_ofNat]
  apply exists_congr
  intro a
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> linarith

theorem eventually_thirdSwitchPattern_eq (R : ℝ) :
    ∀ᶠ k : ℕ in atTop, thirdSwitchPattern k ∩ Metric.closedBall 0 R =
      thirdSwitchLimit ∩ Metric.closedBall 0 R := by
  rw [thirdSwitchLimit_eq_rational]
  exact eventually_rationalSwitchPattern_eq 3 2 (by decide) R

end TDCSG.Five.Label

end

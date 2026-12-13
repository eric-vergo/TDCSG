/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.Coset
public import TDCSG.Walls.Intrinsic
import all TDCSG.Walls.WindowLimit

/-!
# Local stabilization of the uncoloured observable pattern

On every fixed closed ball and at budget ⌊p F_{k+2}/q⌋, the observable pattern
eventually equals the union of the left window and the kth right residue window.
The threshold is uniform over all positive radii.
-/

@[expose] public section

open Filter Topology TDCSG.Five TDCSG.Five.Label
open scoped goldenRatio

namespace TDCSG.Exterior

/-- All observable centres in the normalized coordinates about −1. -/
def observablePattern (r : ℝ) (k m : ℕ) : Set ℂ :=
  {z | Observable r m (-1 + 2 * (((φ : ℂ) - 1) ^ k * z))}

/-- The right layer of the limiting window in phase k. -/
def rightLimit (p q k : ℕ) : Set ℂ :=
  {z | ∃ b : Label, weight b = 0 ∧ InCoset k b ∧ proj b = 5 * z ∧
    (q : ℝ) * labelGauge b ≤ 10 * p * (2 + (φ - 1))}

/-- The union of the two layers, with no left or right marking. -/
def observableLimit (p q k : ℕ) : Set ℂ := rationalSwitchLimit p q ∪ rightLimit p q k

/-- The right layer with its exact, finite switch budget. -/
def rightPattern (k m : ℕ) : Set ℂ :=
  {z | ∃ b : Label, weight b = 0 ∧ InCoset k b ∧ proj b = 5 * z ∧
    switchLength (goldenStep^[k] b - cosetOffset) ≤ 10 * m}

theorem observablePattern_eq {r : ℝ} (hr : 0 < r) (p q k : ℕ) :
    observablePattern r k (p * Nat.fib (k + 2) / q) =
      rationalSwitchPattern p q k ∪ rightPattern k (p * Nat.fib (k + 2) / q) := by
  ext z
  simp only [observablePattern, Set.mem_ofPred_eq, observable_iff hr, Set.mem_union,
    rationalSwitchPattern, rightPattern, ← rightLayer_iff]
  constructor
  · rintro ⟨a, hw, hl, h | h⟩
    · exact .inl ⟨a, hw, by linear_combination -h / 2, hl⟩
    · exact .inr ⟨a, hw, by linear_combination -h / 2, hl⟩
  · rintro (⟨a, hw, h, hl⟩ | ⟨a, hw, h, hl⟩)
    · exact ⟨a, hw, hl, .inl (by linear_combination -2 * h)⟩
    · exact ⟨a, hw, hl, .inr (by linear_combination -2 * h)⟩

theorem switchLength_cosetOffset : switchLength cosetOffset = 8 := by decide

private theorem length_upper (d : Label) :
    switchLength (d - cosetOffset) ≤ switchLength d + 8 := by
  simpa only [sub_eq_add_neg, switchLength_neg, switchLength_cosetOffset] using
    switchLength_add_le d (-cosetOffset)

private theorem length_lower (d : Label) :
    switchLength d ≤ switchLength (d - cosetOffset) + 8 := by
  simpa only [sub_add_cancel, switchLength_cosetOffset] using
    switchLength_add_le (d - cosetOffset) cosetOffset

private theorem tendsto_length_gap (p q : ℕ) {b : Label} (hw : weight b = 0) :
    Tendsto (fun k : ℕ ↦
      ((q : ℝ) * switchLength (goldenStep^[k + 1] b) - 10 * p * Nat.fib (k + 1 + 2)) /
        Nat.fib (k + 1)) atTop (𝓝 ((q : ℝ) * labelGauge b - 10 * p * (2 + (φ - 1)))) := by
  have ht := tendsto_fib_div_fib_succ_atTop
  rw [show -ψ = φ - 1 by linarith [Real.goldenRatio_add_goldenConj]] at ht
  let D (t : ℝ) := (q : ℝ) * (∑ j, |t * (b j : ℝ) - (goldenStep b j : ℝ)|) - 10 * p * (2 + t)
  have hd : Continuous D := by unfold D; fun_prop
  apply ((hd.tendsto _).comp ht).congr'
  filter_upwards with k
  have hf : 0 < (Nat.fib (k + 1) : ℝ) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  simp only [Function.comp_apply, D, length_at_ratio k hw, Nat.fib_add_two, Nat.cast_add]
  field_simp
  ring

private theorem tendsto_error (q : ℕ) :
    Tendsto (fun k : ℕ ↦ (18 * (q : ℝ)) / Nat.fib (k + 1)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ?_)
  apply tendsto_atTop_mono _ tendsto_id
  intro k
  change k ≤ Nat.fib (k + 1)
  have := Nat.le_fib_add_one (k + 1)
  omega

/-- An eight-unit offset and the loss from rounding the budget are eventually
absorbed by the strict gap at every right-layer label. -/
theorem eventually_right_length_iff (p q : ℕ) (hq : 0 < q) {s : ℕ} {b : Label}
    (hw : weight b = 0) (hc : InCoset s b) :
    ∀ᶠ k : ℕ in atTop,
      switchLength (goldenStep^[k] b - cosetOffset) ≤ 10 * (p * Nat.fib (k + 2) / q) ↔
      (q : ℝ) * labelGauge b ≤ 10 * p * (2 + (φ - 1)) := by
  have hd := tendsto_length_gap p q hw
  have he := tendsto_error q
  have hs {P : ℕ → Prop} (h : ∀ᶠ k : ℕ in atTop, P (k + 1)) : ∀ᶠ k : ℕ in atTop, P k := by
    obtain ⟨n, hn⟩ := eventually_atTop.mp h
    refine eventually_atTop.mpr ⟨n + 1, ?_⟩
    rintro (_ | k) hk
    · omega
    exact hn k (by omega)
  apply hs
  rcases (hc.labelGauge_ne (p := p) hw hq).lt_or_gt with h | h
  · filter_upwards [hd.eventually_lt he.neg (by rw [neg_zero]; exact sub_neg.mpr h)] with k hk
    refine iff_of_true ?_ h.le
    have hf : 0 < (Nat.fib (k + 1) : ℝ) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
    simp only [← neg_div, div_lt_div_iff_of_pos_right hf] at hk
    have hn : q * switchLength (goldenStep^[k + 1] b) + 18 * q <
        10 * p * Nat.fib (k + 1 + 2) := by
      exact_mod_cast (show (q : ℝ) * switchLength (goldenStep^[k + 1] b) + 18 * q <
        10 * p * Nat.fib (k + 1 + 2) by linarith)
    apply le_of_mul_le_mul_left _ hq
    have hu := Nat.mul_le_mul_left q (length_upper (goldenStep^[k + 1] b))
    have hl := Nat.lt_div_mul_add (a := p * Nat.fib (k + 1 + 2)) hq
    nlinarith
  · filter_upwards [he.eventually_lt hd (sub_pos.mpr h)] with k hk
    refine iff_of_false ?_ (not_le.mpr h)
    have hf : 0 < (Nat.fib (k + 1) : ℝ) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
    rw [div_lt_div_iff_of_pos_right hf] at hk
    have hn : 10 * p * Nat.fib (k + 1 + 2) + 18 * q <
        q * switchLength (goldenStep^[k + 1] b) := by
      exact_mod_cast (show 10 * (p : ℝ) * Nat.fib (k + 1 + 2) + 18 * q <
        (q : ℝ) * switchLength (goldenStep^[k + 1] b) by linarith)
    intro hl
    have hu := Nat.mul_le_mul_left q (length_lower (goldenStep^[k + 1] b))
    have hm := Nat.mul_le_mul_left q hl
    nlinarith [Nat.mul_div_le (p * Nat.fib (k + 1 + 2)) q]

private theorem internal_bound {p q k : ℕ} {b : Label}
    (hl : switchLength (goldenStep^[k] b - cosetOffset) ≤ 10 * (p * Nat.fib (k + 2) / q)) :
    ‖internal b‖ ≤ 2 * ((5 * p + 4 : ℕ) : ℝ) * φ := by
  apply norm_internal_le_of_switchLength (q := 1) (k := k)
  rw [Nat.div_one]
  have hf : 0 < Nat.fib (k + 2) := Nat.fib_pos.mpr (by omega)
  nlinarith [length_lower (goldenStep^[k] b), Nat.div_le_self (p * Nat.fib (k + 2)) q]

/-- A single index works for all right-layer candidates in a fixed physical ball. -/
theorem eventually_right_length_iff_uniform (p q : ℕ) (hq : 0 < q) (R : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ b : Label, weight b = 0 → InCoset k b → ‖proj b‖ ≤ R →
      (switchLength (goldenStep^[k] b - cosetOffset) ≤ 10 * (p * Nat.fib (k + 2) / q) ↔
        (q : ℝ) * labelGauge b ≤ 10 * p * (2 + (φ - 1))) := by
  have hs := (finite_window 0 R (2 * ((5 * p + 4 : ℕ) : ℝ) * φ)).inter_of_left
    {b | ∃ s, InCoset s b}
  filter_upwards [(eventually_all_finite hs).mpr (fun b hb ↦
    eventually_right_length_iff p q hq hb.1.1 hb.2.choose_spec)] with k hk
  intro b hw hc hr
  by_cases hu : ‖internal b‖ ≤ 2 * ((5 * p + 4 : ℕ) : ℝ) * φ
  · exact hk b ⟨⟨hw, hr, hu⟩, k, hc⟩
  · refine iff_of_false (mt internal_bound hu) ?_
    intro hg
    obtain ⟨l, hl⟩ := (eventually_right_length_iff p q hq hw hc).exists
    exact hu (internal_bound (hl.mpr hg))

theorem eventually_rightPattern_eq (p q : ℕ) (hq : 0 < q) (R : ℝ) :
    ∀ᶠ k : ℕ in atTop, rightPattern k (p * Nat.fib (k + 2) / q) ∩ Metric.closedBall 0 R =
      rightLimit p q k ∩ Metric.closedBall 0 R := by
  filter_upwards [eventually_right_length_iff_uniform p q hq (5 * R)] with k hk
  ext z
  have hb {b : Label} (hp : proj b = 5 * z) (hr : z ∈ Metric.closedBall 0 R) :
      ‖proj b‖ ≤ 5 * R := by
    rw [hp, norm_mul, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall] using hr) (by norm_num)
  constructor
  · rintro ⟨⟨b, hw, hc, hp, hl⟩, hr⟩
    exact ⟨⟨b, hw, hc, hp, (hk b hw hc (hb hp hr)).mp hl⟩, hr⟩
  · rintro ⟨⟨b, hw, hc, hp, hg⟩, hr⟩
    exact ⟨⟨b, hw, hc, hp, (hk b hw hc (hb hp hr)).mpr hg⟩, hr⟩

/-- The uncoloured pattern agrees exactly with its phase on each fixed ball,
simultaneously for all positive disk radii. -/
theorem eventually_observablePattern_eq (p q : ℕ) (hq : 0 < q) (R : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℝ, 0 < r →
      observablePattern r k (p * Nat.fib (k + 2) / q) ∩ Metric.closedBall 0 R =
        observableLimit p q k ∩ Metric.closedBall 0 R := by
  filter_upwards [eventually_rationalSwitchPattern_eq p q hq R,
    eventually_rightPattern_eq p q hq R] with k hl hr
  intro r h
  rw [observablePattern_eq h, observableLimit, Set.union_inter_distrib_right,
    Set.union_inter_distrib_right, hl, hr]

end TDCSG.Exterior

end

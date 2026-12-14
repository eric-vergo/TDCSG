/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MarkedMeanWindow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Two flags distinguish relabelings of the signed interpolation law

The mark has counterclockwise label one and clockwise coordinate zero. A unit multiplier
acts on counterclockwise labels before observation. Read the same draw at the start and
after k − 1 left turns. The right disk supplies a membership test without moving the site.
-/

@[expose] public section

open Real ZMod Finset

namespace TDCSG.Walls.MarkedMean

noncomputable section

variable {N k : ℕ} [NeZero N] {R ε t : ℝ}

/-- Read twice on one draw, with only the left generator between the two tests. -/
def both (N k : ℕ) (R : ℝ) (z : ℂ) : Prop :=
  flag R z ∧ flag R ((genA N R)^[k - 1] z)

/-- The two flags isolate the first site. -/
theorem Placement.both_iff (P : Placement N R k) (hk : 0 < k) (hN : 2 * k ≤ N)
    (x : ZMod N) : both N k R (P.site x) ↔ x = 0 := by
  rw [both, P.turns, P.accepts, P.accepts, ← ZMod.val_eq_zero]
  have hv : ((↑(k - 1) : ZMod N)).val = k - 1 := val_natCast_of_lt (by omega)
  by_cases hx : x.val < k
  · rw [val_add_of_lt (by omega), hv]
    omega
  · omega

/-- A known prefix shifts the isolated site to any chosen clockwise coordinate. -/
theorem Placement.shift_iff (P : Placement N R k) (hk : 0 < k) (hN : 2 * k ≤ N)
    (x y : ZMod N) :
    both N k R ((genA N R)^[(-y).val] (P.site x)) ↔ x = y := by
  rw [P.turns, P.both_iff hk hN, natCast_zmod_val, ← sub_eq_add_neg, sub_eq_zero]

open Classical in
/-- Total accepted weight when site j has relabeled counterclockwise index a j. -/
def reading (P : Placement N R k) (p : ZMod N → ℝ) (a : (ZMod N)ˣ) : ℝ :=
  ∑ j, if both N k R (P.site (1 - a.val * j)) then p j else 0

/-- The observation reads the weight at the inverse multiplier, including orientation. -/
theorem reading_eq (P : Placement N R k) (hk : 0 < k) (hN : 2 * k ≤ N)
    (p : ZMod N → ℝ) (a : (ZMod N)ˣ) : reading P p a = p (↑a⁻¹) := by
  classical
  have he (j : ZMod N) : both N k R (P.site (1 - a.val * j)) ↔ j = ↑a⁻¹ := by
    rw [P.both_iff hk hN, sub_eq_zero, ← a.inv_mul_eq_iff_eq_mul, mul_one, eq_comm]
  simp [reading, he]

/-- Real site weights on the open interpolation interval. -/
def weight (ε t : ℝ) (j : ZMod N) : ℝ :=
  (1 - ε * cos (π * t) + ε * sin (π * t) * cot ((j.val + t) * (π / N))) / N

private lemma sin_middle {a x : ℝ} (ha : 0 ≤ a) (hx : a ≤ x) (hy : x ≤ π - a) :
    sin a ≤ sin x := by
  have hh : -(π / 2) ≤ a := by linarith [pi_pos]
  by_cases h : x ≤ π / 2
  · exact sin_le_sin_of_le_of_le_pi_div_two hh h hx
  rw [← sin_pi_sub x]
  exact sin_le_sin_of_le_of_le_pi_div_two hh (by linarith) (by linarith)

private lemma cot_gap {a x y : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : y < π)
    (hd : a ≤ y - x) (hd' : y - x ≤ π - a) :
    sin a ≤ cot x - cot y := by
  have hs := sin_middle ha.le hd hd'
  have hp := sin_pos_of_pos_of_lt_pi (by linarith : 0 < a) (by linarith)
  have h₁ := sin_pos_of_pos_of_lt_pi hx (by linarith)
  have h₂ := sin_pos_of_pos_of_lt_pi (by linarith) hy
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, div_sub_div _ _ h₁.ne' h₂.ne',
    le_div_iff₀ (mul_pos h₁ h₂)]
  rw [sin_sub] at hs
  nlinarith [(mul_le_of_le_one_left h₂.le (sin_le_one x)).trans (sin_le_one y)]

private lemma weight_ordered (he : 0 < ε) (ht : 0 < t) (ht' : t < 1)
    {j l : ZMod N} (hj : j.val < l.val) :
    ε * sin (π * t) * sin (π / N) / N ≤ weight ε t j - weight ε t l := by
  let u := π / N
  have hn := NeZero.pos N
  have hu : 0 < u := by unfold u; positivity
  have huN : N * u = π := mul_div_cancel₀ _ (NeZero.ne (N : ℝ))
  have h₁ : (j.val : ℝ) + 1 ≤ l.val := by exact_mod_cast hj
  have h₂ : (l.val : ℝ) + 1 ≤ N := by exact_mod_cast l.val_lt
  have h₃ : 0 ≤ (j.val : ℝ) := by positivity
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht) (by nlinarith [pi_pos])
  have h := cot_gap (x := (j.val + t) * u) (y := (l.val + t) * u)
    hu (by positivity) (by nlinarith) (by nlinarith) (by nlinarith)
  rw [weight, weight, ← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold u at h
  linear_combination ε * sin (π * t) * h

/-- A uniform separation bound for all distinct sites of the interpolation law. -/
theorem weight_gap (he : 0 < ε) (ht : 0 < t) (ht' : t < 1)
    {j l : ZMod N} (hj : j ≠ l) :
    ε * sin (π * t) * sin (π / N) / N ≤ |weight ε t j - weight ε t l| := by
  rcases lt_or_gt_of_ne ((val_injective N).ne hj) with h | h
  · exact (weight_ordered he ht ht' h).trans (le_abs_self _)
  rw [abs_sub_comm]
  exact (weight_ordered he ht ht' h).trans (le_abs_self _)

/-- Half-time weights at deviation size one over twice the order. -/
def half (j : ZMod N) : ℝ := weight (1 / (2 * N)) (1 / 2) j

/-- Every calibrated placement separates any two distinct unit multipliers. -/
theorem reading_gap (P : Placement N R k) (hk : 0 < k) (hN : 2 * k ≤ N)
    {a b : (ZMod N)ˣ} (hab : a ≠ b) :
    1 / (N : ℝ) ^ 3 ≤ |reading P half a - reading P half b| := by
  rw [reading_eq P hk hN, reading_eq P hk hN, half, half]
  have hn := NeZero.pos N
  have hn' : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  refine le_trans ?_ (weight_gap (by positivity) (by norm_num) (by norm_num)
    (fun h ↦ hab (inv_injective (Units.ext h))))
  have hb := mul_le_sin (by positivity : 0 ≤ π / N) (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pi_pos])
  rw [show π * (1 / 2) = π / 2 by ring, sin_pi_div_two, mul_one]
  calc
    _ = 1 / (2 * N) * (2 / π * (π / N)) / N := by field_simp
    _ ≤ _ := by gcongr

omit [NeZero N] in
private lemma half_eq (j : ZMod N) :
    half j = (1 + (1 / (2 * N)) * cot ((j.val + 1 / 2 : ℝ) * (π / N))) / N := by
  rw [half, weight, show π * (1 / 2) = π / 2 by ring, cos_pi_div_two, sin_pi_div_two,
    mul_zero, sub_zero, mul_one]

/-- At the stated half-time scale the observed weights form a strictly positive law. -/
theorem half_mem_laws (N : ℕ) [NeZero N] : half ∈ laws N := by
  let u := π / N
  have hn := NeZero.pos N
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hu : 0 < u := by unfold u; positivity
  have huN : N * u = π := mul_div_cancel₀ _ (NeZero.ne (N : ℝ))
  constructor
  · intro j
    let x : ℝ := (j.val + 1 / 2 : ℝ) * u
    have hj : (j.val : ℝ) + 1 ≤ N := by exact_mod_cast j.val_lt
    have h₁ : 1 / (N : ℝ) ≤ sin x := by
      calc
        _ = 2 / π * (u / 2) := by unfold u; field_simp
        _ ≤ sin (u / 2) := mul_le_sin (by positivity) (by nlinarith)
        _ ≤ _ := sin_middle (by positivity)
          (by unfold x; nlinarith [Nat.cast_nonneg (α := ℝ) j.val])
          (by unfold x; nlinarith)
    have hs : 0 < sin x := lt_of_lt_of_le (by positivity) h₁
    have h₂ : -(N : ℝ) ≤ cot x := by
      rw [cot_eq_cos_div_sin, le_div_iff₀ hs]
      rw [div_le_iff₀ (by positivity)] at h₁
      linarith [neg_one_le_cos x]
    rw [half_eq]
    apply div_pos _ (by positivity)
    change 0 < 1 + (1 / (2 * N)) * cot x
    field_simp
    linarith
  · let e := (Equiv.neg (ZMod N)).trans (Equiv.addLeft (-1))
    have he (j : ZMod N) : half j + half (e j) = 2 / (N : ℝ) := by
      have hj := j.val_lt
      have hv : (e j).val = N - 1 - j.val := by
        have hneg : (-1 : ZMod N).val = N - 1 := by
          cases N with
          | zero => omega
          | succ n => exact val_neg_one n
        change (-1 + -j).val = _
        rw [← sub_eq_add_neg, val_sub (by omega), hneg]
      have hθ : ((e j).val + 1 / 2 : ℝ) * u = π - (j.val + 1 / 2 : ℝ) * u := by
        rw [hv, Nat.cast_sub (by omega : j.val ≤ N - 1), Nat.cast_sub hn, Nat.cast_one]
        linarith
      unfold u at hθ
      rw [half_eq, half_eq, hθ, cot_eq_cos_div_sin, cot_eq_cos_div_sin, cos_pi_sub, sin_pi_sub]
      ring
    have hs := sum_congr (s₁ := univ) rfl (fun j _ ↦ he j)
    rw [sum_add_distrib, Equiv.sum_comp e half, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
      mul_div_cancel₀ _ (NeZero.ne (N : ℝ))] at hs
    linarith

/-- At each overlapping radius a single calibrated orbit distinguishes all unit
multipliers by the same probability experiment. Away from two the two tests coincide. -/
theorem exists_reading (hN : 3 ≤ N) (hR : 1 < R) :
    ∃ k, 0 < k ∧ 2 * k ≤ N ∧ (R ≠ 2 → k = 1) ∧
      ∃ P : Placement N R k, ∀ a b : (ZMod N)ˣ, a ≠ b →
        1 / (N : ℝ) ^ 3 ≤ |reading P half a - reading P half b| := by
  obtain ⟨k, hk, h, hs, ⟨P⟩⟩ := exists_placement hN hR
  exact ⟨k, hk, h, hs, P, fun _ _ ↦ reading_gap P hk h⟩

end

end TDCSG.Walls.MarkedMean

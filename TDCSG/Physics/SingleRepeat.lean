/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.SingleRepeatArithmetic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Recovery problems on a fixed zero-total gap
-/

@[expose] public section

namespace TDCSG.Physics.SingleRepeat

open TorsionSigned MixtureRecovery FixedEdge
open Tetrahedron (Colour)
open Tetrahedron.Colour

private theorem sameSign {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    0 < a * b ∨ 0 < a * c ∨ 0 < b * c := by
  rcases lt_or_gt_of_ne ha with ha | ha <;>
    rcases lt_or_gt_of_ne hb with hb | hb <;>
    rcases lt_or_gt_of_ne hc with hc | hc
  all_goals first
    | exact Or.inl (mul_pos_of_neg_of_neg ha hb)
    | exact Or.inl (mul_pos ha hb)
    | exact Or.inr (Or.inl (mul_pos_of_neg_of_neg ha hc))
    | exact Or.inr (Or.inl (mul_pos ha hc))
    | exact Or.inr (Or.inr (mul_pos_of_neg_of_neg hb hc))
    | exact Or.inr (Or.inr (mul_pos hb hc))

private theorem exists_oriented (w : Colour → ℚ) (hp : triple w ≠ 0) :
    ∃ σ : Equiv.Perm Colour, 0 < w (σ row) * w (σ column) := by
  have hr : w row ≠ 0 := fun h => hp (by simp [triple, h])
  have hc : w column ≠ 0 := fun h => hp (by simp [triple, h])
  have hd : w difference ≠ 0 := fun h => hp (by simp [triple, h])
  rcases sameSign hr hc hd with h | h | h
  · exact ⟨Equiv.refl _, h⟩
  · exact ⟨perm 5, h⟩
  · exact ⟨perm 3, h⟩

/-- Every nonzero rational zero-total triple is a nonzero rational scale
times a positive coprime pair and its negative sum, after relabelling. -/
theorem primitive_representation (w : Colour → ℚ) (hz : total w = 0) (hp : triple w ≠ 0) :
    ∃ (a b : ℕ) (s : ℚ), 0 < a ∧ 0 < b ∧ a.Coprime b ∧ s ≠ 0 ∧
      SameWeights (weights a b s) w := by
  obtain ⟨σ, hσ⟩ := exists_oriented w hp
  let v := w ∘ σ
  have ht : total v = 0 := (invariants_perm w σ).1.trans hz
  have hpv : 0 < v row * v column := hσ
  have hr : v row ≠ 0 := fun h => hpv.ne' (by simp [h])
  let q := v column / v row
  have hq : 0 < q := by
    have hh : 0 < v row ^ 2 := sq_pos_of_ne_zero hr
    rw [show q = v row * v column / v row ^ 2 by dsimp [q]; field_simp]
    exact div_pos hpv hh
  have hn : 0 < q.num := Rat.num_pos.mpr hq
  have hn' : 0 < q.num.natAbs := by omega
  have hcast : (q.num.natAbs : ℚ) = q.num := by rw [Nat.cast_natAbs, abs_of_nonneg hn.le]
  let s := v row / q.den
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hs : s ≠ 0 := div_ne_zero hr hd
  refine ⟨q.den, q.num.natAbs, s, q.den_pos, hn', q.reduced.symm, hs, σ, ?_⟩
  have hrow : s * q.den = v row := div_mul_cancel₀ _ hd
  have hcolumn : s * q.num.natAbs = v column := by
    have hh : (q.num : ℚ) / q.den = q := Rat.num_div_den q
    rw [hcast, show s * q.num = ((q.num : ℚ) / q.den) * v row by dsimp [s]; ring,
      hh, div_mul_cancel₀ _ hr]
  funext k
  cases k
  · exact hrow
  · exact hcolumn
  change -(s * q.den + s * q.num.natAbs) = v difference
  rw [hrow, hcolumn]
  unfold total at ht
  linarith

private theorem invariants_weights (a b : ℕ) (s : ℚ) :
    energy (weights a b s) = 2 * s ^ 2 * (norm a b : ℚ) ∧
      triple (weights a b s) = -(s ^ 3 * (product a b : ℚ)) := by
  constructor <;> simp [weights, energy, triple, norm, product] <;> ring

/-- For separated primitive directions, equal zero-total readings identify
the actual unordered, rationally scaled weights. -/
theorem sameWeights_of_separated {a b c d : ℕ} {s t : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a.Coprime b) (hcd : c.Coprime d) (h₁ : Separated a b) (h₂ : Separated c d)
    (hs : s ≠ 0)
    (h : invariant (weights a b s) = invariant (weights c d t)) :
    SameWeights (weights a b s) (weights c d t) := by
  have hratio : (form a b : ℚ) = (t / s) ^ 17 * (form c d : ℚ) := by
    rw [invariant_weights, invariant_weights] at h
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hs)]
    linear_combination -h / 2
  obtain ⟨hP, hQ⟩ := factors_eq_of_separated ha hb hc hd hab hcd h₁ h₂ hratio
  have hform : form a b = form c d := by simp only [form, hP, hQ]
  have hp : (form a b : ℚ) ≠ 0 := by
    have hn : form a b ≠ 0 := by unfold form product norm; positivity
    exact_mod_cast hn
  rw [invariant_weights, invariant_weights, ← hform] at h
  have hst : s = t := by
    apply (show Odd (17 : ℕ) by decide).pow_injective
    apply mul_right_cancel₀ hp
    linarith
  rw [sameWeights_iff, total_weights, total_weights, hst]
  have hl := invariants_weights a b t
  rw [hP, hQ] at hl
  have hr := invariants_weights c d t
  exact ⟨rfl, hl.1.trans hr.1.symm, hl.2.trans hr.2.symm⟩

/-- The signed difference product of the three weights. -/
def differenceProduct (w : Colour → ℚ) : ℚ :=
  (w row - w column) * (w column - w difference) * (w difference - w row)

/-- The reciprocal product and the normalized difference product
give a rational point on a degree-seventeen hyperelliptic curve
determined by the measured invariant. -/
theorem curve_point (w : Colour → ℚ) (hz : total w = 0) (hp : triple w ≠ 0) :
    (differenceProduct w / triple w) ^ 2 + 27 =
      4 * (invariant w / 2) ^ 3 * (triple w)⁻¹ ^ 17 := by
  have h : differenceProduct w ^ 2 + 27 * triple w ^ 2 = 4 * (energy w / 2) ^ 3 := by
    have hd : w difference = -(w row + w column) := by unfold total at hz; linarith
    unfold differenceProduct energy triple
    rw [hd]
    ring
  unfold invariant
  field_simp
  linear_combination 8 * h

/-- On a fixed nonzero level, the first coordinate of this curve already
identifies the unordered triple. -/
theorem sameWeights_iff_curve_x (w z : Colour → ℚ) (hw : total w = 0) (hz : total z = 0)
    (hp : triple w ≠ 0) (hk : invariant w = invariant z) :
    SameWeights w z ↔ (triple w)⁻¹ = (triple z)⁻¹ := by
  rw [sameWeights_iff, hw, hz, inv_inj]
  constructor
  · exact fun h => h.2.2
  · intro h
    rw [invariant, invariant, ← h] at hk
    exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero _ hp) hk, h⟩

/-- The polynomial on the right of the curve equation has no common
root with its derivative over any field of characteristic zero. -/
theorem curve_rhs_no_common_root {F : Type*} [Field F] [CharZero F] {C : F}
    (hC : C ≠ 0) (x : F) :
    ¬(4 * C ^ 3 * x ^ 17 - 27 = 0 ∧ 68 * C ^ 3 * x ^ 16 = 0) := by
  rintro ⟨h, h'⟩
  have hx : x = 0 := by
    rcases mul_eq_zero.mp h' with h₀ | h₀
    · exact ((mul_ne_zero (by norm_num) (pow_ne_zero _ hC)) h₀).elim
    exact eq_zero_of_pow_eq_zero h₀
  norm_num [hx] at h

/-- A nonzero reciprocal product occurs on the level `K` exactly
when the cubic with coefficients `0, -(K/2)*x^5, -x⁻¹` splits
as three rational linear factors, expressed by its root coefficients. -/
theorem curve_x_iff_split (K x : ℚ) (hx : x ≠ 0) :
    (∃ w : Colour → ℚ, total w = 0 ∧ (triple w)⁻¹ = x ∧ invariant w = K) ↔
      ∃ a b c : ℚ, a + b + c = 0 ∧
        a * b + b * c + c * a = -(K / 2) * x ^ 5 ∧ a * b * c = x⁻¹ := by
  constructor
  · rintro ⟨w, hz, hprod, hk⟩
    refine ⟨w row, w column, w difference, hz, ?_, ?_⟩
    · change pairs w = _
      have he := energy_add_pairs w
      rw [hz, zero_pow (by decide)] at he
      have hp : triple w ≠ 0 := by
        rintro h
        simp [h] at hprod
        exact hx hprod.symm
      rw [← hk, ← hprod, invariant, inv_pow]
      field_simp
      linear_combination he
    · change triple w = _
      rw [← hprod, inv_inv]
  · rintro ⟨a, b, c, hz, ht, hp⟩
    let w : Colour → ℚ
      | row => a
      | column => b
      | difference => c
    refine ⟨w, hz, ?_, ?_⟩
    · change (a * b * c)⁻¹ = _
      rw [hp, inv_inv]
    · have he := energy_add_pairs w
      change energy w + 2 * (a * b + b * c + c * a) = (a + b + c) ^ 2 at he
      rw [hz, zero_pow (by decide), ht] at he
      have he' : energy w = K * x ^ 5 := by linarith
      change (a * b * c) ^ 5 * energy w = _
      rw [hp, he', inv_pow]
      field_simp

end TDCSG.Physics.SingleRepeat

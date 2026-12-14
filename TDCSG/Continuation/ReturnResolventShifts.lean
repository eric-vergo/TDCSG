/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ReturnResolventSeries
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Periodic readouts from two shifts of the finite resolvent

A primitive root of order twice the bin count separates each reflected pair.
The midpoint needs just one evaluation. All weights are independent of the
argument of the ordinary generating function.
-/

@[expose] public section

open Finset Filter Topology

namespace TDCSG.Continuation.ReturnResolvent

open PeriodicSeries AnalyticPath

noncomputable section

variable {n m a : ℕ} {ζ v : ℂ}

private theorem half_power (hm : 0 < m) (hζ : IsPrimitiveRoot ζ (2 * m)) : ζ ^ m = -1 := by
  have h : (ζ ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm m, hζ.pow_eq_one]
  exact (sq_eq_one_iff.mp h).resolve_left (hζ.pow_ne_one_of_pos_of_lt hm.ne' (by omega))

/-- Evaluate just the nearer cut, using a square root of the shifted variable. -/
def shifted (n a : ℕ) (ζ v : ℂ) : ℂ :=
  reading n (min a (n + 1 - a)) ((ζ * v) ^ (2 : ℂ)⁻¹)

theorem shifted_eq (ha : a ≤ n + 1) (hζ : IsPrimitiveRoot ζ (2 * (n + 1)))
    (hv : ‖v‖ < 1) :
    shifted n a ζ v = (ζ ^ a * v ^ a + ζ ^ (n + 1 - a) * v ^ (n + 1 - a)) /
      (1 - v ^ (n + 1)) := by
  have hs : ((ζ * v) ^ (2 : ℂ)⁻¹) ^ 2 = ζ * v := by
    rw [← Complex.cpow_mul_nat]
    norm_num
  have hp : (ζ * v) ^ (2 : ℂ)⁻¹ + 1 ≠ 0 := by
    intro h
    have he : ‖ζ * v‖ < 1 := by rw [norm_mul, hζ.norm'_eq_one (by omega), one_mul]; exact hv
    rw [← hs, eq_neg_of_add_eq_zero_left h] at he
    norm_num at he
  have hd : 1 + (((ζ * v) ^ (2 : ℂ)⁻¹) ^ 2) ^ (n + 1) = 1 - v ^ (n + 1) := by
    rw [hs, mul_pow, half_power (by omega) hζ, neg_one_mul, sub_eq_add_neg]
  rw [shifted, reading_eq (by omega) hp (hd ▸ one_sub_pow_ne_zero (by omega) hv), kernel, hd, hs]
  rcases le_total a (n + 1 - a) with h | h
  · rw [min_eq_left h, mul_pow, mul_pow]
  · rw [min_eq_right h, Nat.sub_sub_self ha, mul_pow, mul_pow, add_comm]

/-- Recover the ordinary generating function for one nonzero residue.
At the midpoint the two harmonics coincide. -/
def residue (n a : ℕ) (ζ v : ℂ) : ℂ :=
  if a = n + 1 - a then shifted n a ζ v / (2 * ζ ^ a)
  else (ζ ^ a * shifted n a ζ v + ζ ^ (n + 1 - a) * shifted n a ζ⁻¹ v) /
    ((ζ ^ a) ^ 2 - (ζ ^ (n + 1 - a)) ^ 2)

theorem residue_eq (ha : 0 < a) (hb : a < n + 1)
    (hζ : IsPrimitiveRoot ζ (2 * (n + 1))) (hv : ‖v‖ < 1) :
    residue n a ζ v = v ^ a / (1 - v ^ (n + 1)) := by
  have hz := hζ.ne_zero (by omega)
  have hd := one_sub_pow_ne_zero (k := n + 1) (by omega) hv
  rw [residue, shifted_eq hb.le hζ hv]
  split
  next h =>
    rw [← h]
    field_simp
    ring
  next h =>
    have he : (ζ ^ a) ^ 2 - (ζ ^ (n + 1 - a)) ^ 2 ≠ 0 := by
      rw [sub_ne_zero, ← pow_mul, ← pow_mul]
      intro hh
      have := hζ.pow_inj (by omega) (by omega) hh
      omega
    have hi (k : ℕ) (hk : k ≤ n + 1) : ζ⁻¹ ^ k = -ζ ^ (n + 1 - k) := by
      rw [inv_pow, inv_eq_of_mul_eq_one_right]
      rw [mul_neg, ← pow_add, Nat.add_sub_of_le hk, half_power (by omega) hζ, neg_neg]
    rw [shifted_eq hb.le hζ.inv hv, hi _ hb.le, hi _ (Nat.sub_le _ _), Nat.sub_sub_self hb.le]
    rw [div_eq_iff he]
    ring

/-- Linear combination of the shifted cuts with the observer's table. -/
def tableReading (n : ℕ) (c : ℕ → ℂ) (ζ v : ℂ) : ℂ :=
  ∑ a ∈ (range (n + 1)).erase 0, c a * residue n a ζ v

theorem hasSum_two_shift {c : ℕ → ℂ} (hc : Function.Periodic c (n + 1)) (hc₀ : c 0 = 0)
    (hζ : IsPrimitiveRoot ζ (2 * (n + 1))) (hv : ‖v‖ < 1) :
    HasSum (fun k : ℕ ↦ c k * v ^ k) (tableReading n c ζ v) := by
  convert hasSum_table (by omega) hc hv using 1
  rw [tableReading, sum_erase _ (by simp [hc₀]), div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun a ha ↦ ?_
  rcases Nat.eq_zero_or_pos a with h | h
  · simp [h, hc₀]
  · rw [residue_eq h (mem_range.mp ha) hζ hv, div_eq_mul_inv, mul_assoc]

/-- The same coefficients give the ordinary Dirichlet series and its exact
path domain. A nonzero mean forbids even an interior visit to one. -/
theorem two_shift_continuation {c : ℕ → ℂ} (hc : Function.Periodic c (n + 1)) (hc₀ : c 0 = 0)
    (hζ : IsPrimitiveRoot ζ (2 * (n + 1))) {x y : ℂ} (γ : Path x y) (hx : 1 < x.re) :
    (∀ v : ℂ, ‖v‖ < 1 → HasSum (fun k : ℕ ↦ c k * v ^ k) (tableReading n c ζ v)) ∧
    (∀ s : ℂ, 1 < s.re → HasSum (fun k : ℕ ↦ c (k + 1) / ((k : ℂ) + 1) ^ s)
      (extension (n + 1) c s)) ∧
    (Lift γ (series 0 c) (extension (n + 1) c) ↔ mean (n + 1) c = 0 ∨ ∀ t, γ t ≠ 1) := by
  refine ⟨fun _ ↦ hasSum_two_shift hc hc₀ hζ, fun _ ↦ hasSum_extension (by omega) hc,
    fun h ↦ (PeriodicSeries.mem_domain_iff (by omega) hc hx).mp ?_, lift_series (by omega) hc hx⟩
  exact mem_domain.mpr ⟨_, h⟩

end

end TDCSG.Continuation.ReturnResolvent

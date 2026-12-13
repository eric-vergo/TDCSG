/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ObserverParity
public import TDCSG.Walls.Coset

/-!
# Periods at arbitrary observers

An observer has an eventual period common to all bounded patches if and only
if its centre belongs to the fifth cyclotomic field.
-/

@[expose] public section

open Filter TDCSG.Five TDCSG.Five.Label TDCSG.CriticalRadius
open scoped goldenRatio

namespace TDCSG.Exterior

/-- Coordinatewise reduction of a label modulo the observer denominator. -/
def residue (D : ℕ) (a : Label) : Fin 5 → ZMod D := fun i ↦ a i

/-- Two equal even powers of the step modulo D give an even period
simultaneous for all labels. -/
private theorem exists_residue_period {D : ℕ} (hd : 0 < D) :
    ∃ h : ℕ, 0 < h ∧ Even h ∧ ∀ᶠ k : ℕ in atTop, ∀ a : Label,
      residue D (goldenStep^[k] a) = residue D (goldenStep^[k + h] a) := by
  let : NeZero D := ⟨hd.ne'⟩
  let T (a : Fin 5 → ZMod D) (i : Fin 5) := a (i + 1) + a (i + 4)
  have ht : Function.Semiconj (residue D) goldenStep T := by
    intro a
    funext i
    simp only [residue, goldenStep_apply, Int.cast_add, T]
  obtain ⟨i, j, hij, he⟩ : ∃ i j : ℕ, i < j ∧ T^[2 * i] = T^[2 * j] := by
    obtain ⟨i, j, h, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ ↦ T^[2 * i])
    rcases h.lt_or_gt with h | h
    · exact ⟨i, j, h, he⟩
    · exact ⟨j, i, h, he.symm⟩
  refine ⟨2 * (j - i), by omega, even_two_mul _, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * i)] with k hk a
  rw [ht.iterate_right k a, ht.iterate_right _ a,
    show k + 2 * (j - i) = 2 * j + (k - 2 * i) by omega, Function.iterate_add, ← he,
    ← Function.iterate_add, Nat.add_sub_of_le hk]

theorem residue_add_eq_zero_iff {D : ℕ} (hd : 0 < D) {a b : Label}
    (ha : weight a = 0) (hb : weight b = 0) :
    residue D a + residue D b = 0 ↔ ∃ d : Label, weight d = 0 ∧ a + b = D • d := by
  have he : residue D a + residue D b = residue D (a + b) := by
    ext i
    simp [residue]
  rw [he]
  constructor
  · intro hr
    have h (i : Fin 5) : (D : ℤ) ∣ (a + b) i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun hr i)
    choose d hd' using h
    have he : a + b = D • d := by
      funext i
      rw [Pi.smul_apply, nsmul_eq_mul, hd']
    refine ⟨d, ?_, he⟩
    have hw := congrArg weight he
    rw [map_add, ha, hb, zero_add, map_nsmul, nsmul_eq_mul] at hw
    exact (mul_eq_zero.mp hw.symm).resolve_left (by exact_mod_cast hd.ne')
  · rintro ⟨d, -, he⟩
    rw [he]
    funext i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    rw [Pi.smul_apply, nsmul_eq_mul]
    exact dvd_mul_right _ _

/-- The left layer seen from an arbitrary centre. -/
def observerLayer (c z : ℂ) (p q k : ℕ) : Prop :=
  ∃ a : Label, weight a = 0 ∧ c + 2 * (((φ : ℂ) - 1) ^ k * z) = -1 + 2 * proj a ∧
    switchLength a ≤ 2 * (p * Nat.fib (k + 2) / q)

theorem observerPattern_iff {r : ℝ} (hr : 0 < r) (c z : ℂ) (p q k : ℕ) :
    z ∈ observerPattern r c k (p * Nat.fib (k + 2) / q) ↔
      observerLayer c z p q k ∨ observerLayer (-c) (-z) p q k := by
  simp only [observerPattern, Set.mem_ofPred_eq, observable_iff hr, observerLayer]
  constructor
  · rintro ⟨a, hw, hl, h | h⟩
    · exact .inl ⟨a, hw, h, hl⟩
    · exact .inr ⟨a, hw, by linear_combination -h, hl⟩
  · rintro (⟨a, hw, h, hl⟩ | ⟨a, hw, h, hl⟩)
    · exact ⟨a, hw, hl, .inl h⟩
    · exact ⟨a, hw, hl, .inr (by linear_combination -h)⟩

private theorem scaled_length_iff {D p q k : ℕ} (hd : 0 < D) (hq : 0 < q)
    {a : Label} (ha : weight a = 0) :
    q * switchLength (D • a) ≤ 2 * (D * p) * Nat.fib (k + 2) ↔
      switchLength a ≤ 2 * (p * Nat.fib (k + 2) / q) := by
  have hs : switchLength (D • a) = D * switchLength a := by
    simp only [switchLength, Pi.smul_apply, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast,
      Finset.mul_sum]
  rw [hs, switchLength_le_floor_iff _ _ hq ha, mul_left_comm q,
    show 2 * (D * p) * Nat.fib (k + 2) = D * (2 * (p * Nat.fib (k + 2))) by ring,
    Nat.mul_le_mul_left_iff hd]

/-- A denominator turns the finite layer test into a congruence and an offset cost. -/
theorem observerLayer_iff {c : ℂ} {D q : ℕ} (hd : 0 < D) (hq : 0 < q)
    {b : Label} (hb : weight b = 0) (hc : (D : ℂ) * ((c + 1) / 2) = proj b)
    (z : ℂ) (p k : ℕ) :
    observerLayer c z p q k ↔ ∃ a : Label, weight a = 0 ∧ proj a = D * z ∧
      residue D (goldenStep^[k] a) + residue D b = 0 ∧
      q * switchLength (goldenStep^[k] a + b) ≤ 2 * (D * p) * Nat.fib (k + 2) := by
  have hd' : (D : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  constructor
  · rintro ⟨d, hw, he, hl⟩
    have hw' : weight (D • d - b) = 0 := by
      rw [map_sub, map_nsmul, hw, hb, smul_zero, sub_zero]
    obtain ⟨a, ha, h⟩ := (goldenStep_iterate_bijOn k).surjOn hw'
    refine ⟨a, ha, ?_, (residue_add_eq_zero_iff hd (weight_goldenStep_iterate k ha) hb).mpr
      ⟨d, hw, by rw [h, sub_add_cancel]⟩, ?_⟩
    · have h' := congrArg proj h
      rw [proj_goldenStep_iterate, map_sub, map_nsmul, nsmul_eq_mul, ← hc] at h'
      have hn : (φ : ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_pos.mpr Real.one_lt_goldenRatio).ne'
      apply mul_left_cancel₀ (pow_ne_zero k hn)
      linear_combination h' - D * he / 2
    · rw [h, sub_add_cancel, scaled_length_iff hd hq hw]
      exact hl
  · rintro ⟨a, ha, hp, hr, hl⟩
    obtain ⟨d, hw, he⟩ := (residue_add_eq_zero_iff hd (weight_goldenStep_iterate k ha) hb).mp hr
    rw [he, scaled_length_iff hd hq hw] at hl
    refine ⟨d, hw, ?_, hl⟩
    have h := congrArg proj he
    rw [map_add, proj_goldenStep_iterate, hp, ← hc, map_nsmul, nsmul_eq_mul] at h
    apply mul_left_cancel₀ hd'
    linear_combination 2 * h

private theorem internal_bound_of_offset {a b : Label} {p q k : ℕ} (hq : 0 < q)
    (hl : q * switchLength (goldenStep^[k] a + b) ≤ 2 * p * Nat.fib (k + 2)) :
    ‖internal a‖ ≤ 2 * ((p + switchLength b : ℕ) : ℝ) * φ := by
  apply norm_internal_le_of_switchLength (q := 1) (k := k)
  rw [Nat.div_one]
  have hf : 0 < Nat.fib (k + 2) := Nat.fib_pos.mpr (by omega)
  have hh := switchLength_add_le (goldenStep^[k] a + b) (-b)
  rw [add_neg_cancel_right, switchLength_neg] at hh
  have hu := (Nat.le_mul_of_pos_left _ hq).trans hl
  nlinarith [Nat.mul_le_mul_left (switchLength b) hf]

/-- For a prescribed even shift only the congruence needs to be checked.
The offset cost automatically repeats on any fixed ball. -/
theorem eventually_observerLayer_iff {c : ℂ} {D q h : ℕ} (hd : 0 < D) (hq : 0 < q)
    {b : Label} (hb : weight b = 0) (hc : (D : ℂ) * ((c + 1) / 2) = proj b)
    (hh : Even h) (hr : ∀ᶠ k : ℕ in atTop, ∀ a : Label, weight a = 0 →
      (residue D (goldenStep^[k] a) + residue D b = 0 ↔
        residue D (goldenStep^[k + h] a) + residue D b = 0)) (p : ℕ) (R : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ R →
      (observerLayer c z p q k ↔ observerLayer c z p q (k + h)) := by
  let B : ℝ := 2 * ((D * p + switchLength b : ℕ) : ℝ) * φ
  have hs := finite_window 0 (D * R) B
  filter_upwards [hr, (eventually_all_finite hs).mpr
    (fun a ha ↦ eventually_offset_length_iff (D * p) q h hh b ha.1)] with k hk ht z hz
  rw [observerLayer_iff hd hq hb hc, observerLayer_iff hd hq hb hc]
  refine exists_congr fun a ↦ and_congr_right fun ha ↦ and_congr_right fun he ↦
    and_congr (hk a ha) ?_
  by_cases hu : ‖internal a‖ ≤ B
  · have hp : ‖proj a‖ ≤ D * R := by
      rw [he, norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left hz (by positivity)
    exact ht a ⟨ha, hp, hu⟩
  · exact iff_of_false (mt (internal_bound_of_offset hq) hu) (mt (internal_bound_of_offset hq) hu)

/-- Each fixed ball eventually repeats after the same number of stages,
uniformly over both positive disk radii, exactly at cyclotomic observers. -/
theorem eventually_observerPattern_periodic_iff (c : ℂ) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) :
    (∃ h : ℕ, 0 < h ∧ ∀ R : ℝ, ∀ᶠ k : ℕ in atTop, ∀ r s : ℝ, 0 < r → 0 < s →
      observerPattern r c k (p * Nat.fib (k + 2) / q) ∩ Metric.closedBall 0 R =
        observerPattern s c (k + h) (p * Nat.fib (k + h + 2) / q) ∩ Metric.closedBall 0 R) ↔
      c ∈ cyclotomicField 5 := by
  constructor
  · rintro ⟨h, hh, hperiod⟩
    obtain ⟨R, -, hit⟩ := eventually_observerPattern_hit zero_lt_one c hp hq
    obtain ⟨k, ⟨z, hz, hr⟩, he⟩ := (hit.and (hperiod R)).exists
    have hz' := (Set.ext_iff.mp (he 1 1 zero_lt_one zero_lt_one) z).mp
      ⟨hz, by simpa [Metric.mem_closedBall] using hr⟩
    exact mem_cyclotomicField_of_observerPattern zero_lt_one zero_lt_one (by omega) hz hz'.1
  · intro hc
    obtain ⟨D, hd, ⟨n, hn⟩, b, hb, he⟩ := (mem_cyclotomicField_iff_denominator c).mp hc
    let b' := n • cosetOffset - b
    have hb' : weight b' = 0 := by
      unfold b'
      rw [map_sub, map_nsmul, weight_cosetOffset, hb, smul_zero, sub_zero]
    have he' : (D : ℂ) * ((-c + 1) / 2) = proj b' := by
      unfold b'
      rw [map_sub, map_nsmul, nsmul_eq_mul, proj_cosetOffset, ← he, hn, Nat.cast_mul,
        Nat.cast_ofNat]
      ring
    obtain ⟨h, hh, hp', hr⟩ := exists_residue_period hd
    refine ⟨h, hh, fun R ↦ ?_⟩
    have hs (d : Label) : ∀ᶠ k : ℕ in atTop, ∀ a : Label, weight a = 0 →
        (residue D (goldenStep^[k] a) + residue D d = 0 ↔
          residue D (goldenStep^[k + h] a) + residue D d = 0) := by
      filter_upwards [hr] with k hk a _
      rw [hk]
    filter_upwards [eventually_observerLayer_iff hd hq hb he hp' (hs b) p R,
      eventually_observerLayer_iff hd hq hb' he' hp' (hs b') p R] with k hk hk' r s hr hs
    ext z
    rw [Set.mem_inter_iff, Set.mem_inter_iff, observerPattern_iff hr, observerPattern_iff hs]
    apply and_congr_left
    intro hz
    have hu : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall] using hz
    exact or_congr (hk z hu) (hk' (-z) (by simpa using hu))

end TDCSG.Exterior

end

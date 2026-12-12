/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CenteredPotential

import TDCSG.CriticalRadius.CosetWalk
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Exact folded potentials for rational linear maps

A rational linear map on `ℂ` that is nonzero at `1` gives a single folded switch
weight characterizing finiteness at every nonzero matching order. Rotations of
this weight give bounded rational coordinates with a common denominator, and
these coordinates distinguish the offsets of a switch walk in the rotation field.
-/

@[expose] public section

open Set

namespace TDCSG.CriticalRadius

/-- There is a rational linear map on `ℂ` taking `1` to `1`. -/
theorem exists_ratLinearMap_apply_one_eq_one : ∃ f : ℂ →ₗ[ℚ] ℚ, f 1 = 1 := by
  obtain ⟨f, _, hf⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule ℚ ℂ) →ₗ[ℚ] ℚ) (v := 1) (by simp) 1
  exact ⟨f, hf⟩

private theorem eq_zero_of_ratLinear_apply_zeta_pow_mul_eq_zero {n : ℕ} (hn : n ≠ 0)
    (f : ℂ →ₗ[ℚ] ℚ) (hf : f 1 ≠ 0) {z : ℂ} (hz : z ∈ cyclotomicField n)
    (hzero : ∀ j : Fin n, f (FoldedWalk.zeta n ^ (j : ℕ) * z) = 0) : z = 0 := by
  let ζ := FoldedWalk.zeta n
  let q := Letter.factor n .a
  have hζ := FoldedWalk.zeta_pow_order hn
  have hqζ : q * ζ = 1 := by
    simpa only [pow_one] using FoldedWalk.factor_pow_mul_zeta_pow n 1
  have hq : q = ζ ^ (n - 1) := by
    apply mul_right_cancel₀ (right_ne_zero_of_mul (hqζ.trans_ne one_ne_zero))
    rw [hqζ, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn), hζ]
  let g := f.comp (LinearMap.mulRight ℚ z)
  have hg : (cyclotomicField n).toSubalgebra.toSubmodule ≤ LinearMap.ker g := by
    have hqalg : IsAlgebraic ℚ q := isAlgebraic_of_pow_eq_one hn (exp_rotationAngle_pow_self hn)
    change (IntermediateField.adjoin ℚ {q}).toSubalgebra.toSubmodule ≤ LinearMap.ker g
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hqalg,
      Algebra.adjoin_eq_span, Submodule.span_le]
    intro x hx
    obtain ⟨k, rfl⟩ := Submonoid.mem_closure_singleton.1 hx
    change f (q ^ k * z) = 0
    rw [hq, ← pow_mul, pow_eq_pow_mod ((n - 1) * k) hζ]
    exact hzero ⟨_, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩
  by_contra hne
  have hinv : z⁻¹ ∈ LinearMap.ker g := hg ((cyclotomicField n).inv_mem hz)
  change f (z⁻¹ * z) = 0 at hinv
  exact hf (by simpa only [inv_mul_cancel₀ hne] using hinv)

private theorem finite_range_of_abs_le_of_nat_mul_eq_int {A : ℕ → ℚ} {D : ℕ} {B : ℝ}
    (hD : 0 < D) (hbound : ∀ m, |(A m : ℝ)| ≤ B)
    (hint : ∀ m, ∃ t : ℤ, (t : ℚ) = D * A m) :
    (range A).Finite := by
  refine ((finite_Icc (-⌈(D : ℝ) * B⌉) ⌈(D : ℝ) * B⌉).image
    (fun t : ℤ ↦ (t : ℚ) / D)).subset ?_
  rintro _ ⟨m, rfl⟩
  obtain ⟨t, ht⟩ := hint m
  refine ⟨t, abs_le.1 ?_, (div_eq_iff (Nat.cast_ne_zero.mpr hD.ne')).mpr ?_⟩
  · have ht' : (t : ℝ) = (D : ℝ) * (A m : ℝ) := by exact_mod_cast ht
    refine (Int.cast_le (R := ℝ)).mp ?_
    rw [Int.cast_abs, ht', abs_mul, abs_of_nonneg (Nat.cast_nonneg D)]
    exact (mul_le_mul_of_nonneg_left (hbound m) (Nat.cast_nonneg D)).trans (Int.le_ceil _)
  · rwa [mul_comm]

private theorem finite_GG_of_hasFoldedPotential_ratLinear {n : ℕ} {r : ℝ} (hn : n ≠ 0)
    (f : ℂ →ₗ[ℚ] ℚ) (hf : f 1 ≠ 0)
    (hpotential : HasFoldedPotential n r 0 (fun z ↦ (f z : ℝ))) : Finite (GG n n r r) := by
  classical
  refine not_infinite_iff_finite.1 fun hinf ↦ ?_
  obtain ⟨p, a, c, ha, hcenter, hactive, hstep, hswitch⟩ :=
    exists_infinite_switch_walk_of_infinite_GG hn hinf
  choose k hk using hstep
  let ζ := FoldedWalk.zeta n
  have hstep' (i : ℕ) : a (i + 1) - a i = ζ ^ k i * (c (i + 1) - c i) :=
    switch_eq_zeta_mul (hk i)
  let s (i : ℕ) : ℤ := if c i = leftCenter then -1 else 1
  have hs (i : ℕ) : (s i : ℂ) = c i := by
    rcases hcenter i with hc | hc
    · simp [s, hc, leftCenter]
    · norm_num [s, mem_singleton_iff.1 hc, leftCenter, rightCenter]
  have hsre (i : ℕ) : (s i : ℝ) = (c i).re := by
    simpa only [Complex.intCast_re] using congrArg Complex.re (hs i)
  let T (x : ℂ) (j : Fin n) := f (ζ ^ (j : ℕ) * (x - a 0))
  have hsub (j : Fin n) (x y : ℂ) : T x j - T y j = f (ζ ^ (j : ℕ) * (x - y)) := by
    dsimp only [T]
    rw [← map_sub, ← mul_sub, sub_sub_sub_cancel_right]
  have hvalue (j : Fin n) (i : ℕ) :
      T (a (i + 1)) j - T (a i) j = (s (i + 1) - s i) • f (ζ ^ ((j : ℕ) + k i)) := by
    rw [hsub, hstep' i, ← mul_assoc, ← pow_add, ← hs (i + 1), ← hs i, ← Int.cast_sub,
      mul_comm, ← zsmul_eq_mul, map_zsmul]
  -- One period of the root powers gives a common denominator for all coordinates.
  let D := ∏ t ∈ Finset.range n, (f (ζ ^ t)).den
  have hD : 0 < D := Finset.prod_pos fun _ _ ↦ Rat.den_pos _
  have hcleared (t : ℕ) : ∃ u : ℤ, (u : ℚ) = D * f (ζ ^ t) := by
    rw [pow_eq_pow_mod t (FoldedWalk.zeta_pow_order hn)]
    let v := f (ζ ^ (t % n))
    have hdvd : v.den ∣ D := Finset.dvd_prod_of_mem _
      (Finset.mem_range.2 (Nat.mod_lt t (Nat.pos_of_ne_zero hn)))
    obtain ⟨b, hb⟩ := hdvd
    refine ⟨(b : ℤ) * v.num, ?_⟩
    change _ = D * v
    rw [hb, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_comm (v.den : ℚ), mul_assoc,
      Rat.den_mul_eq_num]
  have hint (j : Fin n) (m : ℕ) : ∃ t : ℤ, (t : ℚ) = D * T (a m) j := by
    induction m with
    | zero => exact ⟨0, by simp [T]⟩
    | succ m ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨u, hu⟩ := hcleared ((j : ℕ) + k m)
      refine ⟨v + (s (m + 1) - s m) * u, ?_⟩
      rw [Int.cast_add, Int.cast_mul, hv, hu,
        show T (a (m + 1)) j = T (a (m + 1)) j - T (a m) j + T (a m) j by abel,
        hvalue, zsmul_eq_mul]
      ring
  -- Each rotated potential bounds one coordinate of every visited offset.
  have hfinite (j : Fin n) : (range fun m ↦ T (a m) j).Finite := by
    obtain ⟨B, hB⟩ := exists_abs_sum_le_of_hasFoldedPotential (hpotential.rotate_pow (j : ℕ))
      hcenter hactive hswitch hstep'
    refine finite_range_of_abs_le_of_nat_mul_eq_int hD (B := B) ?_ (hint j)
    intro m
    have h := hB m
    rw [mul_zero, mul_zero, add_zero] at h
    have hterm (i : ℕ) :
        ((T (a (i + 1)) j - T (a i) j : ℚ) : ℝ) =
          (c (i + 1) - c i).re * (f (ζ ^ (j : ℕ) * ζ ^ k i) : ℝ) := by
      rw [hvalue, zsmul_eq_mul, Rat.cast_mul, Rat.cast_intCast, Int.cast_sub, hsre, hsre,
        Complex.sub_re, pow_add]
    change |∑ i ∈ Finset.range m,
      (c (i + 1) - c i).re * (f (ζ ^ (j : ℕ) * ζ ^ k i) : ℝ)| ≤ B at h
    simp_rw [← hterm, Rat.cast_sub] at h
    rw [Finset.sum_range_sub (fun i : ℕ ↦ (T (a i) j : ℝ)) m] at h
    simpa only [show T (a 0) j = 0 by simp [T], Rat.cast_zero, sub_zero] using h
  have hT : (T '' range a).Finite := by
    refine (Set.Finite.pi hfinite).subset ?_
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact fun j _ ↦ mem_range_self m
  have hmem (m : ℕ) : a m - a 0 ∈ twiceRotationRing n := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hdiff := CosetWalk.sub_mem_twiceRotationRing_of_switch hn
        (hcenter m) (hcenter (m + 1)) (hk m)
      simpa only [sub_add_sub_cancel] using add_mem hdiff ih
  refine ha (hT.of_finite_image ?_)
  rintro _ ⟨m, rfl⟩ _ ⟨l, rfl⟩ he
  refine sub_eq_zero.1 (eq_zero_of_ratLinear_apply_zeta_pow_mul_eq_zero hn f hf ?_ ?_)
  · apply mem_cyclotomicField_of_mem_twiceRotationRing
    simpa only [sub_sub_sub_cancel_right] using sub_mem (hmem m) (hmem l)
  · intro j
    change f (ζ ^ (j : ℕ) * (a m - a l)) = 0
    rw [← hsub, congrFun he j, sub_self]

/-- The matching disk group is finite exactly when it admits a bounded exact folded
potential for the weight of a rational linear map that is nonzero at `1`. -/
theorem finite_GG_iff_hasFoldedPotential_ratLinear {n : ℕ} (hn : n ≠ 0) (r : ℝ)
    (f : ℂ →ₗ[ℚ] ℚ) (hf : f 1 ≠ 0) :
    Finite (GG n n r r) ↔ HasFoldedPotential n r 0 (fun z ↦ (f z : ℝ)) := by
  refine ⟨fun hfinite ↦ hasFoldedPotential_of_finite_GG hn hfinite ?_,
    finite_GG_of_hasFoldedPotential_ratLinear hn f hf⟩
  refine ⟨fun z ↦ (f z : ℝ), fun k z ↦ ?_⟩
  rw [← Rat.cast_add, ← map_add, add_sub_cancel]

/-- When infinite-group radii exist, a rational weight nonzero at `1` admits a bounded
exact folded potential precisely below the critical radius. -/
theorem hasFoldedPotential_ratLinear_iff_lt_criticalRadius {n : ℕ}
    (hne : (infiniteRadii n).Nonempty) (r : ℝ) (f : ℂ →ₗ[ℚ] ℚ) (hf : f 1 ≠ 0) :
    HasFoldedPotential n r 0 (fun z ↦ (f z : ℝ)) ↔ r < criticalRadius n := by
  rw [← finite_GG_iff_hasFoldedPotential_ratLinear (order_ne_zero_of_nonempty hne) r f hf,
    ← not_infinite_iff_finite, ← mem_infiniteRadii, infiniteRadii_eq_Ici hne, mem_Ici, not_le]

end TDCSG.CriticalRadius

end

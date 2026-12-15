/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.UrysohnsLemma

/-!
# Forward multiples in a finite torus

Integer Fourier characters determine the closure of the nonnegative multiples
of any torus element. The proof uses compact recurrence, Haar measure on the
closed cyclic subgroup, and uniform density of trigonometric polynomials.
-/

public section

open MeasureTheory Set

namespace UnitAddTorus

variable {ι : Type*} [Fintype ι]

private theorem mFourier_add_apply (k : ι → ℤ) (x y : UnitAddTorus ι) :
    mFourier k (x + y) = mFourier k x * mFourier k y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, zsmul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private theorem mFourier_nsmul (k : ι → ℤ) (a : UnitAddTorus ι) (n : ℕ) :
    mFourier k (n • a) = mFourier k a ^ n := by
  induction n with
  | zero => simp [mFourier]
  | succ n ih => rw [succ_nsmul, mFourier_add_apply, ih, pow_succ]

/-- A point belongs to the closure of the forward multiples of `a` exactly
when every character trivial on `a` is trivial on that point. -/
theorem mem_closure_range_nsmul_iff (a t : UnitAddTorus ι) :
    t ∈ closure (range (fun n : ℕ ↦ n • a)) ↔
      ∀ k : ι → ℤ, mFourier k a = 1 → mFourier k t = 1 := by
  constructor
  · intro ht k hk
    have hs : range (fun n : ℕ ↦ n • a) ⊆ (mFourier k) ⁻¹' {1} := by
      rintro _ ⟨n, rfl⟩
      simp [mFourier_nsmul, hk]
    exact closure_minimal hs (isClosed_singleton.preimage (mFourier k).continuous) ht
  · intro ht
    let H := (AddSubgroup.zmultiples a).topologicalClosure
    have hH : IsClosed (H : Set (UnitAddTorus ι)) :=
      AddSubgroup.isClosed_topologicalClosure _
    have ha : a ∈ H :=
      AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples a)
    suffices htH : t ∈ H by
      rwa [← closure_range_zsmul_eq_nsmul, ← AddSubgroup.coe_zmultiples,
        ← AddSubgroup.topologicalClosure_coe]
    let : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    let μ := Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts H)
    let : IsProbabilityMeasure μ := ⟨by
      rw [← TopologicalSpace.PositiveCompacts.coe_top (α := H)]
      exact Measure.addHaarMeasure_self⟩
    let j : C(H, UnitAddTorus ι) := ⟨Subtype.val, continuous_subtype_val⟩
    let jₜ : C(H, UnitAddTorus ι) := ⟨fun x ↦ t + j x, continuous_const.add j.continuous⟩
    let J : C(UnitAddTorus ι, ℂ) →L[ℂ] ℂ :=
      (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 μ ℂ)
        |>.comp (jₜ.compCLM ℂ ℂ - j.compCLM ℂ ℂ)
    have hJ (f : C(UnitAddTorus ι, ℂ)) :
        J f = ∫ x : H, (f (t + x) - f x) ∂μ := by
      change L1.integralCLM' ℂ
        ((ContinuousMap.toLp 1 μ ℂ) (f.comp jₜ - f.comp j)) = _
      rw [← L1.integral_eq', L1.integral_eq_integral]
      exact integral_congr_ae (ContinuousMap.coeFn_toLp μ _)
    have hchar (k : ι → ℤ) : J (mFourier k) = 0 := by
      rw [hJ]
      simp only [mFourier_add_apply]
      simp_rw [← sub_one_mul]
      rw [integral_const_mul, mul_eq_zero]
      by_cases hk : mFourier k a = 1
      · exact Or.inl (sub_eq_zero.mpr (ht k hk))
      · right
        have hshift := integral_add_left_eq_self (μ := μ)
          (fun x : H ↦ mFourier k x) (⟨a, ha⟩ : H)
        change (∫ x : H, mFourier k (a + x) ∂μ) = _ at hshift
        simp_rw [mFourier_add_apply, integral_const_mul] at hshift
        exact (mul_eq_zero.mp (sub_one_mul (mFourier k a) _ ▸
          sub_eq_zero.mpr hshift)).resolve_left (sub_ne_zero.mpr hk)
    have hker : (⊤ : Submodule ℂ C(UnitAddTorus ι, ℂ)) ≤ J.ker := by
      rw [← span_mFourier_closure_eq_top]
      apply Submodule.topologicalClosure_minimal _ _ J.isClosed_ker
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact hchar k
    by_contra hnot
    let S := range jₜ
    have hS : IsClosed S := (isCompact_range jₜ.continuous).isClosed
    have hd : Disjoint (H : Set (UnitAddTorus ι)) S := by
      apply disjoint_left.mpr
      rintro y hy ⟨x, rfl⟩
      exact hnot (by simpa [jₜ, j] using H.sub_mem hy x.property)
    obtain ⟨g, h₀, h₁, _⟩ := exists_continuous_zero_one_of_isClosed hH hS hd
    let f : C(UnitAddTorus ι, ℂ) :=
      ⟨fun x ↦ (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
    have hf : J f = 0 := hker (Submodule.mem_top (x := f))
    have hone : J f = 1 := by
      rw [hJ]
      have he (x : H) : f (t + x) - f x = 1 := by
        have hx := h₀ x.property
        have htx := h₁ (show t + x ∈ S from ⟨x, rfl⟩)
        change g x = 0 at hx
        change g (t + x) = 1 at htx
        simp [f, hx, htx]
      simp [he, integral_const]
    exact one_ne_zero (hone.symm.trans hf)

/-- If the only integer character trivial on `a` is the zero character, the
forward multiples of `a` are dense. -/
theorem denseRange_nsmul_of_no_relation (a : UnitAddTorus ι)
    (ha : ∀ k : ι → ℤ, mFourier k a = 1 → k = 0) :
    DenseRange (fun n : ℕ ↦ n • a) := by
  intro t
  refine (mem_closure_range_nsmul_iff a t).mpr fun k hk ↦ ?_
  simp [ha k hk, mFourier_zero]

end UnitAddTorus

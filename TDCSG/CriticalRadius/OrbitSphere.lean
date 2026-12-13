/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FrameTileConverse
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Finite intersections of orbits with circles

The rotation factors and translation coefficients of reachable frames lie in a cyclotomic field.
On a fixed circle, the algebraic integers of this field form a finite set, even when the field
itself is dense in the plane. The same finiteness then holds for points of an orbit on a circle.
-/

@[expose] public section

open Complex Metric Polynomial Set
open scoped ComplexConjugate

namespace TDCSG.CriticalRadius

/-- The field generated over the rationals by the rotation factor for order `n`. -/
noncomputable def cyclotomicField (n : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {Letter.factor n .a}

private theorem factor_mem_cyclotomicField (n : ℕ) : Letter.factor n .a ∈ cyclotomicField n :=
  IntermediateField.subset_adjoin _ _ (mem_singleton _)

private theorem factor_pow_eq_one (n : ℕ) : (Letter.factor n .a) ^ max n 1 = 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Letter.factor]
  · rw [max_eq_left (Nat.pos_of_ne_zero hn)]
    exact exp_rotationAngle_pow_self hn

private instance (n : ℕ) : NumberField (cyclotomicField n) := by
  have hu : IsIntegral ℚ (Letter.factor n .a) :=
    IsIntegral.of_pow (lt_of_lt_of_le zero_lt_one (le_max_right n 1))
      (factor_pow_eq_one n ▸ isIntegral_one)
  exact { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional hu }

/-- Every element of the rotation field is algebraic over the rationals. -/
theorem isAlgebraic_of_mem_cyclotomicField {n : ℕ} {x : ℂ} (hx : x ∈ cyclotomicField n) :
    IsAlgebraic ℚ x :=
  (Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : cyclotomicField n)).algHom (cyclotomicField n).val

private theorem conj_eq_inv_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : conj z = z⁻¹ := by
  have h : z ≠ 0 := by
    intro h
    simp [h] at hz
  apply ((mul_eq_one_iff_inv_eq₀ h).1 ?_).symm
  simp [Complex.mul_conj', hz]

private noncomputable def complexConj : ℂ →ₐ[ℚ] ℂ :=
  (conjAe.restrictScalars ℚ).toAlgHom

/-- The rotation field is closed under complex conjugation. -/
theorem conj_mem_cyclotomicField {n : ℕ} {x : ℂ} (hx : x ∈ cyclotomicField n) :
    conj x ∈ cyclotomicField n := by
  have h : cyclotomicField n ≤ (cyclotomicField n).comap complexConj := by
    apply IntermediateField.adjoin_le_iff.2
    rw [singleton_subset_iff]
    change conj (Letter.factor n .a) ∈ cyclotomicField n
    rw [conj_eq_inv_of_norm_eq_one (Letter.norm_factor n .a)]
    exact (cyclotomicField n).inv_mem (factor_mem_cyclotomicField n)
  exact h hx

private noncomputable def cyclotomicConj (n : ℕ) : cyclotomicField n →ₐ[ℚ] cyclotomicField n :=
  (complexConj.comp (cyclotomicField n).val).codRestrict (cyclotomicField n).toSubalgebra
    (fun x ↦ conj_mem_cyclotomicField x.2)

private theorem map_cyclotomicConj {n : ℕ} (φ : cyclotomicField n →+* ℂ) (x : cyclotomicField n) :
    φ (cyclotomicConj n x) = conj (φ x) := by
  have h : φ.toRatAlgHom.comp (cyclotomicConj n) = complexConj.comp φ.toRatAlgHom := by
    apply IntermediateField.algHom_ext_of_eq_adjoin ℚ (s := {Letter.factor n .a}) rfl
    intro y hy
    have hy' : y = Letter.factor n .a := mem_singleton_iff.1 hy
    subst y
    let u : cyclotomicField n := ⟨Letter.factor n .a, factor_mem_cyclotomicField n⟩
    change φ (cyclotomicConj n u) = conj (φ u)
    have hu : u ^ max n 1 = 1 := Subtype.ext (factor_pow_eq_one n)
    have hφ : φ u ^ max n 1 = 1 := by rw [← map_pow, hu, map_one]
    have hconj : cyclotomicConj n u = u⁻¹ :=
      Subtype.ext (conj_eq_inv_of_norm_eq_one (Letter.norm_factor n .a))
    rw [hconj, map_inv₀, conj_eq_inv_of_norm_eq_one
      (norm_eq_one_of_pow_eq_one hφ (Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right n 1))))]
  exact DFunLike.congr_fun h x

/-- Each circle contains finitely many algebraic integers of the rotation field. -/
theorem finite_cyclotomicIntegers_inter_sphere (n : ℕ) (a : ℂ) (s : ℝ) :
    ({x : ℂ | x ∈ cyclotomicField n ∧ IsIntegral ℤ x} ∩ sphere a s).Finite := by
  let S := {x : ℂ | x ∈ cyclotomicField n ∧ IsIntegral ℤ x} ∩ sphere a s
  change S.Finite
  by_contra hfin
  obtain ⟨x₀, h₀⟩ := Set.Infinite.nonempty hfin
  obtain ⟨x₁, h₁, h10⟩ := (Set.Infinite.sdiff hfin (finite_singleton x₀)).nonempty
  obtain ⟨x₂, h₂, h2⟩ := (Set.Infinite.sdiff hfin ((finite_singleton x₁).insert x₀)).nonempty
  have h20 : x₂ ≠ x₀ := fun h ↦ h2 (.inl h)
  have h21 : x₂ ≠ x₁ := fun h ↦ h2 (.inr h)
  have ha : a ∈ cyclotomicField n :=
    center_mem_of_three_points (fun _ hx ↦ conj_mem_cyclotomicField hx) h₀.1.1 h₁.1.1 h₂.1.1
      (Ne.symm h10) h20.symm h21.symm h₀.2 h₁.2 h₂.2
  let A : cyclotomicField n := ⟨a, ha⟩
  let X₀ : cyclotomicField n := ⟨x₀, h₀.1.1⟩
  let bound (φ : cyclotomicField n →+* ℂ) := ‖φ A‖ + ‖φ (X₀ - A)‖
  obtain ⟨B, hB⟩ := (finite_range bound).bddAbove
  apply hfin
  refine ((NumberField.Embeddings.finite_of_norm_le (cyclotomicField n) ℂ B).image
    (fun x : cyclotomicField n ↦ (x : ℂ))).subset fun x hx ↦ ?_
  let X : cyclotomicField n := ⟨x, hx.1.1⟩
  refine ⟨X, ⟨?_, ?_⟩, rfl⟩
  · exact (isIntegral_algHom_iff ((cyclotomicField n).val.restrictScalars ℤ)
      Subtype.val_injective).1 hx.1.2
  · intro φ
    have he : (X - A) * cyclotomicConj n (X - A) =
        (X₀ - A) * cyclotomicConj n (X₀ - A) := by
      apply Subtype.ext
      change (x - a) * conj (x - a) = (x₀ - a) * conj (x₀ - a)
      rw [Complex.mul_conj', Complex.mul_conj', ← dist_eq_norm, ← dist_eq_norm,
        mem_sphere.1 hx.2, mem_sphere.1 h₀.2]
    have he' := congrArg φ he
    simp only [map_mul, map_cyclotomicConj, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_inj] at he'
    have hnorm := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 he'
    calc
      ‖φ X‖ ≤ ‖φ A‖ + ‖φ (X - A)‖ := by
        simpa only [map_sub, add_sub_cancel] using norm_add_le (φ A) (φ X - φ A)
      _ = bound φ := by simp only [bound, hnorm]
      _ ≤ B := hB (mem_range_self φ)

/-- The same finiteness holds for elements that become integral after multiplication by a fixed
nonzero natural number. -/
theorem finite_scaled_cyclotomicIntegers_inter_sphere (n : ℕ) {k : ℕ} (hk : k ≠ 0) (a : ℂ)
    (s : ℝ) :
    ({x : ℂ | x ∈ cyclotomicField n ∧ IsIntegral ℤ ((k : ℂ) * x)} ∩ sphere a s).Finite := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  refine Set.Finite.of_injOn (f := fun x ↦ (k : ℂ) * x) ?_ (mul_right_injective₀ hk').injOn
    (finite_cyclotomicIntegers_inter_sphere n ((k : ℂ) * a) (‖(k : ℂ)‖ * s))
  intro x hx
  refine ⟨⟨(cyclotomicField n).mul_mem (natCast_mem _ _) hx.1.1, hx.1.2⟩, ?_⟩
  rw [mem_sphere, dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm, mem_sphere.1 hx.2]

/-- The linear coefficient of each reachable frame lies in the rotation field. -/
theorem ReachableFrame.mem_cyclotomicField_fst {n : ℕ} {r : ℝ} {p : ℂ} {f : ℂ × ℂ}
    (hf : ReachableFrame n r p f) : f.1 ∈ cyclotomicField n := by
  induction hf with
  | one => exact one_mem _
  | step _ _ _ ih => exact mul_mem (factor_mem_cyclotomicField n) ih

/-- The translation coefficient of each reachable frame lies in the rotation field. -/
theorem ReachableFrame.mem_cyclotomicField_snd {n : ℕ} {r : ℝ} {p : ℂ} {f : ℂ × ℂ}
    (hf : ReachableFrame n r p f) : f.2 ∈ cyclotomicField n := by
  induction hf with
  | one => exact zero_mem _
  | @step u b c _ hc _ ih =>
    have hc' : c ∈ cyclotomicField n := by
      rcases hc with rfl | rfl
      · exact neg_mem (one_mem _)
      · exact one_mem _
    exact add_mem hc' (mul_mem (factor_mem_cyclotomicField n) (sub_mem ih hc'))

/-- Each shift between reachable frames lies in the rotation field. -/
theorem FrameShift.mem_cyclotomicField {n : ℕ} {s : ℝ} {p v : ℂ} (hv : FrameShift n s p v)
    (hn : n ≠ 0) : v ∈ cyclotomicField n := by
  obtain ⟨u, b, hf, hg⟩ := hv
  have hu : u ≠ 0 := by
    have h := hf.pow_fst_eq_one hn
    exact fun he ↦ by simp [he, hn] at h
  have huv : u * v ∈ cyclotomicField n := by
    simpa only [Prod.snd, add_sub_cancel_left] using
      sub_mem hg.mem_cyclotomicField_snd hf.mem_cyclotomicField_snd
  simpa only [← mul_assoc, inv_mul_cancel₀ hu, one_mul] using
    mul_mem (inv_mem hf.mem_cyclotomicField_fst) huv

/-- Every orbit for matching disk parameters meets any circle in finitely many points. -/
theorem finite_orbit_inter_sphere (n : ℕ) (r : ℝ) (p a : ℂ) (s : ℝ) :
    (orbit n n r r p ∩ sphere a s).Finite := by
  rcases eq_or_ne n 0 with rfl | hn
  · apply (finite_singleton p).subset
    apply inter_subset_left.trans
    refine orbit_subset rfl ?_ ?_
    · rw [permA, diskPerm_zero]
      exact Subgroup.one_mem _
    · rw [permB, diskPerm_zero]
      exact Subgroup.one_mem _
  let U : Set ℂ := nthRootsFinset n (1 : ℂ)
  let C (u : ℂ) := (fun b ↦ u * p + b) ''
    ({b : ℂ | b ∈ cyclotomicField n ∧ IsIntegral ℤ b} ∩ sphere (a - u * p) s)
  have hfin : (⋃ u ∈ U, C u).Finite :=
    (Finset.finite_toSet _).biUnion fun u _ ↦
      (finite_cyclotomicIntegers_inter_sphere n (a - u * p) s).image _
  refine hfin.subset fun x ⟨hx, hs⟩ ↦ ?_
  rw [← image_reachableFrames_eq_orbit hn] at hx
  obtain ⟨⟨u, b⟩, hf, rfl⟩ := hx
  refine mem_iUnion₂.2 ⟨u, (mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).2
    (hf.pow_fst_eq_one hn), b, ⟨⟨hf.mem_cyclotomicField_snd, hf.isIntegral_snd hn⟩, ?_⟩, rfl⟩
  rw [mem_sphere, dist_eq_norm] at hs ⊢
  rwa [show b - (a - u * p) = u * p + b - a by abel]

end TDCSG.CriticalRadius

end

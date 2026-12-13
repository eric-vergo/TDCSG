/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.FieldTheory.Galois.Basic

/-!
# Descent of positive sums of square roots

When the squares of nonnegative real numbers belong to a subfield, their conjugates
are sign changes. A nonnegative rational combination in the subfield thus forces
each positively weighted term to belong to the subfield.
-/

public section

namespace TDCSG

open IntermediateField Polynomial

/-- A nonnegative rational combination of nonnegative square roots can lie in a
subfield only if every positively weighted square root lies in that subfield. -/
theorem mem_of_sq_mem_of_nonneg_sum_mem {ι : Type*} (F : IntermediateField ℚ ℝ)
    (s : Finset ι) (w : ι → ℝ) (q : ι → ℚ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsq : ∀ i ∈ s, w i ^ 2 ∈ F) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hsum : ∑ i ∈ s, (q i : ℝ) * w i ∈ F) :
    ∀ i ∈ s, 0 < q i → w i ∈ F := by
  let S : Set ℝ := w '' (s : Set ι)
  let E := adjoin F S
  have hsquares : ∀ x ∈ S, x ^ 2 ∈ F := by
    rintro x ⟨i, hi, rfl⟩
    exact hsq i hi
  let square (x : ℝ) (hx : x ∈ S) : F := ⟨x ^ 2, hsquares x hx⟩
  have hintegral (x : ℝ) (hx : x ∈ S) : IsIntegral F x :=
    .of_pow (by decide : 0 < (2 : ℕ)) (isIntegral_algebraMap (x := square x hx))
  have : FiniteDimensional F E := finiteDimensional_adjoin hintegral
  have : Normal F E := by
    refine normal_iff.mpr fun x ↦ ⟨IsIntegral.of_finite F x, ?_⟩
    rw [← minpoly.algHom_eq E.val E.val.injective x]
    refine splits_of_mem_adjoin F ℝ (L := E) (fun y hy ↦ ⟨hintegral y hy, ?_⟩) x.2
    let a : E := ⟨y, subset_adjoin F S hy⟩
    have ha : algebraMap F E (square y hy) = a ^ 2 := Subtype.ext rfl
    have hdiv : minpoly F y ∣ (X ^ 2 - C (square y hy)) :=
      minpoly.dvd F y (by simp [square, IntermediateField.algebraMap_apply])
    have hfactor :
        ((X ^ 2 - C (square y hy)).map (algebraMap F E)) = (X - C a) * (X + C a) := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, ha, C_pow]
      ring
    refine ((Splits.X_sub_C a).mul (Splits.X_add_C a)).of_dvd
      (hfactor ▸ Polynomial.map_ne_zero (X_pow_sub_C_ne_zero (by decide) _)) ?_
    rw [← hfactor]
    exact Polynomial.map_dvd _ hdiv
  have : IsGalois F E := ⟨⟩
  let a (i : s) : E := ⟨w i, subset_adjoin F S ⟨i, i.2, rfl⟩⟩
  let total : F := ⟨∑ i ∈ s, (q i : ℝ) * w i, hsum⟩
  have htotal : ∑ i ∈ s.attach, (q i : E) * a i = algebraMap F E total := by
    apply E.val.injective
    simp only [map_sum, map_mul, map_ratCast]
    change (∑ i ∈ s.attach, (q i : ℝ) * w i) = ∑ i ∈ s, (q i : ℝ) * w i
    exact Finset.sum_attach s fun i ↦ (q i : ℝ) * w i
  intro i hi hqi
  let j : s := ⟨i, hi⟩
  suffices ∀ σ : Gal(E/F), σ (a j) = a j by
    obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (a j)).mpr this
    have hc' : (c : ℝ) = w i := congrArg (fun x : E ↦ (x : ℝ)) hc
    exact hc' ▸ c.2
  intro σ
  have hsign (k : s) : σ (a k) = a k ∨ σ (a k) = -a k := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow]
    have hk : (a k) ^ 2 = algebraMap F E (square (w k) ⟨k, k.2, rfl⟩) := Subtype.ext rfl
    rw [hk, σ.commutes]
  have hle (k : s) : (σ (a k) : ℝ) ≤ w k := by
    rcases hsign k with hk | hk
    · exact le_of_eq (congrArg (fun x : E ↦ (x : ℝ)) hk)
    · rw [hk]
      exact (neg_nonpos.mpr (hw k k.2)).trans (hw k k.2)
  have hsum_eq :
      ∑ k ∈ s.attach, (q k : ℝ) * (σ (a k) : ℝ) = ∑ k ∈ s.attach, (q k : ℝ) * w k := by
    have hσ : σ (∑ k ∈ s.attach, (q k : E) * a k) = ∑ k ∈ s.attach, (q k : E) * a k := by
      rw [htotal, σ.commutes]
    have h := congrArg E.val hσ
    simp only [map_sum, map_mul, map_ratCast] at h
    exact h
  by_contra hne
  have hj : (σ (a j) : ℝ) < w j := (hle j).lt_of_ne fun h ↦ hne (Subtype.ext h)
  have hlt := Finset.sum_lt_sum
    (fun k (_ : k ∈ s.attach) ↦ mul_le_mul_of_nonneg_left (hle k) (Rat.cast_nonneg.mpr (hq k k.2)))
    ⟨j, Finset.mem_attach s j, mul_lt_mul_of_pos_left hj (Rat.cast_pos.mpr hqi)⟩
  exact hlt.ne hsum_eq

end TDCSG

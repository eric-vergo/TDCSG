/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic.Ring

/-!
# A place above zero for a family of circle equations

When the common squared radius is transcendental, we can choose a valuation subring
in which it belongs to the maximal ideal. For each factorization of a circle equation,
at least one of the two factors then belongs to this ideal. A weighted sum of widths
and separation conditions on the constants force the complementary factors to be units.
-/

public section

namespace TDCSG

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]
  {s y : L} {w : ι → L} {a q : ι → K} {j C : K}

open Polynomial in
/-- A polynomial nonunit in a transcendental variable belongs to the maximal ideal
of some valuation subring containing every polynomial in that variable. -/
theorem exists_valuationSubring_of_not_isUnit (hs : Transcendental K s)
    {p : K[X]} (hp : ¬IsUnit p) :
    ∃ V : ValuationSubring L, (∀ g : K[X], aeval s g ∈ V) ∧ aeval s p ∈ V.nonunits := by
  let f := aeval (R := K) s
  let φ := AlgEquiv.ofInjective f (transcendental_iff_injective.mp hs)
  have hp' : ¬IsUnit (φ p) := fun h ↦ hp (by simpa using h.map φ.symm)
  obtain ⟨V, hV, hm⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A := f.range.toSubring) _ (Ideal.span_singleton_ne_top hp')
  exact ⟨V, fun g ↦ hV ⟨g, rfl⟩, hm ⟨φ p, Ideal.subset_span rfl, rfl⟩⟩

open Polynomial in
/-- A transcendental element has a zero at some valuation trivial on the base field. -/
theorem exists_valuationSubring_of_transcendental (hs : Transcendental K s) :
    ∃ V : ValuationSubring L, (∀ b : K, algebraMap K L b ∈ V) ∧ s⁻¹ ∉ V := by
  obtain ⟨V, hV, hsV⟩ := exists_valuationSubring_of_not_isUnit hs not_isUnit_X
  rw [aeval_X] at hsV
  exact ⟨V, fun b ↦ by simpa only [aeval_C] using hV (C b),
    (V.mem_nonunits_iff_or.mp hsV).resolve_left hs.ne_zero⟩

/-- For any valuation subring excluding the inverse of the common product, choose
a sign at each index so that the corresponding factor has inverse outside the subring. -/
theorem exists_circle_signs {V : ValuationSubring L} (hsV : s⁻¹ ∉ V)
    (hw : ∀ i, (w i - algebraMap K L j * (y + algebraMap K L (a i))) *
      (w i + algebraMap K L j * (y + algebraMap K L (a i))) = s) :
    ∃ e : ι → K, (∀ i, e i = j ∨ e i = -j) ∧
      ∀ i, w i - algebraMap K L (e i) * (y + algebraMap K L (a i)) ∈ V ∧
        (w i - algebraMap K L (e i) * (y + algebraMap K L (a i)))⁻¹ ∉ V := by
  have h (i : ι) : ∃ t : K, (t = j ∨ t = -j) ∧
      (w i - algebraMap K L t * (y + algebraMap K L (a i)))⁻¹ ∉ V := by
    by_cases hi : (w i - algebraMap K L j * (y + algebraMap K L (a i)))⁻¹ ∈ V
    · refine ⟨-j, Or.inr rfl, ?_⟩
      rw [map_neg, neg_mul, sub_neg_eq_add]
      intro hi'
      apply hsV
      rw [← hw i, mul_inv]
      exact mul_mem hi hi'
    · exact ⟨j, Or.inl rfl, hi⟩
  choose e he hd using h
  exact ⟨e, he, fun i ↦ ⟨(V.mem_or_inv_mem _).resolve_right (hd i), hd i⟩⟩

/-- Over a transcendental common product, choose a valuation subring containing the
base field and a sign at each index so that the selected factors vanish in the residue
field. Their inverses lie outside the valuation subring. -/
theorem exists_circle_place (hs : Transcendental K s)
    (hw : ∀ i, (w i - algebraMap K L j * (y + algebraMap K L (a i))) *
      (w i + algebraMap K L j * (y + algebraMap K L (a i))) = s) :
    ∃ (V : ValuationSubring L) (e : ι → K), (∀ i, e i = j ∨ e i = -j) ∧
      (∀ b : K, algebraMap K L b ∈ V) ∧ s⁻¹ ∉ V ∧
      ∀ i, w i - algebraMap K L (e i) * (y + algebraMap K L (a i)) ∈ V ∧
        (w i - algebraMap K L (e i) * (y + algebraMap K L (a i)))⁻¹ ∉ V := by
  obtain ⟨V, hV, hsV⟩ := exists_valuationSubring_of_transcendental hs
  obtain ⟨e, he, hd⟩ := exists_circle_signs hsV hw
  exact ⟨V, e, he, hV, hsV, hd⟩

variable {V : ValuationSubring L} {e : ι → K}

/-- Multiplication by a valuation integer preserves the maximal ideal. -/
theorem mul_mem_nonunits {x z : L} (hx : x ∈ V) (hz : z ∈ V.nonunits) :
    x * z ∈ V.nonunits := by
  rw [V.mem_nonunits_iff, map_mul]
  exact (mul_le_of_le_one_left zero_le ((V.valuation_le_one_iff x).mpr hx)).trans_lt
    (V.mem_nonunits_iff.mp hz)

/-- A nonzero constant is outside the maximal ideal of any valuation subring
containing the base field. -/
theorem algebraMap_notMem_nonunits (hV : ∀ b : K, algebraMap K L b ∈ V)
    (hC : C ≠ 0) : algebraMap K L C ∉ V.nonunits := by
  intro h
  have hne := (map_ne_zero (algebraMap K L)).mpr hC
  apply (V.mem_nonunits_iff_or.mp h).resolve_left hne
  rw [← map_inv₀]
  exact hV _

variable [Fintype ι]

/-- A weighted sum of congruences determines the common variable modulo the
maximal ideal if the constant terms do not already give the prescribed sum. -/
theorem circle_place_sum (hV : ∀ b : K, algebraMap K L b ∈ V)
    (hd : ∀ i, w i - algebraMap K L (e i) * (y + algebraMap K L (a i)) ∈ V.nonunits)
    (hsum : ∑ i, algebraMap K L (q i) * w i = algebraMap K L C)
    (hsep : ∑ i, q i * e i * a i ≠ C) :
    ∑ i, q i * e i ≠ 0 ∧ y ∈ V ∧
      algebraMap K L (C - ∑ i, q i * e i * a i) -
        algebraMap K L (∑ i, q i * e i) * y ∈ V.nonunits := by
  let A := ∑ i, q i * e i
  let B := ∑ i, q i * e i * a i
  have hD : algebraMap K L (C - B) - algebraMap K L A * y ∈ V.nonunits := by
    simp only [A, B, map_sub, ← hsum, map_sum, map_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine sum_mem fun i _ ↦ ?_
    convert mul_mem_nonunits (hV (q i)) (hd i) using 1
    ring
  have hA : A ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul, sub_zero] at hD
    exact algebraMap_notMem_nonunits hV (sub_ne_zero.mpr hsep.symm) hD
  refine ⟨hA, ?_, hD⟩
  have hAy := sub_mem (hV (C - B)) (ValuationSubring.nonunits_subset hD)
  rw [sub_sub_cancel] at hAy
  have hy := mul_mem (hV A⁻¹) hAy
  rwa [map_inv₀, inv_mul_cancel_left₀ ((map_ne_zero _).mpr hA)] at hy

/-- If neither the original nor any translated signed sum of offsets equals the
prescribed sum of widths, then all coordinates lie in the valuation subring and the
complementary factors are units. The signed sum of coefficients is nonzero. -/
theorem circle_place_units [CharZero K] (hj : j ≠ 0) (he : ∀ i, e i = j ∨ e i = -j)
    (hV : ∀ b : K, algebraMap K L b ∈ V)
    (hd : ∀ i, w i - algebraMap K L (e i) * (y + algebraMap K L (a i)) ∈ V ∧
      (w i - algebraMap K L (e i) * (y + algebraMap K L (a i)))⁻¹ ∉ V)
    (hsum : ∑ i, algebraMap K L (q i) * w i = algebraMap K L C)
    (hsep : ∑ i, q i * e i * a i ≠ C) (hshift : ∀ k, ∑ i, q i * e i * (a i - a k) ≠ C) :
    y ∈ V ∧ (∀ i, w i ∈ V) ∧
      (∀ i, (w i + algebraMap K L (e i) * (y + algebraMap K L (a i)))⁻¹ ∈ V) ∧
      ∑ i, q i * e i ≠ 0 := by
  have hd' (i : ι) := V.mem_nonunits_iff_or.mpr (Or.inr (hd i).2)
  obtain ⟨hA, hy, hD⟩ := circle_place_sum hV hd' hsum hsep
  refine ⟨hy, ?_, ?_, hA⟩
  · intro i
    have hw := add_mem (hd i).1 (mul_mem (hV (e i)) (add_mem hy (hV (a i))))
    rwa [sub_add_cancel] at hw
  intro k
  -- If both factors vanish, subtracting them forces the translated height to vanish.
  by_contra h
  have hdiff := sub_mem (V.mem_nonunits_iff_or.mpr (Or.inr h)) (hd' k)
  have h2e : 2 * e k ≠ 0 := by
    apply mul_ne_zero two_ne_zero
    rcases he k with he' | he' <;> simpa [he'] using hj
  have ht : y + algebraMap K L (a k) ∈ V.nonunits := by
    have heq : w k + algebraMap K L (e k) * (y + algebraMap K L (a k)) -
        (w k - algebraMap K L (e k) * (y + algebraMap K L (a k))) =
        algebraMap K L (2 * e k) * (y + algebraMap K L (a k)) := by
      rw [map_mul, map_ofNat]
      ring
    rw [heq] at hdiff
    have ht := mul_mem_nonunits (hV (2 * e k)⁻¹) hdiff
    rwa [map_inv₀, inv_mul_cancel_left₀ ((map_ne_zero _).mpr h2e)] at ht
  -- The weighted relation would then identify a translated signed sum with C.
  apply algebraMap_notMem_nonunits hV (sub_ne_zero.mpr (hshift k).symm)
  have heq : (∑ i, q i * e i * (a i - a k)) =
      (∑ i, q i * e i * a i) - (∑ i, q i * e i) * a k := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [heq, map_sub, map_sub, map_mul]
  convert add_mem hD (mul_mem_nonunits (hV (∑ i, q i * e i)) ht) using 1
  rw [map_sub]
  ring

end TDCSG

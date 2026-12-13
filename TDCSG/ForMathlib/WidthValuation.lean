/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.ForMathlib.CirclePlace
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.Ring

/-!
# Valuation bounds for widths on translated slices

A nonzero constant weighted sum of widths bounds every width by the growth of the
height in each valuation trivial on the base field. In particular, a width rational
in a transcendental height has no finite poles and has at most a simple pole at infinity.
It is therefore affine in the height.
-/

public section

namespace TDCSG

open IntermediateField Polynomial

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]
  {s y u t : L} {w : ι → L} {a q : ι → K} {b C : K} {V : ValuationSubring L}

private theorem right_mem_nonunits_of_mul {x z : L} (hx : x ∉ V.nonunits)
    (hxz : x * z ∈ V.nonunits) : z ∈ V.nonunits := by
  rw [V.mem_nonunits_iff_or, not_or, not_not] at hx
  have h := mul_mem_nonunits hx.2 hxz
  rwa [inv_mul_cancel_left₀ hx.1] at h

private theorem exists_sign_sub_mem_nonunits [CharZero K] (hV : ∀ b : K, algebraMap K L b ∈ V)
    {x : L} (hu : u ≠ 0) (hx : (x - u) * (x + u) * u⁻¹ ∈ V.nonunits) :
    ∃ e : K, x - algebraMap K L e * u ∈ V.nonunits := by
  by_cases hm : x - u ∈ V.nonunits
  · exact ⟨1, by simpa using hm⟩
  refine ⟨-1, ?_⟩
  rw [map_neg, map_one, neg_one_mul, sub_neg_eq_add]
  by_contra hp
  -- If both factors are outside the maximal ideal, cancellation puts their normalized
  -- difference, the constant two, in the maximal ideal.
  rw [mul_assoc] at hx
  have h₁ := right_mem_nonunits_of_mul hm hx
  rw [mul_left_comm] at hx
  have h₂ := right_mem_nonunits_of_mul hp hx
  have h := sub_mem h₁ h₂
  rw [← sub_mul, add_sub_sub_cancel, ← two_mul, mul_assoc, mul_inv_cancel₀ hu, mul_one] at h
  exact algebraMap_notMem_nonunits hV (two_ne_zero (α := K)) (by rwa [map_ofNat])

variable [Fintype ι]

/-- Scaling the height and the constants into a valuation subring also scales every
translated width into it, provided some weighted sum of widths is a nonzero constant. -/
theorem mul_width_mem_of_circle_relation [CharZero K]
    (hV : ∀ b : K, algebraMap K L b ∈ V)
    (hw : ∀ i, w i ^ 2 + (y + algebraMap K L (a i)) ^ 2 = s)
    (hsum : ∑ i, algebraMap K L (q i) * w i = algebraMap K L C)
    (hC : C ≠ 0) (hu : u ^ 2 + (y + algebraMap K L b) ^ 2 = s)
    (ht : t ∈ V) (hty : t * y ∈ V) : t * u ∈ V := by
  by_contra htu
  have ht₀ : t ≠ 0 := by rintro rfl; exact htu (by rw [zero_mul]; exact V.zero_mem)
  have hu₀ : u ≠ 0 := by rintro rfl; exact htu (by rw [mul_zero]; exact V.zero_mem)
  have hinv := V.inv_mem_nonunits_iff.mpr (Or.inr htu)
  have hprod (i : ι) : (w i - u) * (w i + u) * u⁻¹ ∈ V.nonunits := by
    have heq : (w i - u) * (w i + u) =
        (y + algebraMap K L b) ^ 2 - (y + algebraMap K L (a i)) ^ 2 := by
      rw [mul_comm, ← sq_sub_sq, sub_eq_sub_iff_add_eq_add, hw, add_comm, hu]
    have hm : t * ((w i - u) * (w i + u)) ∈ V := by
      rw [heq]
      convert mul_mem (sub_mem (hV b) (hV (a i)))
        (add_mem (add_mem hty hty) (mul_mem ht (add_mem (hV b) (hV (a i))))) using 1
      ring
    have h := mul_mem_nonunits hm hinv
    rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ ht₀, one_mul] at h
    exact h
  choose e he using fun i ↦ exists_sign_sub_mem_nonunits hV hu₀ (hprod i)
  have hd (i : ι) : w i - algebraMap K L (e i) * (u + algebraMap K L 0) ∈ V.nonunits := by
    simpa using he i
  have huV := (circle_place_sum (a := fun _ ↦ 0) hV hd hsum (by simp [hC.symm])).2.1
  exact htu (mul_mem ht huV)

private theorem exists_aeval_eq_of_mem_valuationSubring (hy : Transcendental K y)
    (huK : u ∈ K⟮y⟯)
    (h : ∀ V : ValuationSubring L, (∀ b : K, algebraMap K L b ∈ V) → y ∈ V → u ∈ V) :
    ∃ P : K[X], u = aeval y P := by
  obtain ⟨f, hf⟩ := (RatFunc.algEquivOfTranscendental y hy).surjective ⟨u, huK⟩
  have hdiv : u = aeval y f.num / aeval y f.denom := by
    rw [← RatFunc.algEquivOfTranscendental_apply y hy, hf]
  have hden : aeval y f.denom ≠ 0 :=
    (map_ne_zero_iff _ (transcendental_iff_injective.mp hy)).mpr f.denom_ne_zero
  have hunit : IsUnit f.denom := by
    by_contra hd
    obtain ⟨V, hV, hdV⟩ := exists_valuationSubring_of_not_isUnit hy hd
    have hK (b : K) : algebraMap K L b ∈ V := by simpa only [aeval_C] using hV (Polynomial.C b)
    have hu := h V hK (by simpa only [aeval_X] using hV X)
    -- The numerator and denominator would both vanish, contrary to Bézout's identity.
    have hnV := mul_mem_nonunits hu hdV
    rw [(eq_div_iff hden).mp hdiv] at hnV
    obtain ⟨p, q, hpq⟩ := f.isCoprime_num_denom
    have h₁ := add_mem (mul_mem_nonunits (hV p) hnV) (mul_mem_nonunits (hV q) hdV)
    rw [← map_mul, ← map_mul, ← map_add, hpq, map_one] at h₁
    exact algebraMap_notMem_nonunits hK one_ne_zero (by rwa [map_one])
  obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.mp hunit
  refine ⟨f.num * g, ?_⟩
  rw [map_mul, ← (eq_div_iff hden).mp hdiv, mul_assoc, ← map_mul, hg, map_one, mul_one]

/-- A rational function bounded at all finite places with at most a simple pole at
infinity is affine. The bounds are tested in the ambient field of the variable. -/
theorem exists_affine_of_mul_mem_valuationSubring (hy : Transcendental K y)
    (huK : u ∈ K⟮y⟯)
    (h : ∀ V : ValuationSubring L, (∀ b : K, algebraMap K L b ∈ V) →
      ∀ t : L, t ∈ V → t * y ∈ V → t * u ∈ V) :
    ∃ d f : K, u = algebraMap K L d * y + algebraMap K L f := by
  obtain ⟨P, hP⟩ := exists_aeval_eq_of_mem_valuationSubring hy huK fun V hV hyV ↦ by
    simpa using h V hV 1 V.one_mem (by rwa [one_mul])
  have hu : u = aeval y P.divX * y + algebraMap K L (P.coeff 0) := by
    simpa only [map_add, map_mul, aeval_X, aeval_C] using
      hP.trans (congrArg (aeval y) P.divX_mul_X_add.symm)
  -- The polynomial after removing the constant term and dividing by X is bounded
  -- in every valuation subring containing K. A nonconstant polynomial has a pole.
  have hdeg : P.divX.natDegree = 0 := by
    by_contra hd
    have htr := hy.aeval P.divX hd (mem_nonZeroDivisors_iff_ne_zero.mpr
      (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hd))))
    have htr' : Transcendental K (aeval y P.divX)⁻¹ := fun h ↦ htr (IsAlgebraic.inv_iff.mp h)
    obtain ⟨V, hV, hpole⟩ := exists_valuationSubring_of_transcendental htr'
    rw [inv_inv] at hpole
    apply hpole
    rcases V.mem_or_inv_mem y with hyV | hyV
    · induction P.divX using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X]
        exact mul_mem (hV c) (pow_mem hyV n)
    · have h₁ := h V hV y⁻¹ hyV (by rw [inv_mul_cancel₀ hy.ne_zero]; exact V.one_mem)
      have h₂ := sub_mem h₁ (mul_mem hyV (hV (P.coeff 0)))
      rw [← mul_sub, hu, add_sub_cancel_right, mul_comm _ y,
        inv_mul_cancel_left₀ hy.ne_zero] at h₂
      exact h₂
  refine ⟨P.divX.coeff 0, P.coeff 0, ?_⟩
  rwa [eq_C_of_natDegree_eq_zero hdeg, aeval_C] at hu

/-- Every translated width rational in a transcendental height is affine in that
height when the given widths have nonzero constant weighted sum. -/
theorem exists_affine_of_circle_relation [CharZero K] (hy : Transcendental K y)
    (hw : ∀ i, w i ^ 2 + (y + algebraMap K L (a i)) ^ 2 = s)
    (hsum : ∑ i, algebraMap K L (q i) * w i = algebraMap K L C)
    (hC : C ≠ 0) (hu : u ^ 2 + (y + algebraMap K L b) ^ 2 = s) (huK : u ∈ K⟮y⟯) :
    ∃ d f : K, u = algebraMap K L d * y + algebraMap K L f :=
  exists_affine_of_mul_mem_valuationSubring hy huK fun _ hV _ ↦
    mul_width_mem_of_circle_relation hV hw hsum hC hu

end TDCSG

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.ForMathlib.CirclePlace
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# A square root obstruction for a linear relation on a circle

The squared radius is prime in a finitely generated algebra containing all the
coordinates. Indeed, at a place where the squared radius vanishes, the linear
relation determines the height modulo the squared radius. Adjoining inverses of
the complementary factors makes the quotient a copy of the base field.
-/

public section

namespace TDCSG

open IntermediateField Set

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A prime in a finitely generated algebra cannot be a square in its field of fractions. -/
private theorem notMem_adjoin_of_prime {S : Set L} (hS : S.Finite)
    {p : Algebra.adjoin K S} (hp : Prime p) {r : L} (hr : r ^ 2 = (p : L)) :
    r ∉ IntermediateField.adjoin K S := by
  let B := Algebra.adjoin K S
  have : Algebra.FiniteType K B := Algebra.FiniteType.adjoin_of_finite hS
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  intro h
  obtain ⟨x, hx, z, hz, rfl⟩ := mem_adjoin_iff_div.mp h
  have hz₀ : z ≠ 0 := by
    rintro rfl
    exact hp.ne_zero (Subtype.ext (by simpa using hr.symm))
  let X : B := ⟨x, hx⟩
  let Z : B := ⟨z, hz⟩
  have hZ : Z ≠ 0 := fun h ↦ hz₀ (congrArg Subtype.val h)
  have hsq : X ^ 2 = p * Z ^ 2 := by
    apply Subtype.ext
    exact (div_eq_iff (pow_ne_zero 2 hz₀)).mp (by rwa [div_pow] at hr)
  have hfin := FiniteMultiplicity.of_prime_left hp (mul_ne_zero hp.ne_zero (pow_ne_zero 2 hZ))
  have he := congrArg (multiplicity p) hsq
  rw [multiplicity_pow hp, multiplicity_mul hp hfin, hp.irreducible.multiplicity_self,
    multiplicity_pow hp] at he
  omega

/-- A proper ideal is prime if all the generators become constants in the quotient. -/
private theorem isPrime_of_generators_mem_bot {S : Set L} (I : Ideal (Algebra.adjoin K S))
    [Nontrivial (Algebra.adjoin K S ⧸ I)]
    (h : ∀ x : Algebra.adjoin K S, (x : L) ∈ S →
      Ideal.Quotient.mkₐ K I x ∈ (⊥ : Subalgebra K (Algebra.adjoin K S ⧸ I))) :
    I.IsPrime := by
  let B := Algebra.adjoin K S
  let f := Ideal.Quotient.mkₐ K I
  have hgen : Algebra.adjoin K ((↑) ⁻¹' S : Set B) ≤ (⊥ : Subalgebra K (B ⧸ I)).comap f :=
    Algebra.adjoin_le h
  rw [Algebra.adjoin_adjoin_coe_preimage] at hgen
  have hsurj : Function.Surjective (algebraMap K (B ⧸ I)) := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I y
    exact hgen (Algebra.mem_top (R := K) (x := x))
  let e := RingEquiv.ofBijective (algebraMap K (B ⧸ I)) ⟨(algebraMap K _).injective, hsurj⟩
  exact (Ideal.Quotient.isDomain_iff_prime I).mp (e.symm.injective.isDomain e.symm)

variable {ι : Type*} [Fintype ι] {a q e : ι → K} {C : K}

/-- If all the chosen factors vanish, the linear relation determines every coordinate,
including the inverses of the complementary factors. -/
private theorem circle_generators_mem_bot {A : Type*} [CommRing A] [Nontrivial A] [Algebra K A]
    {y : A} {w u : ι → A}
    (hw : ∀ i, w i = algebraMap K A (e i) * (y + algebraMap K A (a i)))
    (hu : ∀ i, (w i + algebraMap K A (e i) * (y + algebraMap K A (a i))) * u i = 1)
    (hsum : ∑ i, algebraMap K A (q i) * w i = algebraMap K A C)
    (hq : ∑ i, q i * e i ≠ 0) :
    y ∈ (⊥ : Subalgebra K A) ∧ (∀ i, w i ∈ (⊥ : Subalgebra K A)) ∧
      ∀ i, u i ∈ (⊥ : Subalgebra K A) := by
  let f := algebraMap K A
  let b := ∑ i, q i * e i
  let d := ∑ i, q i * e i * a i
  have heq : f b * y + f d = f C := by
    dsimp only [f, b, d]
    simp only [map_sum, map_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    simpa only [hw, mul_add, ← mul_assoc] using hsum
  have hy : y ∈ (⊥ : Subalgebra K A) := by
    refine Algebra.mem_bot.mpr ⟨b⁻¹ * (C - d), ?_⟩
    change f _ = _
    rw [map_mul, map_sub, ← heq, add_sub_cancel_right, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hq, map_one, one_mul]
  have hconst (x : K) : f x ∈ (⊥ : Subalgebra K A) := Subalgebra.algebraMap_mem _ _
  have hw' (i : ι) : w i ∈ (⊥ : Subalgebra K A) := by
    rw [hw i]
    exact mul_mem (hconst _) (add_mem hy (hconst _))
  refine ⟨hy, hw', fun i ↦ ?_⟩
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (add_mem (hw' i) (hw' i))
  have hu' : f c * u i = 1 := by rw [show f c = _ from hc, hw i]; simpa only [hw] using hu i
  have hc₀ : c ≠ 0 := by
    rintro rfl
    simp at hu'
  refine Algebra.mem_bot.mpr ⟨c⁻¹, ?_⟩
  change f _ = _
  calc
    f c⁻¹ = f c⁻¹ * (f c * u i) := by rw [hu', mul_one]
    _ = u i := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₀, map_one, one_mul]

/-- The chosen factors vanish modulo the squared radius, so every generator reduces
to a constant. -/
private theorem prime_of_circle_relation {S : Set L}
    {p Y : Algebra.adjoin K S} {W U : ι → Algebra.adjoin K S}
    (hp : p ≠ 0) (hn : ¬IsUnit p)
    (hgen : ∀ x : Algebra.adjoin K S, (x : L) ∈ S → x ∈ insert p (insert Y (range W ∪ range U)))
    (hw : ∀ i, W i - algebraMap K _ (e i) * (Y + algebraMap K _ (a i)) = p * U i)
    (hu : ∀ i, (W i + algebraMap K _ (e i) * (Y + algebraMap K _ (a i))) * U i = 1)
    (hsum : ∑ i, algebraMap K _ (q i) * W i = algebraMap K _ C)
    (hq : ∑ i, q i * e i ≠ 0) :
    Prime p := by
  let B := Algebra.adjoin K S
  let I : Ideal B := Ideal.span {p}
  have : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (Ideal.span_singleton_ne_top hn)
  let f : Algebra.adjoin K S →ₐ[K] B ⧸ I := Ideal.Quotient.mkₐ K I
  have hf : f p = 0 := Ideal.Quotient.mk_singleton_self p
  have hw' (i : ι) : f (W i) = algebraMap K (B ⧸ I) (e i) *
      (f Y + algebraMap K (B ⧸ I) (a i)) := by
    simpa only [map_sub, map_mul, map_add, AlgHom.commutes, hf, zero_mul, sub_eq_zero]
      using congrArg f (hw i)
  have hu' (i : ι) : (f (W i) + algebraMap K (B ⧸ I) (e i) *
      (f Y + algebraMap K (B ⧸ I) (a i))) * f (U i) = 1 := by
    simpa only [map_mul, map_add, AlgHom.commutes, map_one] using congrArg f (hu i)
  have hsum' : ∑ i, algebraMap K (B ⧸ I) (q i) * f (W i) = algebraMap K (B ⧸ I) C := by
    simpa only [map_sum, map_mul, AlgHom.commutes] using congrArg f hsum
  obtain ⟨hy, hw'', hu''⟩ := circle_generators_mem_bot (w := f ∘ W) (u := f ∘ U) hw' hu' hsum' hq
  refine (Ideal.span_singleton_prime hp).mp (isPrime_of_generators_mem_bot I ?_)
  intro x hx
  rcases hgen x hx with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · change f x ∈ _
    rw [hf]
    exact zero_mem _
  · exact hy
  · exact hw'' i
  · exact hu'' i

variable {s y : L} {w : ι → L} {j : K}

/-- A linear relation separating the signed sums excludes a square root of the squared
radius from the field generated by the squared radius, height and all half-widths. -/
theorem notMem_adjoin_of_sq_eq_of_circle_relation [CharZero K]
    (hs : Transcendental K s)
    (hw : ∀ i, (w i - algebraMap K L j * (y + algebraMap K L (a i))) *
      (w i + algebraMap K L j * (y + algebraMap K L (a i))) = s)
    (hsum : ∑ i, algebraMap K L (q i) * w i = algebraMap K L C)
    (hj : j ≠ 0)
    (hsep : ∀ e : ι → K, (∀ i, e i = j ∨ e i = -j) →
      (∑ i, q i * e i * a i) ≠ C ∧ ∀ k, (∑ i, q i * e i * (a i - a k)) ≠ C)
    {r : L} (hr : r ^ 2 = s) :
    r ∉ IntermediateField.adjoin K (insert s (insert y (range w))) := by
  obtain ⟨V, e, he, hV, hsV, hd⟩ := exists_circle_place hs hw
  obtain ⟨hy, hwV, huV, hq⟩ := circle_place_units hj he hV hd hsum (hsep e he).1 (hsep e he).2
  let d (i : ι) := w i + algebraMap K L (e i) * (y + algebraMap K L (a i))
  let u (i : ι) := (d i)⁻¹
  have hprod (i : ι) : (w i - algebraMap K L (e i) * (y + algebraMap K L (a i))) * d i = s := by
    dsimp only [d]
    rcases he i with hi | hi
    · rw [hi, hw]
    rw [hi, map_neg, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm, hw]
  have hd₀ (i : ι) : d i ≠ 0 := right_ne_zero_of_mul (by rw [hprod]; exact hs.ne_zero)
  let S := insert s (insert y (range w ∪ range u))
  let B := Algebra.adjoin K S
  let p : B := ⟨s, Algebra.subset_adjoin (mem_insert _ _)⟩
  let Y : B := ⟨y, Algebra.subset_adjoin (Or.inr (mem_insert _ _))⟩
  let W (i : ι) : B := ⟨w i, Algebra.subset_adjoin (Or.inr (Or.inr (Or.inl (mem_range_self i))))⟩
  let U (i : ι) : B := ⟨u i, Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (mem_range_self i))))⟩
  -- The valuation subring contains the generators but excludes the inverse of p.
  have hBV : B.toSubring ≤ V.toSubring := by
    rw [Algebra.adjoin_eq_ring_closure]
    refine Subring.closure_le.mpr (union_subset (range_subset_iff.mpr hV) ?_)
    exact insert_subset ((V.mem_or_inv_mem s).resolve_right hsV) (insert_subset hy
      (union_subset (range_subset_iff.mpr hwV) (range_subset_iff.mpr huV)))
  have hn : ¬IsUnit p := by
    intro h
    obtain ⟨x, hx⟩ := h.exists_right_inv
    apply hsV
    have heq : s * (x : L) = 1 := congrArg Subtype.val hx
    rw [inv_eq_of_mul_eq_one_right heq]
    exact hBV x.property
  have hp : p ≠ 0 := fun h ↦ hs.ne_zero (congrArg Subtype.val h)
  have hprime : Prime p := by
    refine prime_of_circle_relation (Y := Y) (W := W) (U := U) (a := a) (C := C)
      hp hn ?_ ?_ ?_ ?_ hq
    · intro x hx
      rcases hx with h | h | ⟨i, h⟩ | ⟨i, h⟩
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Or.inl ⟨i, Subtype.ext h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, Subtype.ext h⟩))
    · intro i
      apply Subtype.ext
      change w i - algebraMap K L (e i) * (y + algebraMap K L (a i)) = s * (d i)⁻¹
      rw [← hprod i, mul_inv_cancel_right₀ (hd₀ i)]
    · intro i
      exact Subtype.ext (mul_inv_cancel₀ (hd₀ i))
    · apply Subtype.ext
      change B.val (∑ i, algebraMap K B (q i) * W i) = B.val (algebraMap K B C)
      rw [map_sum]
      simp only [map_mul, AlgHom.commutes]
      exact hsum
  have hS : S.Finite := (((finite_range w).union (finite_range u)).insert y).insert s
  exact fun h ↦ notMem_adjoin_of_prime hS hprime hr
    (adjoin.mono K _ S (insert_subset_insert (insert_subset_insert subset_union_left)) h)

/-- Under the same separation hypothesis the radius is outside the field generated
by its square and the height. -/
theorem notMem_adjoin_pair_of_sq_eq_of_circle_relation [CharZero K]
    (hs : Transcendental K s)
    (hw : ∀ i, (w i - algebraMap K L j * (y + algebraMap K L (a i))) *
      (w i + algebraMap K L j * (y + algebraMap K L (a i))) = s)
    (hsum : ∑ i, algebraMap K L (q i) * w i = algebraMap K L C)
    (hj : j ≠ 0)
    (hsep : ∀ e : ι → K, (∀ i, e i = j ∨ e i = -j) →
      (∑ i, q i * e i * a i) ≠ C ∧ ∀ k, (∑ i, q i * e i * (a i - a k)) ≠ C)
    {r : L} (hr : r ^ 2 = s) :
    r ∉ K⟮s, y⟯ := by
  intro h
  apply notMem_adjoin_of_sq_eq_of_circle_relation hs hw hsum hj hsep hr
  exact adjoin.mono K _ _ (insert_subset_insert (singleton_subset_iff.mpr (mem_insert _ _))) h

end TDCSG

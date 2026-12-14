/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.RepresentationTheory.Character
import Mathlib.LinearAlgebra.PID
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat

/-!
# Integer coefficients for a simultaneous permutation projector

Let the bad space of a representation be the span of fixed vectors of a
conjugation-stable family of subgroups. One central integer combination
of group elements projects onto it after division by the group order.
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar.Power

open Finset

noncomputable section

variable {G : Type*} [Group G]

/-- Each conjugate of an allowed subgroup contains an allowed subgroup. -/
structure Family (G : Type*) [Group G] where
  allows : Subgroup G → Prop
  conj : ∀ {H}, allows H → ∀ g : G, ∃ K, allows K ∧ ∀ k ∈ K, g⁻¹ * k * g ∈ H

/-- Rational functions invariant under left translations by one allowed subgroup. -/
def Fixed (A : Family G) (f : G → ℚ) : Prop :=
  ∃ H, A.allows H ∧ ∀ h ∈ H, ∀ x, f (h * x) = f x

variable [Fintype G]

open Classical in
/-- The character at inverses lies in the span of fixed functions. Its sum
on a right coset is zero unless that coset contains the identity. -/
def Certificate (A : Family G) (c : G → ℤ) : Prop :=
  (∀ g h, c (g * h) = c (h * g)) ∧
  (fun g ↦ (c g⁻¹ : ℚ)) ∈ Submodule.span ℚ {f | Fixed A f} ∧
  ∀ (H : Subgroup G), A.allows H → ∀ g : G,
    ∑ h : H, c (h * g) = if g ∈ H then Fintype.card G else 0

private def shift (g : G) : Module.End ℚ (G → ℚ) where
  toFun f x := f (g⁻¹ * x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private abbrev space (A : Family G) :=
  Submodule.span ℚ {f | Fixed A f}

omit [Fintype G] in
private theorem translate {A : Family G} {f : G → ℚ} (hf : f ∈ space A) (a b : G) :
    (fun x ↦ f (a⁻¹ * x * b)) ∈ space A := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨H, hH, he⟩ := hf
    obtain ⟨K, hK, hk⟩ := A.conj hH a
    refine Submodule.subset_span (show Fixed A (fun x ↦ f (a⁻¹ * x * b)) from
      ⟨K, hK, fun k h x ↦ ?_⟩)
    simpa [mul_assoc] using he _ (hk k h) (a⁻¹ * x * b)
  | zero => exact (space A).zero_mem
  | add _ _ _ _ hx hy => exact (space A).add_mem hx hy
  | smul c _ _ hx => exact (space A).smul_mem c hx

private def regular (A : Family G) : Representation ℚ G (space A) where
  toFun g := (shift g).restrict (p := space A) (q := space A) (fun f hf ↦ by
    simpa [shift] using translate hf g 1)
  map_one' := by
    ext f x
    change f.val ((1 : G)⁻¹ * x) = f.val x
    simp
  map_mul' g h := by
    ext f x
    change f.val ((g * h)⁻¹ * x) = f.val (h⁻¹ * (g⁻¹ * x))
    simp [mul_assoc]

omit [Fintype G] in
private theorem coeff_mem [Finite G] (A : Family G) :
    (fun g ↦ (regular A).character g⁻¹) ∈ space A := by
  classical
  let := Fintype.ofFinite G
  let b := Module.finBasis ℚ (space A)
  have h (i) : (fun g ↦ b.coord i (regular A g⁻¹ (b i))) ∈ space A := by
    obtain ⟨φ, hφ⟩ := (b.coord i).exists_extend
    have he : (fun g ↦ b.coord i (regular A g⁻¹ (b i))) =
        ∑ x : G, φ (Pi.basisFun ℚ G x) • (fun g ↦ (b i).val (g * x)) := by
      funext g
      rw [← hφ, LinearMap.comp_apply, ← (Pi.basisFun ℚ G).sum_repr
        ((space A).subtype (regular A g⁻¹ (b i))), map_sum, Finset.sum_apply]
      apply sum_congr rfl
      intro x _
      rw [map_smul, Pi.basisFun_repr, smul_eq_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
      change _ * (b i).val ((g⁻¹)⁻¹ * x) = _
      rw [inv_inv]
    rw [he]
    exact (space A).sum_mem fun x _ ↦ (space A).smul_mem _ (by
      simpa using translate (b i).property 1 x)
  convert (space A).sum_mem (t := univ) (fun i _ ↦ h i) using 1
  funext g
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℚ b, Matrix.trace,
    Finset.sum_apply]
  simp [LinearMap.toMatrix_apply]

open Classical in
private theorem coset (A : Family G) (H : Subgroup G) (hH : A.allows H) (g : G) :
    ∑ h : H, (regular A).character (h * g) =
      if g ∈ H then (Fintype.card G : ℚ) else 0 := by
  let T := ∑ h : H, shift (h * g)
  have ht (f : G → ℚ) : T f ∈ space A := by
    refine Submodule.subset_span (show Fixed A (T f) from ⟨H, hH, fun h hh x ↦ ?_⟩)
    simp only [T, LinearMap.sum_apply, Finset.sum_apply]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft (⟨h, hh⟩ : H)) _ _ fun k ↦ ?_
    change f ((k.val * g)⁻¹ * x) = f (((h * k.val) * g)⁻¹ * (h * x))
    simp [mul_assoc]
  have he : ∑ h : H, regular A (h * g) =
      T.restrict (p := space A) (q := space A) (fun f _ ↦ ht f) := by
    ext f x
    simp [regular, T, LinearMap.sum_apply]
  simp only [Representation.character, ← map_sum, he,
    LinearMap.trace_restrict_eq_of_forall_mem (space A) T ht]
  rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ G), Matrix.trace]
  have hd (x : G) : (T (Pi.basisFun ℚ G x)) x = if g ∈ H then (1 : ℚ) else 0 := by
    simp only [T, LinearMap.sum_apply, Finset.sum_apply, shift, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.basisFun_apply, Pi.single_apply, inv_mul_eq_iff_eq_mul,
      eq_comm (a := x), mul_eq_right]
    by_cases hg : g ∈ H
    · rw [ite_eq_left hg, sum_eq_single (⟨g⁻¹, H.inv_mem hg⟩ : H)]
      · simp
      · intro h _ hn
        exact ite_eq_right (fun he ↦ hn (Subtype.ext (eq_inv_of_mul_eq_one_left he)))
      · simp
    · rw [ite_eq_right hg]
      exact sum_eq_zero fun h _ ↦ ite_eq_right (fun he ↦ hg (by
        rw [eq_inv_of_mul_eq_one_right (show h.val * g = 1 from he)]
        exact H.inv_mem h.property))
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, hd]
  split <;> simp

/-- Simultaneous integer certificate for every finite group and normal family. -/
theorem exists_certificate (A : Family G) : ∃ c : G → ℤ, Certificate A c := by
  classical
  choose c hc using fun g ↦ IsIntegrallyClosed.isIntegral_iff.mp
    ((regular A).isIntegral_character g)
  change ∀ g, (c g : ℚ) = (regular A).character g at hc
  refine ⟨c, fun g h ↦ ?_, ?_, fun H hH g ↦ ?_⟩
  · apply Int.cast_injective (α := ℚ)
    rw [hc, hc, Representation.char_mul_comm]
  · simp_rw [hc]
    exact coeff_mem A
  · apply Int.cast_injective (α := ℚ)
    simpa [hc] using coset A H hH g
end

end TDCSG.Tensor.Laminar.Power

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Downstream checks of diffuse occupation codes -/

set_option autoImplicit false

open MeasureTheory Set
open TDCSG.Walls.OrbitMeter
open scoped InnerProductSpace lp

namespace TDCSG.Physics.DiffuseWindow.Controls

local notation "R" => criticalRadius 5

/-- The center of each above-critical window is occupied. -/
theorem center {r : ℝ} (hr : R < r) (z : ℂ) : value r z z = 1 := by
  simp [value, window, zero_mem_closedSublevel hr.le]

/-- Swapping which window holds the offset and which one tests it preserves the reading. -/
theorem cross (r s : ℝ) (z : ℂ) :
    (∫ x in closedSublevel s, value r x z) = ∫ x in closedSublevel r, value s x z := by
  have aux (a b : ℝ) : (∫ x in closedSublevel b, value a x z) = conv (window a) (window b) z := by
    rw [← integral_indicator (isClosed_closedSublevel b).measurableSet, conv,
      convolution_mul_swap]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x ↦ by
      by_cases h : x ∈ closedSublevel b <;> simp [value, window, h]
  rw [aux, aux, conv_comm]

/-- Two copies of the same radius are not two sectors in this construction. -/
theorem repeated (r : ℝ) : IsEmpty (Code (pair r r)) :=
  ⟨fun C ↦ Bool.false_ne_true (C.distinct (a₁ := false) (a₂ := true) rfl)⟩

/-- The same orthogonal pair works at every site. Both origin outcomes occur.
Learning the sector and the origin jointly distinguishes the basis letters. -/
theorem qubit {r s : ℝ} (hr : R < r) (hrs : r < s) :
    ∃ C : Code (pair r s),
      Orthonormal ℂ C.state ∧
      (∀ z, IsSelfAdjoint (site (pair r s) z) ∧
        site (pair r s) z * site (pair r s) z = site (pair r s) z) ∧
      (∀ z x y, ⟪C.encoder x, site (pair r s) z (C.encoder y)⟫_ℂ =
        (C.profile z : ℂ) * ⟪x, y⟫_ℂ) ∧
      C.profile 0 ∈ Ioo (0 : ℝ) 1 ∧
      C.profile 0 = volume.real (closedSublevel r) /
        (volume.real (closedSublevel r) + volume.real (closedSublevel s)) ∧
      (∀ k i : Bool,
        ⟪C.state k i, site (pair r s) 0 (C.state k) i⟫_ℂ =
          if k = i then (C.profile 0 : ℂ) else 0) := by
  obtain ⟨t, C, _, h⟩ := exists_swapped hr (hr.trans hrs) hrs.ne
  exact ⟨C, C.orthonormal, fun z ↦ ⟨site_selfAdjoint _ z, site_idem _ z⟩, C.compress,
    h.profile_zero_mem, by rw [h.profile_zero, min_eq_left hrs.le], h.joint_entry⟩

/-- Sector alone has scalar compression. The joint test has unequal diagonals. -/
theorem joint {r s : ℝ} {C : Code (pair r s)} {t : ℂ} (h : Swapped C t) (i : Bool) :
    (∀ x y, ⟪C.encoder x i, C.encoder y i⟫_ℂ = (C.prior i : ℂ) * ⟪x, y⟫_ℂ) ∧
      ⟪C.state i i, site (pair r s) 0 (C.state i) i⟫_ℂ ≠
        ⟪C.state (!i) i, site (pair r s) 0 (C.state (!i)) i⟫_ℂ := by
  refine ⟨C.sector_compress i, ?_⟩
  have hi : (!i) ≠ i := by cases i <;> decide
  simp [h.joint_entry, hi, h.profile_zero_mem.1.ne']

/-- A site with two possible outcomes still kills every off-diagonal matrix entry. -/
theorem origin :
    ∃ C : Code (pair (R + 1) (R + 2)), 0 < C.profile 0 ∧
      C.profile 0 < 1 ∧
      ⟪C.state false, site (pair (R + 1) (R + 2)) 0 (C.state true)⟫_ℂ = 0 := by
  obtain ⟨C, _, _, _, hp, _⟩ := qubit (r := R + 1) (s := R + 2) (by linarith) (by linarith)
  exact ⟨C, hp.1, hp.2, by simp [C.site_entry]⟩

/-- A concrete family with continuous amplitudes and strictly separated closed supports. -/
noncomputable def radius (i : Fin 3) : ℝ := R + 1 + i.val

theorem three :
    ∃ C : Code radius, (∀ k i, Continuous (C.amp k i)) ∧
      (∀ k, ∑ i, (∫ x, C.amp k i x ^ 2) = 1) ∧
      (∀ k l, k ≠ l → ∀ i, Disjoint (tsupport (C.amp k i)) (tsupport (C.amp l i))) ∧
      (∀ z, (ContinuousLinearMap.adjoint C.encoder.toContinuousLinearMap).comp
        ((site radius z).comp C.encoder.toContinuousLinearMap) =
          (C.profile z : ℂ) • (1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))) ∧
      0 < ∫ z, C.profile z := by
  have hr (i : Fin 3) : R < radius i :=
    (lt_add_one _).trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hd : Function.Injective radius := by
    intro i j h
    have hv : (i.val : ℝ) = j.val := add_left_cancel h
    exact Fin.val_injective (Nat.cast_injective hv)
  obtain ⟨C, hc, _⟩ := exists_continuous (by decide) radius hr hd
  exact ⟨C, hc, C.norm_sq, C.separated, C.adjoint_compress, C.integral_profile_pos⟩

/-- Even taking the offset itself for the row label, counting amplitudes fail. -/
theorem counting {ι : Type} [Fintype ι] {r : ι → ℝ} (C : Code r) (k i : ι) (w : ℓ²(ℂ, ℂ)) :
    ¬(∀ᵐ x ∂volume, C.state k i x = w x) :=
  C.not_counting k i id Function.injective_id w

#print axioms center
#print axioms cross
#print axioms repeated
#print axioms qubit
#print axioms joint
#print axioms origin
#print axioms three
#print axioms counting
#print axioms exists_swapped
#print axioms exists_pair
#print axioms exists_continuous
#print axioms exists_finite
#print axioms Code.disjoint
#print axioms Code.encoder_basis
#print axioms Code.adjoint_compress
#print axioms Code.profile_mem
#print axioms Code.integral_profile
#print axioms Code.not_counting
#print axioms Swapped.joint_compress
#print axioms Swapped.joint_entry
#print axioms site_ae

end TDCSG.Physics.DiffuseWindow.Controls

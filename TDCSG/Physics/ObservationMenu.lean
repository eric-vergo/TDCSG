/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ObservationMenuDecoder
public import TDCSG.Physics.ObservationMenuDilation
public import TDCSG.Physics.ObservationMenuGrouping

/-!
# Realizing finite quantum measurements by distant occupation tests

Fix the radii and code for the product of the outcome and input index sets.
The square-root isometry depends on the measurement, the physical menu on the
erasure. The two choices are independent. Each single site and each sector
separately still has scalar compression.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open TDCSG.Five TDCSG.Five.Label TDCSG.CriticalRadius TDCSG.Walls.OrbitRow
open TDCSG.Walls.OrbitMeter TDCSG.Physics.DiffuseWindow
open scoped InnerProductSpace

namespace TDCSG.Physics.ObservationMenu

variable {n : ℕ} {ι α κ : Type} [Fintype ι] [Fintype α] [Fintype κ]

/-- Transport the finite code to an arbitrary nonempty finite set of labels. -/
theorem exists_code (r : ι → ℝ) [Nonempty ι] (hd : Function.Injective r)
    (hr : ∀ i, criticalRadius 5 < r i) : Nonempty (Code r) := by
  let e := Fintype.equivFin ι
  obtain ⟨C⟩ := exists_finite Fintype.card_pos (r ∘ e.symm) (fun j ↦ hr _)
    (hd.comp e.symm.injective)
  refine ⟨{
    distinct := hd
    above := hr
    amp := fun k i ↦ C.amp (e k) (e i)
    measurable := fun k i ↦ C.measurable _ _
    compact := fun k i ↦ C.compact _ _
    nonneg := fun k i ↦ C.nonneg _ _
    integrable := fun k i ↦ C.integrable _ _
    prior := C.prior ∘ e
    mass := fun k i ↦ C.mass _ _
    positive := fun i ↦ C.positive _
    normalized := (e.sum_comp C.prior).trans C.normalized
    separated := fun k l h i ↦ C.separated _ _ (e.injective.ne h) _
    profile := C.profile
    reading := ?_ }⟩
  intro z k
  refine Eq.trans ?_ (C.reading z (e k))
  exact Fintype.sum_equiv e _ _ fun i ↦ by simp

/-- There is no arithmetic restriction on how many distinct radii can be used. -/
theorem exists_radii (ι : Type) [Finite ι] :
    ∃ r : ι → ℝ, Function.Injective r ∧ ∀ i, criticalRadius 5 < r i := by
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  refine ⟨fun i ↦ criticalRadius 5 + ((e i).val + 1 : ℝ), ?_, fun i ↦ ?_⟩
  · intro i j hij
    exact e.injective (Fin.ext (Nat.cast_injective (R := ℝ)
      (add_right_cancel (add_left_cancel hij))))
  · exact lt_add_of_pos_right _ (by positivity)

variable {r : α × κ → ℝ} {C : Code r} {z : Fin n → Label} {d : (Fin n → Bool) → α × κ}
  {M : α → K κ →L[ℂ] K κ}

/-- Group the recovered letters by their first coordinate. The entire matrix
of every requested effect is obtained with the very same physical menu. -/
theorem Decodes.measure (hd : Decodes C z d) (hM : IsPOVM M) (a : α) (v w : K κ) :
    ObservationMenu.response r z ((Prod.fst ∘ d) ⁻¹' {a})
        (C.encoder (hM.isometry v)) (C.encoder (hM.isometry w)) = ⟪v, M a w⟫_ℂ := by
  classical
  rw [preimage_comp, hd.response, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simpa using hM.isometry_inner a v w
  · intro b _ hba
    simp [hba]

/-- One encoder for all erasures with arbitrarily large holes. The input
isometry is specified before the erasure or the finite menu is chosen. -/
theorem realize (C : Code r) (hM : IsPOVM M) :
    ∃ U : K κ →ₗᵢ[ℂ] K (α × κ), Private r (C.encoder.comp U) ∧
      ∀ E : Set ℂ, ¬ RelativelyDense E → Measures r E (C.encoder.comp U) M := by
  refine ⟨hM.isometry, private_encoder C _, fun E hE ↦ ?_⟩
  obtain ⟨n, z, hz, d, hd⟩ := exists_decoder C hE
  exact ⟨n, z, hz, Prod.fst ∘ d, hd.measure hM⟩

/-- A code and one finite menu per erasure suffice for all finite measurements
of the given shape, changing only the square-root isometry. -/
theorem universal [Nonempty α] [Nonempty κ] (r : α × κ → ℝ) (hinj : Function.Injective r)
    (hr : ∀ i, criticalRadius 5 < r i) :
    ∃ C : Code r, ∀ E : Set ℂ, ¬ RelativelyDense E →
      ∃ n : ℕ, ∃ z : Fin n → Label, Outside z E ∧ ∃ d : (Fin n → Bool) → α,
        ∀ (M : α → K κ →L[ℂ] K κ) (hM : IsPOVM M), Private r (C.encoder.comp hM.isometry) ∧
          ∀ a v w, response r z (d ⁻¹' {a}) (C.encoder (hM.isometry v))
            (C.encoder (hM.isometry w)) = ⟪v, M a w⟫_ℂ := by
  obtain ⟨C⟩ := exists_code r hinj hr
  refine ⟨C, fun E hE ↦ ?_⟩
  obtain ⟨n, z, hz, d, hd⟩ := exists_decoder C hE
  exact ⟨n, z, hz, Prod.fst ∘ d, fun M hM ↦ ⟨private_encoder C _, hd.measure hM⟩⟩

end TDCSG.Physics.ObservationMenu

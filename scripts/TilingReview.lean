/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-!
# Independent tests of the tiling foundation
-/

open DiscreteTiling Metric TDCSG TDCSG.Five TDCSG.Five.Label
open TDCSG.Physics.Code TDCSG.Tiling
open scoped ComplexConjugate Pointwise

namespace TilingReview

private abbrev PairPerm := Equiv.Perm (Fin 2)

private def pairedTiles : Protoset PairPerm (Fin 2) Bool :=
  ⟨fun b ↦ ⟨Set.univ, if b then ⊤ else ⊥⟩⟩

/-- Identical supports at two indices allow different marking counts. -/
theorem distinct_fibre_sizes :
    (Nat.card {t : PlacedTile pairedTiles // t.index = false ∧ (t : Set (Fin 2)) = Set.univ},
      Nat.card {t : PlacedTile pairedTiles // t.index = true ∧ (t : Set (Fin 2)) = Set.univ}) =
    (2, 1) := by
  have hc (b : Bool) : Nat.card {t : PlacedTile pairedTiles //
      t.index = b ∧ (t : Set (Fin 2)) = Set.univ} = (pairedTiles b).symmetries.index := by
    have h := Marking.card_fibre (⟨b, (1 : PairPerm)⟩ : PlacedTile pairedTiles)
    rw [PlacedTile.coe_mk_coe, one_smul] at h
    change Nat.card {t : PlacedTile pairedTiles // t.index = b ∧
      (t : Set (Fin 2)) = Set.univ} = _ at h
    exact h
  rw [hc false, hc true]
  change ((⊥ : Subgroup (MulAction.stabilizer PairPerm (Set.univ : Set (Fin 2)))).index,
    (⊤ : Subgroup (MulAction.stabilizer PairPerm (Set.univ : Set (Fin 2)))).index) = (2, 1)
  have htop : MulAction.stabilizer PairPerm (Set.univ : Set (Fin 2)) = ⊤ := by
    ext g
    simp [MulAction.mem_stabilizer_iff]
  rw [Subgroup.index_bot, Subgroup.index_top, htop,
    Nat.card_congr (Subgroup.topEquiv (G := PairPerm)).toEquiv,
    Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

open Readout.Marks in
private def interchange : Equiv.Perm Site := Equiv.swap (Sum.inl false) (Sum.inr ())

open Classical Readout.Marks in
/-- Relabelling the erasure and its rows together still recovers a cross term of size one. -/
theorem reindexed_coherence :
    let P := Readout.patch PlacedTile.index (interchange ⁻¹' erased)
      (fun p ↦ rows p ∘ interchange)
    ∃ h : P.Correctable, h.decode false (Patch.Correctable.erase
      (P.encode (ket false)) (P.encode (ket true))) false true = 1 := by
  dsimp only
  have h := (Readout.correctable_reindex_iff PlacedTile.index erased rows interchange).2
    markedPatch_correctable
  refine ⟨h, ?_⟩
  simpa [ket] using h.recover false (ket false) (ket true) false true

open Classical Readout.Marks in
/-- Erasing the parity address makes distinct logical rows have the same retained symbols. -/
theorem parity_erasure_not_correctable :
    ¬ (Readout.patch PlacedTile.index ({Sum.inl true} : Set Site) rows).Correctable := by
  intro h
  have heq := h.unique (a₁ := (false, false)) (a₂ := (true, false)) (by
    funext j
    rcases j with ⟨b | u, hj⟩
    · cases b
      · rfl
      · exact False.elim (hj rfl)
    · rfl)
  exact Bool.false_ne_true (congrArg Prod.fst heq)

/-- A radius-zero crop of sites can miss a closed rhomb that meets the crop. -/
theorem crop_without_margin :
    ∃ S U : Set ℂ, S ∩ closedBall 0 0 = U ∩ closedBall 0 0 ∧
      Rhombs.patch S 0 ≠ Rhombs.patch U 0 := by
  let S := rhombVertices 0 0 1
  let U : Set ℂ := {0}
  have hS : (0 : ℂ) ∈ S := by simp [S, rhombVertices]
  have ht : gridRhomb 0 0 1 ∈ rhombTiles S :=
    ⟨0, 0, 1, by decide, Set.Subset.rfl, rfl⟩
  let t : rhombTiles S := ⟨_, ht⟩
  refine ⟨S, U, ?_, ?_⟩
  · rw [closedBall_zero, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hS)]
    exact (Set.inter_self U).symm
  · intro he
    have hp : Rhombs.place t ∈ Rhombs.patch S 0 := by
      refine ⟨t, ⟨0, ?_, by simp⟩, rfl⟩
      rw [Rhombs.coe_place]
      exact subset_convexHull ℝ _ hS
    rw [he] at hp
    obtain ⟨u, -, -⟩ := hp
    obtain ⟨z, i, j, -, hs, -⟩ := u.property
    have hz : z = 0 := hs (by simp [rhombVertices])
    have hi : z + dir i = 0 := hs (by simp [rhombVertices])
    exact dir_ne_zero i (by simpa [hz] using hi)

/-- Even a radius-zero Penrose crop has a tile that extends outside the crop. -/
theorem penrose_crop_crosses_boundary (k : ℕ) :
    ∃ p ∈ Rhombs.patch (penroseSide k) 0, ¬ (p : Set ℂ) ⊆ closedBall 0 0 := by
  obtain ⟨t, ht⟩ := Rhombs.covers (penroseSide_rhombTiling k) 0
  refine ⟨Rhombs.place t, ⟨t, ⟨0, ht, by simp⟩, rfl⟩, ?_⟩
  obtain ⟨z, hz⟩ := Rhombs.exists_base (Rhombs.place t)
  rw [hz, closedBall_zero]
  intro h
  have h₀ : z = 0 := h (subset_convexHull ℝ _ (by simp [rhombVertices]))
  have h₁ : z + dir (Rhombs.place t).index.1.1 = 0 :=
    h (subset_convexHull ℝ _ (by simp [rhombVertices]))
  exact dir_ne_zero _ (by simpa [h₀] using h₁)

/-- At actual rim contact, cancellation preserves the tile even though uniformity fails. -/
theorem cancelling_word_at_rim :
    applyWord 5 1 [.a, .aInv] '' (Motion.tangent : Set ℂ) = (Motion.tangent : Set ℂ) ∧
      ¬ Motion.UniformTests 5 1 [.a, .aInv] (Motion.tangent : Set ℂ) := by
  constructor
  · have he : applyWord 5 1 [.a, .aInv] = id := by
      funext z
      change (permA 5 1).symm ((permA 5 1) z) = z
      exact (permA 5 1).symm_apply_apply z
    rw [he, Set.image_id]
  · intro h
    have h₀ : (0 : ℂ) ∈ (Motion.tangent : Set ℂ) := by
      rw [Motion.coe_tangent]
      exact subset_convexHull ℝ _ (by simp [rhombVertices])
    have h₁ : (1 : ℂ) ∈ (Motion.tangent : Set ℂ) := by
      rw [Motion.coe_tangent]
      exact subset_convexHull ℝ _ (by simp [rhombVertices])
    have he := h [] .a [.aInv] rfl
    change (id '' (Motion.tangent : Set ℂ) ⊆ leftDisk 1) ∨
      Disjoint (id '' (Motion.tangent : Set ℂ)) (leftDisk 1) at he
    rw [Set.image_id] at he
    rcases he with hi | ho
    · have hbad : (1 : ℂ) ∈ ({0} : Set ℂ) := by
        rw [← Motion.tangent_inter_leftDisk]
        exact ⟨h₁, hi h₁⟩
      simp at hbad
    · exact Set.disjoint_left.mp ho h₀ (by simp [leftDisk, leftCenter, mem_closedBall])

#print axioms Marking.equiv
#print axioms Marking.card_fibre
#print axioms Marking.card_const
#print axioms Marking.unique_iff
#print axioms Marking.ThreePoint.not_normal
#print axioms Marking.ThreePoint.card_at_index
#print axioms Marking.ThreePoint.card_support
#print axioms Rhombs.interior_nonempty
#print axioms Rhombs.closure_interior
#print axioms Rhombs.corners
#print axioms Rhombs.faces
#print axioms Rhombs.penroseSide_placements
#print axioms Rhombs.finite_patch
#print axioms Rhombs.eventually_observerPenrose_patch
#print axioms Motion.isClosed_image_diskRotation_iff
#print axioms Motion.image_tangent_ne
#print axioms Motion.UniformTests.exists_isometry
#print axioms Motion.UniformTests.image_mem_rhombTiles
#print axioms Motion.UniformTests.image_placement
#print axioms Motion.image_tangent_of_three_le
#print axioms Readout.correctable_iff
#print axioms Readout.correctable_reindex_iff
#print axioms Readout.recover
#print axioms Readout.Marks.markedPatch_correctable
#print axioms Readout.Marks.no_support_recovery
#print axioms Readout.Marks.traceMarks_eq
#print axioms Readout.Marks.no_recovery_traceMarks
#print axioms distinct_fibre_sizes
#print axioms reindexed_coherence
#print axioms parity_erasure_not_correctable
#print axioms crop_without_margin
#print axioms penrose_crop_crosses_boundary
#print axioms cancelling_word_at_rim

end TilingReview

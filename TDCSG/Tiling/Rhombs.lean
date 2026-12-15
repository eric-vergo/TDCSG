/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Combinatorics.Tiling.Tile
public import TDCSG.Walls.PentagridTiling
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Placements of the fivefold rhombs

Translations act on ten prototiles indexed by increasing pairs of directions.
Each closed rhomb detected by the four-corner test indexes one placement. The choice
depends only on the closed set, so equal geometric patches give equal placement patches.
-/

@[expose] public section

noncomputable section

open DiscreteTiling Metric
open scoped ComplexConjugate Pointwise

namespace TDCSG.Tiling.Rhombs

open Five Five.Label

/-- The directions of a unit rhomb, listed in increasing order. -/
abbrev Shape := {d : Fin 5 × Fin 5 // d.1 < d.2}

theorem card_shape : Fintype.card Shape = 10 := by decide

/-- Closed rhombs based at zero, with all stabilizing translations as symmetries. -/
def palette : Protoset (Multiplicative ℂ) ℂ Shape :=
  ⟨fun d ↦ ⟨gridRhomb 0 d.1.1 d.1.2, ⊤⟩⟩

/-- The translation by the base vertex gives precisely the convex hull of the four corners. -/
theorem coe_translate (z : ℂ) (d : Shape) :
    ((⟨d, ⟦Multiplicative.ofAdd z⟧⟩ : PlacedTile palette) : Set ℂ) = gridRhomb z d.1.1 d.1.2 := by
  change z +ᵥ gridRhomb 0 d.1.1 d.1.2 = _
  unfold gridRhomb
  rw [← convexHull_vadd]
  simp [rhombVertices, Set.vadd_set_insert, Set.vadd_set_singleton, vadd_eq_add, add_assoc]

/-- Every placement has a base vertex and the directions given by its index. -/
theorem exists_base (p : PlacedTile palette) :
    ∃ z, (p : Set ℂ) = gridRhomb z p.index.1.1 p.index.1.2 := by
  induction p using PlacedTile.induction_on with
  | h d g => exact ⟨g.toAdd, coe_translate g.toAdd d⟩

theorem isCompact (p : PlacedTile palette) : IsCompact (p : Set ℂ) := by
  obtain ⟨z, hz⟩ := exists_base p
  rw [hz]
  apply Set.Finite.isCompact_convexHull
  simp [rhombVertices]

theorem convex (p : PlacedTile palette) : Convex ℝ (p : Set ℂ) := by
  obtain ⟨z, hz⟩ := exists_base p
  rw [hz]
  exact convex_convexHull _ _

/-- The two directions span the real plane, so the interior cannot be empty. -/
theorem interior_nonempty (p : PlacedTile palette) : (interior (p : Set ℂ)).Nonempty := by
  obtain ⟨z, hz⟩ := exists_base p
  rw [hz]
  let i := p.index.1.1
  let j := p.index.1.2
  have h : LinearIndependent ℝ ![dir i, dir j] := by
    refine linearIndependent_fin2.mpr ⟨dir_ne_zero _, fun a ha ↦ ?_⟩
    apply dir_difference_im_ne_zero p.index.2.ne
    change a • dir j = dir i at ha
    change (dir i * conj (dir j)).im = 0
    rw [← ha, smul_mul_assoc, Complex.mul_conj]
    simp
  let A := affineSpan ℝ (rhombVertices z i j)
  have hz : z ∈ A := mem_affineSpan ℝ (by simp [rhombVertices])
  have hi : z + dir i ∈ A := mem_affineSpan ℝ (by simp [rhombVertices])
  have hj : z + dir j ∈ A := mem_affineSpan ℝ (by simp [rhombVertices])
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨z, hz⟩).mp
  apply top_unique
  rw [← h.span_eq_top_of_card_eq_finrank (by simp [Complex.finrank_real_complex])]
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  fin_cases k
  · simpa using AffineSubspace.vsub_mem_direction hi hz
  · simpa using AffineSubspace.vsub_mem_direction hj hz

theorem closure_interior (p : PlacedTile palette) :
    closure (interior (p : Set ℂ)) = (p : Set ℂ) := by
  rw [(convex p).closure_interior_eq_closure_of_nonempty_interior (interior_nonempty p),
    (isCompact p).isClosed.closure_eq]

variable {S U : Set ℂ}

theorem exists_placement (t : rhombTiles S) :
    ∃ p : PlacedTile palette, (p : Set ℂ) = t.val := by
  obtain ⟨z, i, j, hij, -, ht⟩ := t.property
  rw [ht]
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨_, coe_translate z ⟨(i, j), h⟩⟩
  · have he : gridRhomb z j i = gridRhomb z i j := by
      unfold gridRhomb rhombVertices
      rw [add_right_comm z (dir j) (dir i), Set.insert_comm (z + dir j)]
    exact ⟨_, (coe_translate z ⟨(j, i), h⟩).trans he⟩

/-- Choose one placement for each detected closed set, independently of its witnesses. -/
def place (t : rhombTiles S) : PlacedTile palette :=
  (exists_placement t).choose

@[simp] theorem coe_place (t : rhombTiles S) : (place t : Set ℂ) = t.val :=
  (exists_placement t).choose_spec

/-- Changing the supplying point set preserves the placement of any shared rhomb. -/
theorem place_eq_iff (t : rhombTiles S) (u : rhombTiles U) :
    place t = place u ↔ t.val = u.val := by
  constructor
  · intro he
    rw [← coe_place t, ← coe_place u, he]
  · rcases t with ⟨T, ht⟩
    rcases u with ⟨V, hv⟩
    change T = V → _
    rintro rfl
    rfl

theorem carrier_injective :
    Function.Injective (fun t : rhombTiles S ↦ (place t : Set ℂ)) := by
  intro t u h
  exact Subtype.ext (by simpa only [coe_place] using h)

theorem place_injective : Function.Injective (place (S := S)) :=
  fun t u h ↦ Subtype.ext ((place_eq_iff t u).mp h)

theorem range_carrier (S : Set ℂ) :
    Set.range (fun t : rhombTiles S ↦ (place t : Set ℂ)) = rhombTiles S := by
  simp only [coe_place, Subtype.range_val]

theorem covers (h : RhombTiling S) (y : ℂ) : ∃ t : rhombTiles S, y ∈ place t := by
  obtain ⟨T, ht, hy⟩ := h.covers y
  refine ⟨⟨T, ht⟩, ?_⟩
  rw [← PlacedTile.mem_coe, coe_place]
  exact hy

/-- The supplied sites on each closed placement are exactly its four corners. -/
theorem corners (h : RhombTiling S) (t : rhombTiles S) :
    ∃ (z : ℂ) (i j : Fin 5), i ≠ j ∧ (place t : Set ℂ) = gridRhomb z i j ∧
      S ∩ (place t : Set ℂ) = rhombVertices z i j := by
  obtain ⟨z, i, j, hij, hs, ht⟩ := t.property
  rw [coe_place, ht]
  exact ⟨z, i, j, hij, rfl, h.corners z i j hij hs⟩

/-- The interior of a placed rhomb misses even the boundary of every other one. -/
theorem disjoint (h : RhombTiling S) :
    Pairwise fun t u : rhombTiles S ↦ Disjoint (interior (place t : Set ℂ)) (place u : Set ℂ) := by
  intro t u hne
  rw [coe_place, coe_place]
  exact h.disjoint _ t.property _ u.property (Subtype.val_injective.ne hne)

/-- Distinct placements meet in the empty set, a vertex, or a whole unit edge. -/
theorem faces (h : RhombTiling S) {t u : rhombTiles S} (hne : t ≠ u) :
    (place t : Set ℂ) ∩ (place u : Set ℂ) = ∅ ∨
      (∃ y ∈ S, (place t : Set ℂ) ∩ (place u : Set ℂ) = {y}) ∨
      ∃ (y : ℂ) (i : Fin 5), y ∈ S ∧ y + dir i ∈ S ∧
        (place t : Set ℂ) ∩ (place u : Set ℂ) = segment ℝ y (y + dir i) := by
  rw [coe_place, coe_place]
  exact h.faces _ t.property _ u.property (Subtype.val_injective.ne hne)

theorem finite_meeting (h : RhombTiling S) (R : ℝ) :
    {t : rhombTiles S | ((place t : Set ℂ) ∩ closedBall 0 R).Nonempty}.Finite := by
  refine ((h.finite R).preimage (f := Subtype.val (p := (· ∈ rhombTiles S)))
    Subtype.val_injective.injOn).subset ?_
  intro t ht
  simp only [Set.mem_ofPred_eq, coe_place] at ht
  exact ⟨t.property, ht⟩

theorem locallyFinite (h : RhombTiling S) :
    LocallyFinite (fun t : rhombTiles S ↦ (place t : Set ℂ)) := by
  intro x
  exact ⟨_, closedBall_mem_nhds_of_mem (by simp [mem_ball]), finite_meeting h (‖x‖ + 1)⟩

/-- Both one-sided Penrose limits give locally finite coverings with disjoint interiors. -/
theorem penroseSide_placements (k : ℕ) :
    (∀ y : ℂ, ∃ t : rhombTiles (penroseSide k), y ∈ place t) ∧
    LocallyFinite (fun t : rhombTiles (penroseSide k) ↦ (place t : Set ℂ)) ∧
    Pairwise fun t u : rhombTiles (penroseSide k) ↦
      Disjoint (interior (place t : Set ℂ)) (place u : Set ℂ) := by
  have h := penroseSide_rhombTiling k
  exact ⟨covers h, locallyFinite h, disjoint h⟩

/-- All placements meeting a closed ball, including those crossing its boundary. -/
def patch (S : Set ℂ) (R : ℝ) : Set (PlacedTile palette) :=
  place '' {t : rhombTiles S | ((place t : Set ℂ) ∩ closedBall 0 R).Nonempty}

theorem finite_patch (h : RhombTiling S) (R : ℝ) : (patch S R).Finite :=
  (finite_meeting h R).image place

theorem patch_eq_of_meeting_eq {R : ℝ}
    (he : {T ∈ rhombTiles S | (T ∩ closedBall 0 R).Nonempty} =
      {T ∈ rhombTiles U | (T ∩ closedBall 0 R).Nonempty}) :
    patch S R = patch U R := by
  have hs {A B : Set ℂ} (h : {T ∈ rhombTiles A | (T ∩ closedBall 0 R).Nonempty} =
      {T ∈ rhombTiles B | (T ∩ closedBall 0 R).Nonempty}) : patch A R ⊆ patch B R := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_ofPred_eq, coe_place] at ht
    have hu := ((Set.ext_iff.mp h t.val).mp ⟨t.property, ht⟩).1
    refine ⟨⟨t.val, hu⟩, ?_, (place_eq_iff _ _).mpr rfl⟩
    simpa only [Set.mem_ofPred_eq, coe_place] using ht
  exact Set.Subset.antisymm (hs he) (hs he.symm)

/-- Agreement of sites up to a four-unit margin suffices for agreement of placements. -/
theorem patch_eq_of_inter_eq {R : ℝ}
    (he : S ∩ closedBall 0 (R + 4) = U ∩ closedBall 0 (R + 4)) :
    patch S R = patch U R :=
  patch_eq_of_meeting_eq (rhombTiles_meeting_eq he)

open Exterior Filter in
/-- Four observations eventually recover the entire finite patch of the one-sided tiling. -/
theorem eventually_observerPenrose_patch (R : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℝ, 0 < r →
      patch (observerPenrose r k) R = patch (penroseSide k) R := by
  filter_upwards [eventually_observerPenrose_tiles R] with k hk r hr
  exact patch_eq_of_meeting_eq (hk r hr).2

end TDCSG.Tiling.Rhombs

end

end

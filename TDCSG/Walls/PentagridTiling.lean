/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PentagridCoverage
public import TDCSG.Walls.PentagridFaces
public import TDCSG.Walls.ObserverGeneric

/-!
# Rhomb tilings recovered by the four-corner test

The local tiling conditions transfer from generic four-window models
to the alternating one-sided limits.
-/

@[expose] public section

open Filter Metric

namespace TDCSG.Five.Label

/-- All closed unit rhombs detected by their four vertices in S. -/
def rhombTiles (S : Set ℂ) : Set (Set ℂ) :=
  {T | ∃ (z : ℂ) (i j : Fin 5), i ≠ j ∧ rhombVertices z i j ⊆ S ∧ T = gridRhomb z i j}

/-- A locally finite covering by the detected rhombs, meeting only on their
boundaries, with precisely the given point set as vertices. -/
structure RhombTiling (S : Set ℂ) : Prop where
  covers : ∀ y : ℂ, ∃ T ∈ rhombTiles S, y ∈ T
  corners : ∀ (z : ℂ) (i j : Fin 5), i ≠ j → rhombVertices z i j ⊆ S →
    S ∩ gridRhomb z i j = rhombVertices z i j
  disjoint : ∀ T ∈ rhombTiles S, ∀ U ∈ rhombTiles S, T ≠ U → Disjoint (interior T) U
  faces : ∀ T ∈ rhombTiles S, ∀ U ∈ rhombTiles S, T ≠ U →
    T ∩ U = ∅ ∨ (∃ y ∈ S, T ∩ U = {y}) ∨
      ∃ (y : ℂ) (i : Fin 5), y ∈ S ∧ y + dir i ∈ S ∧ T ∩ U = segment ℝ y (y + dir i)
  finite : ∀ R : ℝ, {T ∈ rhombTiles S | (T ∩ closedBall 0 R).Nonempty}.Finite

/-- Every point of S is a corner of a detected tile. -/
theorem RhombTiling.vertices {S : Set ℂ} (h : RhombTiling S) {y : ℂ} (hy : y ∈ S) :
    ∃ (z : ℂ) (i j : Fin 5), i ≠ j ∧ rhombVertices z i j ⊆ S ∧ y ∈ rhombVertices z i j := by
  obtain ⟨_, ⟨z, i, j, hij, hs, rfl⟩, ht⟩ := h.covers y
  exact ⟨z, i, j, hij, hs, by rw [← h.corners z i j hij hs]; exact ⟨hy, ht⟩⟩

theorem gridRhomb_subset_closedBall (z : ℂ) (i j : Fin 5) :
    gridRhomb z i j ⊆ closedBall z 2 := by
  apply convexHull_min _ (convex_closedBall z 2)
  intro y hy
  rw [mem_closedBall, dist_eq_norm]
  simp only [rhombVertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · simp
  · simp [norm_dir]
  · simp [norm_dir]
  · rw [add_assoc, add_sub_cancel_left]
    simpa [norm_dir, one_add_one_eq_two] using norm_add_le (dir i) (dir j)

theorem gridRhomb_subset_of_meets {z : ℂ} {i j : Fin 5} {R : ℝ}
    (h : (gridRhomb z i j ∩ closedBall 0 R).Nonempty) :
    gridRhomb z i j ⊆ closedBall 0 (R + 4) := by
  obtain ⟨y, hy, hr⟩ := h
  intro w hw
  have h₁ := mem_closedBall.mp (gridRhomb_subset_closedBall _ _ _ hy)
  have h₂ := mem_closedBall.mp (gridRhomb_subset_closedBall _ _ _ hw)
  rw [mem_closedBall] at hr ⊢
  linarith [dist_triangle w z y, dist_triangle w y 0, dist_comm y z]

theorem GenericShift.finite_penroseWindow {u : ℂ} (hu : GenericShift u) (R : ℝ) :
    (penroseWindow u ∩ closedBall 0 R).Finite := by
  let W (n : ℤ) := {a : Label | weight a = n ∧ ‖proj a‖ ≤ R ∧ ‖internal a‖ ≤ 5 + ‖u‖}
  have hs : (⋃ n ∈ Set.Icc (1 : ℤ) 4, W n).Finite :=
    (Set.finite_Icc _ _).biUnion fun n _ ↦ finite_window n _ _
  refine (hs.image proj).subset ?_
  rintro z ⟨hz, hr⟩
  rw [hu.penroseWindow_eq_pentagrid] at hz
  obtain ⟨a, rfl, x, hx⟩ := hz
  obtain ⟨hl, hh⟩ := hu.gridClosed_weight hx.closed
  obtain ⟨t, ht, -, he⟩ := (exists_gridCell_iff u a).mp ⟨x, hx⟩
  have hb : ‖realInternal t‖ ≤ 5 := by
    unfold realInternal
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 5, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, norm_pow, norm_dir, one_pow, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (ht i).1]
        exact (ht i).2.le
      _ = 5 := by simp
  refine ⟨a, Set.mem_iUnion₂.mpr ⟨weight a, ⟨by omega, by omega⟩, rfl,
    by simpa [mem_closedBall] using hr, ?_⟩, rfl⟩
  have h := norm_sub_le (realInternal t) u
  rw [he, add_sub_cancel_right] at h
  rw [he] at hb
  exact h.trans (add_le_add_left hb _)

private theorem finite_detected {S : Set ℂ} (hs : ∀ R : ℝ, (S ∩ closedBall 0 R).Finite)
    (R : ℝ) : {T ∈ rhombTiles S | (T ∩ closedBall 0 R).Nonempty}.Finite := by
  have ht := (hs (R + 4)).prod (Set.finite_univ (α := Fin 5 × Fin 5))
  refine (ht.image (fun p ↦ gridRhomb p.1 p.2.1 p.2.2)).subset ?_
  rintro _ ⟨⟨z, i, j, hij, hz, rfl⟩, hm⟩
  have hv : z ∈ rhombVertices z i j := by simp [rhombVertices]
  exact ⟨(z, i, j), ⟨⟨hz hv, gridRhomb_subset_of_meets hm (subset_convexHull ℝ _ hv)⟩,
    Set.mem_univ _⟩, rfl⟩

/-- For a generic displacement the corner test yields a locally finite tiling. -/
theorem GenericShift.rhombTiling {u : ℂ} (hu : GenericShift u) :
    RhombTiling (penroseWindow u) := by
  refine ⟨?_, fun _ _ _ hij hz ↦ hu.inter_gridRhomb hij hz, ?_, ?_,
    finite_detected hu.finite_penroseWindow⟩
  · intro y
    obtain ⟨x, hx, hy⟩ := exists_gridCrossing_dualCell u y
    obtain ⟨a, i, j, hij, -, he, hv⟩ := hx.exists_gridRhomb hu
    exact ⟨_, ⟨_, i, j, hij, hv, he⟩, hy⟩
  · rintro _ ⟨z, i, j, hij, hz, rfl⟩ _ ⟨w, m, n, hmn, hw, rfl⟩ hne
    obtain ⟨x, -, hx⟩ := hu.exists_crossing_of_vertices hij hz
    obtain ⟨y, -, hy⟩ := hu.exists_crossing_of_vertices hmn hw
    rw [← hx, ← hy] at hne ⊢
    exact disjoint_interior_dualCell_left (fun he ↦ hne (congrArg (dualCell u) he))
  · rintro _ ⟨z, i, j, hij, hz, rfl⟩ _ ⟨w, m, n, hmn, hw, rfl⟩ hne
    obtain ⟨x, -, hx⟩ := hu.exists_crossing_of_vertices hij hz
    obtain ⟨y, -, hy⟩ := hu.exists_crossing_of_vertices hmn hw
    rw [← hx, ← hy] at hne ⊢
    exact dualCell_inter_cases_of_subset (fun he ↦ hne (congrArg (dualCell u) he))
      (fun _ h ↦ hu.proj_mem_penroseWindow h)

/-- Matching on a ball enlarged by four determines every closed tile
that intersects the original ball. -/
theorem rhombTiles_meeting_eq {S U : Set ℂ} {R : ℝ}
    (he : S ∩ closedBall 0 (R + 4) = U ∩ closedBall 0 (R + 4)) :
    {T ∈ rhombTiles S | (T ∩ closedBall 0 R).Nonempty} =
      {T ∈ rhombTiles U | (T ∩ closedBall 0 R).Nonempty} := by
  have hm {A B : Set ℂ} (h : A ∩ closedBall 0 (R + 4) = B ∩ closedBall 0 (R + 4)) :
      {T ∈ rhombTiles A | (T ∩ closedBall 0 R).Nonempty} ⊆
        {T ∈ rhombTiles B | (T ∩ closedBall 0 R).Nonempty} := by
    rintro _ ⟨⟨z, i, j, hij, hs, rfl⟩, ht⟩
    refine ⟨⟨z, i, j, hij, fun y hy ↦ ?_, rfl⟩, ht⟩
    exact ((Set.ext_iff.mp h y).mp ⟨hs hy, gridRhomb_subset_of_meets ht
      (subset_convexHull ℝ _ hy)⟩).1
  exact Set.Subset.antisymm (hm he) (hm he.symm)

/-- A bounded patch of a one-sided limit agrees exactly with some generic model. -/
theorem exists_generic_penroseSide (k : ℕ) (R : ℝ) :
    ∃ u : ℂ, GenericShift u ∧
      penroseSide k ∩ closedBall 0 R = penroseWindow u ∩ closedBall 0 R := by
  obtain ⟨N, hn⟩ := eventually_atTop.mp ((Exterior.eventually_observerPenrose_generic R).and
    (Exterior.eventually_observerPenrose_eq_side R))
  obtain ⟨hg, hs⟩ := hn (k + 2 * N) (by omega)
  obtain ⟨u, hu, he⟩ := hg 1 zero_lt_one
  have hp : penroseSide (k + 2 * N) = penroseSide k := by
    simp only [penroseSide, pow_add, pow_mul, even_two.neg_one_pow, one_pow, mul_one]
  refine ⟨u, hu, ?_⟩
  rw [← hp, ← hs 1 zero_lt_one, he]

private theorem meets_ball (T : Set ℂ) (y : ℂ) (hy : y ∈ T) :
    (T ∩ closedBall 0 ‖y‖).Nonempty := ⟨y, hy, by simp [mem_closedBall]⟩

private theorem two_tiles (k : ℕ) {T U : Set ℂ} (ht : T ∈ rhombTiles (penroseSide k))
    (hu : U ∈ rhombTiles (penroseSide k)) :
    ∃ u : ℂ, GenericShift u ∧ T ∈ rhombTiles (penroseWindow u) ∧
      U ∈ rhombTiles (penroseWindow u) ∧ (∀ z ∈ T, z ∈ penroseWindow u → z ∈ penroseSide k) := by
  have h {V : Set ℂ} (hv : V ∈ rhombTiles (penroseSide k)) : V.Nonempty := by
    obtain ⟨z, i, j, -, -, rfl⟩ := hv
    exact ⟨z, subset_convexHull ℝ (rhombVertices z i j) (by simp [rhombVertices])⟩
  obtain ⟨x, hx⟩ := h ht
  obtain ⟨y, hy⟩ := h hu
  let R := max ‖x‖ ‖y‖
  obtain ⟨u, hg, he⟩ := exists_generic_penroseSide k (R + 4)
  have ht' : (T ∩ closedBall 0 R).Nonempty := ⟨x, hx, by simp [mem_closedBall, R]⟩
  have hu' : (U ∩ closedBall 0 R).Nonempty := ⟨y, hy, by simp [mem_closedBall, R]⟩
  have he' := Set.ext_iff.mp (rhombTiles_meeting_eq he)
  refine ⟨u, hg, ((he' T).mp ⟨ht, ht'⟩).1, ((he' U).mp ⟨hu, hu'⟩).1, ?_⟩
  obtain ⟨_, _, _, -, -, rfl⟩ := ht
  exact fun z hz hp ↦ ((Set.ext_iff.mp he z).mpr ⟨hp, gridRhomb_subset_of_meets ht' hz⟩).1

/-- The two one-sided limits each tile the plane by the four-corner rule. -/
theorem penroseSide_rhombTiling (k : ℕ) : RhombTiling (penroseSide k) := by
  constructor
  · intro y
    obtain ⟨u, hu, he⟩ := exists_generic_penroseSide k (‖y‖ + 4)
    obtain ⟨T, ht, hy⟩ := hu.rhombTiling.covers y
    exact ⟨T, ((Set.ext_iff.mp (rhombTiles_meeting_eq he) T).mpr
      ⟨ht, meets_ball _ y hy⟩).1, hy⟩
  · intro z i j hij hz
    have ht : (gridRhomb z i j ∩ closedBall 0 ‖z‖).Nonempty :=
      meets_ball _ z (subset_convexHull ℝ (rhombVertices z i j) (by simp [rhombVertices]))
    have hb := gridRhomb_subset_of_meets ht
    obtain ⟨u, hu, he⟩ := exists_generic_penroseSide k (‖z‖ + 4)
    have he' : penroseSide k ∩ gridRhomb z i j = penroseWindow u ∩ gridRhomb z i j := by
      ext y
      rw [Set.mem_inter_iff, Set.mem_inter_iff]
      exact and_congr_left fun hy ↦ ⟨fun h ↦ ((Set.ext_iff.mp he y).mp ⟨h, hb hy⟩).1,
        fun h ↦ ((Set.ext_iff.mp he y).mpr ⟨h, hb hy⟩).1⟩
    rw [he']
    exact hu.inter_gridRhomb hij fun y hy ↦
      ((Set.ext_iff.mp he y).mp ⟨hz hy, hb (subset_convexHull ℝ _ hy)⟩).1
  · intro T ht U hu hne
    obtain ⟨u, hg, ht', hu', -⟩ := two_tiles k ht hu
    exact hg.rhombTiling.disjoint T ht' U hu' hne
  · intro T ht U hu hne
    obtain ⟨u, hg, ht', hu', hs⟩ := two_tiles k ht hu
    rcases hg.rhombTiling.faces T ht' U hu' hne with h | ⟨y, hy, h⟩ | ⟨y, i, hy, hi, h⟩
    · exact .inl h
    · have hm : y ∈ T ∩ U := by rw [h]; exact Set.mem_singleton y
      exact .inr (.inl ⟨y, hs y hm.1 hy, h⟩)
    · have hm : y ∈ T ∩ U := by rw [h]; exact left_mem_segment _ _ _
      have hm' : y + dir i ∈ T ∩ U := by rw [h]; exact right_mem_segment _ _ _
      exact .inr (.inr ⟨y, i, hs _ hm.1 hy, hs _ hm'.1 hi, h⟩)
  · intro R
    obtain ⟨u, hu, he⟩ := exists_generic_penroseSide k (R + 4)
    rw [rhombTiles_meeting_eq he]
    exact hu.rhombTiling.finite R

end TDCSG.Five.Label

namespace TDCSG.Exterior

open TDCSG.Five.Label

/-- Four finite observations eventually recover exactly the tiles meeting
a fixed ball, including tiles crossing its boundary. -/
theorem eventually_observerPenrose_tiles (R : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℝ, 0 < r → RhombTiling (penroseSide k) ∧
      {T ∈ rhombTiles (observerPenrose r k) | (T ∩ closedBall 0 R).Nonempty} =
        {T ∈ rhombTiles (penroseSide k) | (T ∩ closedBall 0 R).Nonempty} := by
  filter_upwards [eventually_observerPenrose_eq_side (R + 4)] with k hk r hr
  exact ⟨penroseSide_rhombTiling k, rhombTiles_meeting_eq (hk r hr)⟩

end TDCSG.Exterior

end

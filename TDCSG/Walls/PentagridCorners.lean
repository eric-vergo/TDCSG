/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PentagridRhomb

/-!
# Detecting crossing rhombs by their four corners

A generic Penrose point set determines the rhombs by a finite test.
No other Penrose point can lie in one of the closed rhombs.
-/

@[expose] public section

open Complex
open scoped ComplexConjugate

namespace TDCSG.Five.Label

theorem GridCell.closed {u x : ℂ} {a : Label} (h : GridCell u x a) : GridClosed u x a :=
  fun i ↦ ⟨(h i).1.le, (h i).2.le⟩

/-- The supporting plane of every dual point is below the potential. -/
theorem dualCell_support {u x y : ℂ} (hy : y ∈ dualCell u x) (z : ℂ) :
    ((z - x) * conj y).re ≤ gridPotential u z - gridPotential u x := by
  have hl : IsLinearMap ℝ (fun w : ℂ ↦ ((z - x) * conj w).re) := by
    constructor
    · intro a b
      rw [map_add, mul_add, add_re]
    · intro c a
      rw [real_smul, map_mul, conj_ofReal, mul_left_comm, mul_re, ofReal_re, ofReal_im,
        zero_mul, sub_zero, smul_eq_mul]
  refine convexHull_min ?_ (convex_halfSpace_le hl _) hy
  rintro _ ⟨a, ha, rfl⟩
  exact (ha.support z).1

/-- Every Penrose point lying in a dual cell is one of its generating labels. -/
theorem GenericShift.exists_incident {u x y : ℂ} (hu : GenericShift u)
    (hy : y ∈ penroseWindow u) (hx : y ∈ dualCell u x) :
    ∃ a : Label, GridClosed u x a ∧ proj a = y := by
  rw [hu.penroseWindow_eq_pentagrid] at hy
  obtain ⟨a, rfl, t, ha⟩ := hy
  have he := dualCell_support hx t
  rw [← neg_sub x t, neg_mul, neg_re] at he
  have hs := ha.closed.support x
  exact ⟨a, hs.2.mp (hs.1.antisymm (by linarith)), rfl⟩

private theorem weight_congr {a b : Label} (hp : proj a = proj b) :
    (5 : ℤ) ∣ weight a - weight b := by
  let d := a - b
  have hz : proj (fun _ ↦ 1 : Label) = 0 := by
    simp only [proj_apply, Int.cast_one, one_mul, dir]
    rw [Fin.sum_univ_eq_sum_range, isPrimitiveRoot_zeta.geom_sum_eq_zero (by decide)]
  have he : (5 : ℤ) • d = weight d • (fun _ ↦ 1 : Label) := by
    apply eq_of_weight_proj
    · rw [map_zsmul, map_zsmul, weight_apply (fun _ ↦ 1 : Label)]
      simp [mul_comm]
    · have hd : proj d = 0 := by rw [show d = a - b by rfl, map_sub, hp, sub_self]
      rw [map_zsmul, map_zsmul, hd, hz, smul_zero, smul_zero]
  have h := congrFun he 0
  simp only [Pi.smul_apply, zsmul_eq_mul, mul_one] at h
  exact ⟨d 0, by rw [← map_sub]; exact h.symm⟩

/-- Two neighbouring projected cells lift to neighbouring lattice labels. -/
theorem GenericShift.edge_lift {u x y : ℂ} (hu : GenericShift u) {a b : Label}
    (ha : GridCell u x a) (hb : GridCell u y b) {i : Fin 5} (hp : proj b = proj a + dir i) :
    b = a + basis i := by
  have he : proj b = proj (a + basis i) := by rw [hp, map_add, proj_basis]
  have h := weight_congr he
  have h₁ := hu.gridClosed_weight ha.closed
  have h₂ := hu.gridClosed_weight hb.closed
  apply eq_of_weight_proj _ he
  rw [map_add, weight_basis] at h ⊢
  omega

private theorem interpolate {u x y : ℂ} {i : Fin 5} {t : ℝ}
    (hx : gridHeight u x i ≤ t) (hy : t ≤ gridHeight u y i) :
    ∃ w : ℂ, gridHeight u w i = t ∧
      ∀ j, gridHeight u w j ∈ Set.uIcc (gridHeight u x j) (gridHeight u y j) := by
  let f (s : ℝ) := (1 - s) • x + s • y
  have hc : Continuous (fun s ↦ gridHeight u (f s) i) := by unfold gridHeight f; fun_prop
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hc.continuousOn
    (show t ∈ Set.Icc _ _ from ⟨by simpa [f] using hx, by simpa [f] using hy⟩)
  refine ⟨f s, he, fun j ↦ ?_⟩
  have h : gridHeight u (f s) j =
      (1 - s) • gridHeight u x j + s • gridHeight u y j := by
    unfold gridHeight f
    rw [add_mul, add_re, smul_mul_assoc, smul_mul_assoc, smul_re, smul_re]
    simp only [smul_eq_mul]
    ring
  rw [h]
  exact convex_uIcc _ _ Set.left_mem_uIcc Set.right_mem_uIcc
    (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)

private theorem edge_line {u x y : ℂ} {a : Label} {i : Fin 5}
    (hx : GridCell u x a) (hy : GridCell u y (a + basis i)) :
    ∃ w : ℂ, gridHeight u w i = a i ∧
      ∀ j, j ≠ i → gridHeight u w j ∈ Set.Ioo ((a j : ℝ) - 1) (a j) := by
  have hl : (a i : ℝ) < gridHeight u y i := by
    simpa [basis_apply] using (hy i).1
  obtain ⟨w, hw, hs⟩ := interpolate (hx i).2.le hl.le
  refine ⟨w, hw, fun j hj ↦ Set.ordConnected_Ioo.uIcc_subset (hx j) ?_ (hs j)⟩
  simpa [basis_apply, hj, Set.mem_Ioo] using hy j

/-- A square of neighbouring open-cell labels forces a simultaneous crossing
of the two corresponding grid lines, with the prescribed lower label. -/
theorem crossing_of_square {u x y v w : ℂ} {a : Label} {i j : Fin 5} (hij : i ≠ j)
    (hx : GridCell u x a) (hy : GridCell u y (a + basis i))
    (hv : GridCell u v (a + basis j)) (hw : GridCell u w (a + basis j + basis i)) :
    ∃ t : ℂ, gridHeight u t i = a i ∧ gridHeight u t j = a j ∧
      (fun k ↦ ⌈gridHeight u t k⌉) = a := by
  obtain ⟨p, hp, hp'⟩ := edge_line hx hy
  obtain ⟨q, hq, hq'⟩ := edge_line hv hw
  have hl : (a j : ℝ) < gridHeight u q j := by
    simpa [basis_apply] using (hq' j hij.symm).1
  obtain ⟨t, ht, ht'⟩ := interpolate (hp' j hij.symm).2.le hl.le
  have hi : gridHeight u t i = a i := by
    simpa [hp, hq, basis_apply, hij, Set.uIcc_self] using ht' i
  refine ⟨t, hi, ht, ?_⟩
  funext k
  by_cases hki : k = i
  · subst k; rw [hi, Int.ceil_intCast]
  by_cases hkj : k = j
  · subst k; rw [ht, Int.ceil_intCast]
  have hu : gridHeight u q k ∈ Set.Ioo ((a k : ℝ) - 1) (a k) := by
    simpa [basis_apply, hkj] using hq' k hki
  have hh := Set.ordConnected_Ioo.uIcc_subset (hp' k hki) hu (ht' k)
  exact Int.ceil_eq_iff.mpr ⟨hh.1, hh.2.le⟩

/-- The four-corner test detects precisely the vertex sets of crossing dual cells. -/
theorem GenericShift.rhombVertices_iff {u z : ℂ} (hu : GenericShift u)
    {i j : Fin 5} (hij : i ≠ j) :
    rhombVertices z i j ⊆ penroseWindow u ↔
      ∃ x : ℂ, GridCrossing u x ∧
        {w | ∃ a : Label, GridClosed u x a ∧ proj a = w} = rhombVertices z i j := by
  constructor
  · intro hz
    rw [hu.penroseWindow_eq_pentagrid] at hz
    obtain ⟨a, rfl, x, hx⟩ := hz (show z ∈ rhombVertices z i j by simp [rhombVertices])
    obtain ⟨b, hb, y, hy⟩ := hz
      (show proj a + dir i ∈ rhombVertices (proj a) i j by simp [rhombVertices])
    obtain ⟨c, hc, v, hv⟩ := hz
      (show proj a + dir j ∈ rhombVertices (proj a) i j by simp [rhombVertices])
    obtain ⟨d, hd, w, hw⟩ := hz
      (show proj a + dir i + dir j ∈ rhombVertices (proj a) i j by simp [rhombVertices])
    have hd' : proj d = proj c + dir i := by rw [hd, hc, add_right_comm]
    obtain rfl := hu.edge_lift hv hw hd'
    obtain rfl := hu.edge_lift hx hy hb
    obtain rfl := hu.edge_lift hx hv hc
    obtain ⟨t, hi, hj, he⟩ := crossing_of_square hij hx hy hv hw
    refine ⟨t, ⟨i, j, hij, ⟨_, hi⟩, ⟨_, hj⟩⟩, ?_⟩
    have h := (hu.crossing_vertices hij ⟨_, hi⟩ ⟨_, hj⟩).2
    rwa [he] at h
  · rintro ⟨x, -, he⟩
    rw [← he]
    rintro _ ⟨a, ha, rfl⟩
    exact hu.proj_mem_penroseWindow ha

/-- Every unit rhomb whose four corners occur in the generic point set
is the dual of a grid crossing. -/
theorem GenericShift.exists_crossing_of_vertices {u z : ℂ} (hu : GenericShift u)
    {i j : Fin 5} (hij : i ≠ j) (hz : rhombVertices z i j ⊆ penroseWindow u) :
    ∃ x : ℂ, GridCrossing u x ∧ dualCell u x = gridRhomb z i j := by
  obtain ⟨x, hx, he⟩ := (hu.rhombVertices_iff hij).mp hz
  exact ⟨x, hx, by rw [dualCell, he, gridRhomb]⟩

/-- A recovered closed rhomb meets the point set in exactly its four vertices. -/
theorem GenericShift.inter_gridRhomb {u z : ℂ} (hu : GenericShift u) {i j : Fin 5}
    (hij : i ≠ j) (hz : rhombVertices z i j ⊆ penroseWindow u) :
    penroseWindow u ∩ gridRhomb z i j = rhombVertices z i j := by
  obtain ⟨x, -, he⟩ := (hu.rhombVertices_iff hij).mp hz
  have hd : dualCell u x = gridRhomb z i j := by rw [dualCell, he, gridRhomb]
  refine Set.Subset.antisymm ?_ (Set.subset_inter hz (subset_convexHull ℝ _))
  rw [← he, ← hd]
  exact fun _ h ↦ hu.exists_incident h.1 h.2

end TDCSG.Five.Label

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PentagridWindow
public import TDCSG.Walls.PentagridPotential

/-!
# Rhombs dual to grid crossings

The four closed-strip labels at a generic crossing project to four
Penrose vertices. The convex hulls at distinct points have disjoint interiors.
-/

@[expose] public section

open Complex Filter Topology
open scoped ComplexConjugate

namespace TDCSG.Five.Label

/-- The four corners obtained by adjoining either or both unit directions. -/
noncomputable def rhombVertices (z : ℂ) (i j : Fin 5) : Set ℂ :=
  {z, z + dir i, z + dir j, z + dir i + dir j}

/-- The closed unit rhomb with base vertex z and directions i and j. -/
noncomputable def gridRhomb (z : ℂ) (i j : Fin 5) : Set ℂ :=
  convexHull ℝ (rhombVertices z i j)

private theorem GridClosed.add_basis {u x : ℂ} {a : Label} (ha : GridClosed u x a)
    {i : Fin 5} (hi : gridHeight u x i = a i) : GridClosed u x (a + basis i) := by
  intro j
  by_cases h : j = i
  · subst j
    simp [Pi.add_apply, basis_apply, hi]
  · simpa [Pi.add_apply, basis_apply, h] using ha j

private theorem ceil_options {t : ℝ} {n : ℤ} (hl : (n : ℝ) - 1 ≤ t) (hu : t ≤ n) :
    n = ⌈t⌉ ∨ n = ⌈t⌉ + 1 ∧ t = (⌈t⌉ : ℤ) := by
  have h := Int.ceil_le.mpr hu
  have h' : n - 1 ≤ ⌈t⌉ := by exact_mod_cast hl.trans (Int.le_ceil t)
  rcases h.eq_or_lt with h | h
  · exact Or.inl h.symm
  · have he : n = ⌈t⌉ + 1 := by omega
    rw [he, Int.cast_add, Int.cast_one] at hl
    exact Or.inr ⟨he, le_antisymm (Int.le_ceil t) (by linarith)⟩

/-- At a generic crossing, exactly four projected labels satisfy the closed strips. -/
theorem GenericShift.crossing_vertices {u x : ℂ} (hu : GenericShift u) {i j : Fin 5}
    (hij : i ≠ j) (hi : ∃ m : ℤ, gridHeight u x i = m) (hj : ∃ n : ℤ, gridHeight u x j = n) :
    let a : Label := fun k ↦ ⌈gridHeight u x k⌉
    GridClosed u x a ∧
      {z | ∃ b : Label, GridClosed u x b ∧ proj b = z} = rhombVertices (proj a) i j := by
  intro a
  have ha : GridClosed u x a := gridClosed_ceil u x
  have he {k : Fin 5} (h : ∃ n : ℤ, gridHeight u x k = n) : gridHeight u x k = a k := by
    obtain ⟨n, hn⟩ := h
    simp [a, hn]
  refine ⟨ha, ?_⟩
  ext z
  simp only [rhombVertices, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, hb, rfl⟩
    have ho (k : Fin 5) : b k = a k ∨ b k = a k + 1 ∧ gridHeight u x k = a k :=
      ceil_options (hb k).1 (hb k).2
    have ht (k : Fin 5) (hki : k ≠ i) (hkj : k ≠ j) : b k = a k := by
      rcases ho k with h | h
      · exact h
      · exact (hu.no_three_gridLines x hij hki.symm hkj.symm hi hj ⟨_, h.2⟩).elim
    have heq : b = a + (b i - a i) • basis i + (b j - a j) • basis j := by
      funext k
      by_cases hki : k = i
      · subst k; simp [basis_apply, hij]
      by_cases hkj : k = j
      · subst k; simp [basis_apply, hij.symm]
      simp [basis_apply, hki, hkj, ht k hki hkj]
    rw [heq, map_add, map_add, map_zsmul, map_zsmul, proj_basis, proj_basis]
    rcases ho i with h | ⟨h, -⟩ <;> rcases ho j with h' | ⟨h', -⟩ <;> simp [h, h']
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨a, ha, rfl⟩
    · exact ⟨_, ha.add_basis (he hi), by rw [map_add, proj_basis]⟩
    · exact ⟨_, ha.add_basis (he hj), by rw [map_add, proj_basis]⟩
    · have hj' : gridHeight u x j = ((a + basis i) j : ℝ) := by
        simpa [basis_apply, hij.symm] using he hj
      exact ⟨_, (ha.add_basis (he hi)).add_basis hj',
        by rw [map_add, map_add, proj_basis, proj_basis]⟩

/-- Every generic crossing gives a unit rhomb with four Penrose vertices. -/
theorem GridCrossing.exists_gridRhomb {u x : ℂ} (hx : GridCrossing u x) (hu : GenericShift u) :
    ∃ (a : Label) (i j : Fin 5), i ≠ j ∧ GridClosed u x a ∧
      dualCell u x = gridRhomb (proj a) i j ∧ rhombVertices (proj a) i j ⊆ penroseWindow u := by
  obtain ⟨i, j, hij, hi, hj⟩ := hx
  obtain ⟨ha, he⟩ := hu.crossing_vertices hij hi hj
  refine ⟨_, i, j, hij, ha, ?_, ?_⟩
  · rw [dualCell, he, gridRhomb]
  · rw [← he]
    rintro _ ⟨b, hb, rfl⟩
    exact hu.proj_mem_penroseWindow hb

private theorem strip_mono {m n : ℤ} {s t : ℝ} (hs : (m : ℝ) - 1 ≤ s ∧ s ≤ m)
    (ht : (n : ℝ) - 1 ≤ t ∧ t ≤ n) :
    0 ≤ ((n : ℝ) - m) * (t - s) := by
  rcases lt_trichotomy m n with h | rfl | h
  · have he : (m : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast (show m ≤ n - 1 by omega)
    exact mul_nonneg (by linarith) (by linarith)
  · simp
  · have he : (n : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast (show n ≤ m - 1 by omega)
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

private theorem proj_mono {u x x' : ℂ} {a b : Label} (ha : GridClosed u x a)
    (hb : GridClosed u x' b) :
    (proj a * conj (x' - x)).re ≤ (proj b * conj (x' - x)).re := by
  rw [← sub_nonneg, ← sub_re, ← sub_mul, ← map_sub, proj_apply, Finset.sum_mul, re_sum]
  apply Finset.sum_nonneg
  intro i _
  have he : (dir i * conj (x' - x)).re = gridHeight u x' i - gridHeight u x i := by
    rw [← conj_re (dir i * _), map_mul, starRingEnd_self_apply, mul_comm, sub_mul, sub_re]
    unfold gridHeight
    ring
  rw [mul_assoc, mul_re, intCast_re, intCast_im, zero_mul, sub_zero, he, Pi.sub_apply, Int.cast_sub]
  exact strip_mono (ha i) (hb i)

/-- The segment joining two dual points has nonnegative scalar product
with the segment joining their respective grid points. -/
theorem dualCell_mono {u x x' y y' : ℂ} (hy : y ∈ dualCell u x) (hy' : y' ∈ dualCell u x') :
    0 ≤ ((y' - y) * conj (x' - x)).re := by
  have hl : IsLinearMap ℝ (fun z : ℂ ↦ (z * conj (x' - x)).re) :=
    ⟨fun z w ↦ by rw [add_mul, add_re],
      fun c z ↦ by rw [smul_mul_assoc, smul_re, smul_eq_mul]⟩
  rw [sub_mul, sub_re, sub_nonneg]
  refine convexHull_min ?_ (convex_halfSpace_le hl _) hy
  rintro _ ⟨a, ha, rfl⟩
  refine convexHull_min ?_ (convex_halfSpace_ge hl _) hy'
  rintro _ ⟨b, hb, rfl⟩
  exact proj_mono ha hb

/-- An interior point of one dual cell cannot even be a boundary point of another. -/
theorem disjoint_interior_dualCell_left {u x x' : ℂ} (hne : x ≠ x') :
    Disjoint (interior (dualCell u x)) (dualCell u x') := by
  apply Set.disjoint_left.mpr
  intro y hy hy'
  have ht : Tendsto (fun t : ℝ ↦ y + t • (x' - x)) (𝓝[>] 0) (𝓝 y) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have hc : Continuous (fun t : ℝ ↦ y + t • (x' - x)) := by fun_prop
    simpa using hc.tendsto 0
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, y + t • (x' - x) ∈ dualCell u x :=
    ht.eventually (mem_interior_iff_mem_nhds.mp hy)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hh⟩ := (hp.and hh).exists
  have h := dualCell_mono hh hy'
  rw [← sub_sub, sub_self, zero_sub, neg_mul, smul_mul_assoc, mul_conj', neg_re, smul_re,
    smul_eq_mul, ← ofReal_pow, ofReal_re, neg_nonneg] at h
  exact (mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)))).not_ge h

theorem disjoint_interior_dualCell {u x x' : ℂ} (hne : x ≠ x') :
    Disjoint (interior (dualCell u x)) (interior (dualCell u x')) :=
  (disjoint_interior_dualCell_left hne).mono_right interior_subset

end TDCSG.Five.Label

end

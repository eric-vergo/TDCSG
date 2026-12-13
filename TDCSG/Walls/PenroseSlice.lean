/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PenroseCoordinates
public import TDCSG.Walls.PenroseGeneric

/-!
# The four Penrose windows as projected cube slices

The nontrivial integral levels of the five-dimensional unit cube project to
four pentagons. For generic internal displacements the open cube gives the
same selection of lattice points as the closed windows.
-/

@[expose] public section

open Complex Filter Topology
open scoped goldenRatio ComplexConjugate Pointwise

namespace TDCSG.Five.Label

/-- Internal projection of the closed unit cube cut at coordinate sum n. -/
def cubeSlice (n : ℝ) : Set ℂ :=
  {z | ∃ t : Fin 5 → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) ∧ (∑ j, t j) = n ∧ realInternal t = z}

/-- Internal projection of the open unit cube cut at coordinate sum n. -/
def openCubeSlice (n : ℝ) : Set ℂ :=
  {z | ∃ t : Fin 5 → ℝ, (∀ j, t j ∈ Set.Ioo (0 : ℝ) 1) ∧ (∑ j, t j) = n ∧ realInternal t = z}

private def twiceIndex : Fin 5 ≃ Fin 5 :=
  ⟨fun i ↦ i + i, fun i ↦ i + i + i, by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩

private theorem internal_dir (i : Fin 5) : dir i ^ 2 = dir (twiceIndex i) := by
  rw [sq, ← dir_add]
  rfl

private theorem realInternal_linear (x y : Fin 5 → ℝ) (a b : ℝ) :
    realInternal (fun i ↦ a * x i + b * y i) = a • realInternal x + b • realInternal y := by
  simp only [realInternal, real_smul, ofReal_add, ofReal_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, Finset.mul_sum]

private theorem realInternal_const (x : ℝ) : realInternal (fun _ ↦ x) = 0 := by
  have h : ∑ i, dir i = 0 := by
    rw [Fin.sum_univ_five, dir_zero, show dir 1 = zeta by simp [dir]]
    exact one_add_zeta_add
  simp only [realInternal, internal_dir, ← Finset.mul_sum, Equiv.sum_comp twiceIndex dir,
    h, mul_zero]

theorem convex_cubeSlice (n : ℝ) : Convex ℝ (cubeSlice n) := by
  rintro _ ⟨x, hx, hxs, rfl⟩ _ ⟨y, hy, hys, rfl⟩ a b ha hb hab
  refine ⟨fun i ↦ a * x i + b * y i, fun i ↦
    convex_Icc (0 : ℝ) 1 (hx i) (hy i) ha hb hab, ?_, realInternal_linear _ _ _ _⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hxs, hys, ← add_mul, hab, one_mul]

private theorem vertex_subset {n : ℝ} {c : ℂ} (h : ∀ i, c * dir i ∈ cubeSlice n) :
    c • convexHull ℝ (Set.range dir) ⊆ cubeSlice n := by
  have hs : convexHull ℝ (Set.range dir) ⊆ (LinearMap.mul ℝ ℂ c) ⁻¹' cubeSlice n :=
    convexHull_min (by rintro _ ⟨i, rfl⟩; exact h i)
      ((convex_cubeSlice n).linear_preimage _)
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
  exact hs hy

private def unitCoord (i j : Fin 5) : ℝ := if j = i then 1 else 0

private theorem unit_sum (i : Fin 5) : ∑ j, unitCoord i j = 1 := by simp [unitCoord]

private theorem unit_internal (i : Fin 5) :
    realInternal (unitCoord (twiceIndex.symm i)) = dir i := by
  simp [realInternal, unitCoord, apply_ite ofReal, ite_mul, internal_dir]

theorem cubeSlice_one : cubeSlice 1 = convexHull ℝ (Set.range dir) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t, ht, h, rfl⟩
    have hm := (convex_convexHull ℝ (Set.range dir)).sum_mem
      (z := fun j ↦ dir j ^ 2) (fun j _ ↦ (ht j).1) h (fun j _ ↦
        subset_convexHull ℝ _ ⟨twiceIndex j, (internal_dir j).symm⟩)
    simpa only [real_smul, realInternal] using hm
  · rw [← one_smul ℂ (convexHull ℝ (Set.range dir))]
    apply vertex_subset
    intro i
    rw [one_mul]
    exact ⟨_, fun j ↦ by unfold unitCoord; split <;> simp, unit_sum _, unit_internal i⟩

private theorem upper_vertex {j i : Fin 5} (hne : j ≠ i) :
    (dir j * conj (dir i)).re ≤ (φ - 1) / 2 := by
  rw [dir_mul_conj_dir]
  have h := sub_ne_zero.mpr hne
  generalize j - i = k at h ⊢
  fin_cases k
  · exact (h rfl).elim
  · change (zeta ^ 1).re ≤ _
    rw [pow_one, re_zeta]
  · change (zeta ^ 2).re ≤ _
    rw [re_zeta_sq]; linarith [Real.one_lt_goldenRatio]
  · change (zeta ^ 3).re ≤ _
    rw [re_zeta_pow_three]; linarith [Real.one_lt_goldenRatio]
  · change (zeta ^ 4).re ≤ _
    rw [re_zeta_pow_four]

private theorem component_two {z : ℂ} (hz : z ∈ cubeSlice 2) (i : Fin 5) :
    (z * conj (dir i)).re ≤ φ ^ 2 / 2 := by
  obtain ⟨t, ht, hs, rfl⟩ := hz
  let k := twiceIndex.symm i
  let d := (φ - 1) / 2
  have hle : d ≤ 1 := by unfold d; linarith [Real.goldenRatio_lt_two]
  calc
    _ ≤ ∑ j, (t j * d + if j = k then 1 - d else 0) := by
      rw [realInternal, Finset.sum_mul, re_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [internal_dir, mul_assoc, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      split_ifs with h
      · subst j
        rw [show twiceIndex k = i from twiceIndex.apply_symm_apply i,
          dir_mul_conj_dir, sub_self, dir_zero, one_re]
        nlinarith [(ht k).2]
      · rw [add_zero]
        exact mul_le_mul_of_nonneg_left (upper_vertex (by
          intro he
          exact h (twiceIndex.eq_symm_apply.mpr he))) (ht j).1
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hs, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ _), Real.goldenRatio_sq]
      unfold d
      ring

theorem cubeSlice_two : cubeSlice 2 = (-(φ : ℂ)) • convexHull ℝ (Set.range dir) := by
  apply Set.Subset.antisymm
  · intro z hz
    have hn : -(φ : ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast Real.goldenRatio_pos.ne')
    let w := z / -(φ : ℂ)
    have he : -(φ : ℂ) * w = z := mul_div_cancel₀ _ hn
    refine Set.mem_smul_set.mpr ⟨w, mem_pentagon_iff.mpr fun i ↦ ?_, he⟩
    have h := component_two hz i
    rw [← he, mul_assoc, neg_mul, neg_re, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero] at h
    apply le_of_mul_le_mul_left _ Real.goldenRatio_pos
    linarith
  · apply vertex_subset
    intro i
    let x := unitCoord (twiceIndex.symm (i + 2))
    let y := unitCoord (twiceIndex.symm (i + 3))
    refine ⟨fun j ↦ x j + y j, ?_, ?_, ?_⟩
    · intro j
      have h : twiceIndex.symm (i + 2) ≠ twiceIndex.symm (i + 3) := by simp
      simp only [x, y, unitCoord]
      split_ifs with hx hy
      · exact (h (hx.symm.trans hy)).elim
      all_goals simp
    · rw [Finset.sum_add_distrib, unit_sum, unit_sum]; norm_num
    · have h : realInternal (fun j ↦ x j + y j) = realInternal x + realInternal y := by
        simpa using realInternal_linear x y 1 1
      rw [h, unit_internal, unit_internal, dir_add, dir_add, ← mul_add,
        show dir 2 + dir 3 = -(φ : ℂ) from zeta_sq_add_zeta_cube, mul_comm]

private theorem complement_mem {n : ℝ} {z : ℂ} (hz : z ∈ cubeSlice n) :
    -z ∈ cubeSlice (5 - n) := by
  obtain ⟨t, ht, hs, rfl⟩ := hz
  refine ⟨fun j ↦ 1 - t j, fun j ↦ ⟨sub_nonneg.mpr (ht j).2, sub_le_self _ (ht j).1⟩, ?_, ?_⟩
  · simp [Finset.sum_sub_distrib, hs]
  · simpa [realInternal_const, sub_eq_add_neg] using
      realInternal_linear (fun _ ↦ 1) t 1 (-1)

private theorem complement_slice {n : ℝ} {c : ℂ}
    (h : cubeSlice n = c • convexHull ℝ (Set.range dir)) :
    cubeSlice (5 - n) = (-c) • convexHull ℝ (Set.range dir) := by
  ext z
  have hh : z ∈ cubeSlice (5 - n) ↔ -z ∈ cubeSlice n :=
    ⟨fun hz ↦ by simpa using complement_mem hz, fun hz ↦ by simpa using complement_mem hz⟩
  rw [hh, h, Set.mem_smul_set, Set.mem_smul_set]
  simp [smul_eq_mul, neg_eq_iff_eq_neg]

theorem cubeSlice_three : cubeSlice 3 = (φ : ℂ) • convexHull ℝ (Set.range dir) := by
  rw [show (3 : ℝ) = 5 - 2 by norm_num, complement_slice cubeSlice_two, neg_neg]

theorem cubeSlice_four : cubeSlice 4 = (-1 : ℂ) • convexHull ℝ (Set.range dir) := by
  rw [show (4 : ℝ) = 5 - 1 by norm_num]
  exact complement_slice (by rw [one_smul, cubeSlice_one])

private theorem scaled_exists {w : ℂ}
    (h : ∀ i, -(φ / 2) < (w * conj (dir i)).re) :
    ∃ r : ℝ, 1 < r ∧ (r : ℂ) * w ∈ convexHull ℝ (Set.range dir) := by
  have he : ∀ᶠ r : ℝ in 𝓝[>] 1, ∀ i, -(φ / 2) < r * (w * conj (dir i)).re := by
    apply eventually_all.mpr
    intro i
    have ht : Tendsto (fun r : ℝ ↦ r * (w * conj (dir i)).re) (𝓝[>] 1)
        (𝓝 (1 * (w * conj (dir i)).re)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _)
    exact ht.eventually (lt_mem_nhds (by simpa using h i))
  obtain ⟨r, hr, hr'⟩ := (he.and (show ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < r from
    self_mem_nhdsWithin)).exists
  refine ⟨r, hr', mem_pentagon_iff.mpr fun i ↦ ?_⟩
  rw [mul_assoc, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  exact (hr i).le

private theorem open_of_expansion {z : ℂ} {n r : ℝ} (hn : 0 < n) (hn' : n < 5)
    (hr : 1 < r) (hz : (r : ℂ) * z ∈ cubeSlice n) : z ∈ openCubeSlice n := by
  obtain ⟨t, ht, hs, he⟩ := hz
  have hr₀ : 0 < r := by linarith
  have hu : 0 < 1 - r⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr)
  refine ⟨fun i ↦ r⁻¹ * t i + (1 - r⁻¹) * (n / 5), fun i ↦ ?_, ?_, ?_⟩
  · constructor
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (ht i).1) (by positivity)
    · have hu' := mul_lt_mul_of_pos_left (show n / 5 < 1 by linarith) hu
      linarith [mul_le_mul_of_nonneg_left (ht i).2 (inv_pos.mpr hr₀).le]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  · rw [realInternal_linear t (fun _ ↦ n / 5), he, realInternal_const, smul_zero, add_zero,
      real_smul, ofReal_inv, inv_mul_cancel_left₀ (by exact_mod_cast hr₀.ne' : (r : ℂ) ≠ 0)]

/-- A generic shift selects exactly the same lattice labels in open and closed slices. -/
theorem GenericShift.mem_openCubeSlice_iff {u : ℂ} (hu : GenericShift u) (a : Label)
    {n : ℝ} (hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) :
    internal a + u ∈ openCubeSlice n ↔ internal a + u ∈ cubeSlice n := by
  constructor
  · rintro ⟨t, ht, h, he⟩
    exact ⟨t, fun i ↦ ⟨(ht i).1.le, (ht i).2.le⟩, h, he⟩
  intro h
  obtain ⟨c, hc, he⟩ : ∃ c : ℝ, (c = 1 ∨ c = -φ ∨ c = φ ∨ c = -1) ∧
      cubeSlice n = (c : ℂ) • convexHull ℝ (Set.range dir) := by
    rcases hn with rfl | rfl | rfl | rfl
    · exact ⟨1, Or.inl rfl, by simp [cubeSlice_one]⟩
    · exact ⟨-φ, Or.inr (Or.inl rfl), by simp [cubeSlice_two]⟩
    · exact ⟨φ, Or.inr (Or.inr (Or.inl rfl)), cubeSlice_three⟩
    · exact ⟨-1, Or.inr (Or.inr (Or.inr rfl)), by simp [cubeSlice_four]⟩
  rw [he] at h
  obtain ⟨r, hr, hw⟩ := scaled_exists ((hu.mem_scaled_pentagon_iff a hc).mp h)
  apply open_of_expansion (by rcases hn with rfl | rfl | rfl | rfl <;> norm_num)
    (by rcases hn with rfl | rfl | rfl | rfl <;> norm_num) hr
  rw [he]
  have hc' : (c : ℂ) ≠ 0 := by
    exact_mod_cast (show c ≠ 0 by rcases hc with rfl | rfl | rfl | rfl <;>
      linarith [Real.one_lt_goldenRatio])
  exact Set.mem_smul_set.mpr ⟨_, hw, by rw [smul_eq_mul, mul_left_comm, mul_div_cancel₀ _ hc']⟩

private theorem ones_data :
    weight (fun _ ↦ 1) = 5 ∧ proj (fun _ ↦ 1) = 0 ∧ internal (fun _ ↦ 1) = 0 := by
  refine ⟨by simp [weight_apply], ?_, ?_⟩
  · simp only [proj_apply, Int.cast_one, one_mul, dir]
    rw [Fin.sum_univ_eq_sum_range, isPrimitiveRoot_zeta.geom_sum_eq_zero (by decide)]
  · change (∑ j, ((1 : ℤ) : ℂ) * dir j ^ 2) = 0
    simpa [realInternal] using realInternal_const 1

private theorem open_level {a : Label} {z : ℂ} (hz : z ∈ openCubeSlice (weight a : ℝ)) :
    weight a = 1 ∨ weight a = 2 ∨ weight a = 3 ∨ weight a = 4 := by
  obtain ⟨t, ht, hs, -⟩ := hz
  have hl : 0 < (weight a : ℝ) := by
    rw [← hs]
    exact Finset.sum_pos (fun i _ ↦ (ht i).1) Finset.univ_nonempty
  have hu : (weight a : ℝ) < 5 := by
    rw [← hs]
    simpa using (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun i _ ↦ (ht i).2) : ∑ i, t i < ∑ _ : Fin 5, (1 : ℝ))
  have : 0 < weight a := by exact_mod_cast hl
  have : weight a < 5 := by exact_mod_cast hu
  omega

/-- Adding the all-ones vector identifies weights −2 and −1 with levels 3 and 4. -/
theorem GenericShift.mem_penroseWindow_iff {u : ℂ} (hu : GenericShift u) (z : ℂ) :
    z ∈ penroseWindow u ↔ ∃ a : Label, proj a = z ∧
      internal a + u ∈ openCubeSlice (weight a : ℝ) := by
  let e : Label := fun _ ↦ 1
  obtain ⟨hw, hp, hi⟩ : weight e = 5 ∧ proj e = 0 ∧ internal e = 0 := ones_data
  constructor
  · rintro ⟨a, rfl, ⟨ha, h⟩ | ⟨ha, h⟩ | ⟨ha, h⟩ | ⟨ha, h⟩⟩
    · refine ⟨a, rfl, ?_⟩
      rw [ha, Int.cast_one, hu.mem_openCubeSlice_iff _ (Or.inl rfl), cubeSlice_one]
      exact h
    · refine ⟨a, rfl, ?_⟩
      rw [ha, Int.cast_ofNat, hu.mem_openCubeSlice_iff _ (Or.inr (Or.inl rfl)), cubeSlice_two]
      exact h
    · refine ⟨a + e, by rw [map_add, hp, add_zero], ?_⟩
      rw [show weight (a + e) = 3 by rw [map_add, hw, ha]; norm_num,
        Int.cast_ofNat, hu.mem_openCubeSlice_iff _ (Or.inr (Or.inr (Or.inl rfl))),
        cubeSlice_three, internal_add, hi, add_zero]
      exact h
    · refine ⟨a + e, by rw [map_add, hp, add_zero], ?_⟩
      rw [show weight (a + e) = 4 by rw [map_add, hw, ha]; norm_num,
        Int.cast_ofNat, hu.mem_openCubeSlice_iff _ (Or.inr (Or.inr (Or.inr rfl))),
        cubeSlice_four, internal_add, hi, add_zero]
      exact h
  · rintro ⟨a, rfl, h⟩
    rcases open_level h with ha | ha | ha | ha
    · rw [ha, Int.cast_one, hu.mem_openCubeSlice_iff _ (Or.inl rfl), cubeSlice_one] at h
      exact ⟨a, rfl, Or.inl ⟨ha, h⟩⟩
    · rw [ha, Int.cast_ofNat, hu.mem_openCubeSlice_iff _ (Or.inr (Or.inl rfl)), cubeSlice_two] at h
      exact ⟨a, rfl, Or.inr (Or.inl ⟨ha, h⟩)⟩
    · rw [ha, Int.cast_ofNat, hu.mem_openCubeSlice_iff _ (Or.inr (Or.inr (Or.inl rfl))),
        cubeSlice_three] at h
      exact ⟨a - e, by rw [map_sub, hp, sub_zero], Or.inr (Or.inr (Or.inl
        ⟨by rw [map_sub, hw, ha]; norm_num, by rwa [internal_sub, hi, sub_zero]⟩))⟩
    · rw [ha, Int.cast_ofNat, hu.mem_openCubeSlice_iff _ (Or.inr (Or.inr (Or.inr rfl))),
        cubeSlice_four] at h
      exact ⟨a - e, by rw [map_sub, hp, sub_zero], Or.inr (Or.inr (Or.inr
        ⟨by rw [map_sub, hw, ha]; norm_num, by rwa [internal_sub, hi, sub_zero]⟩))⟩

end TDCSG.Five.Label

end

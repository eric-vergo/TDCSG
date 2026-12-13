/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PentagridCorners

/-!
# Common faces of pentagrid dual cells

Two dual cells intersect in the convex hull of their shared labels. At distinct
grid points there are at most two shared labels, differing by a single unit step.
-/

@[expose] public section

open Complex
open scoped ComplexConjugate

namespace TDCSG.Five.Label

private theorem convex_cap (v : ℂ) (r : ℝ) {S : Set ℂ} (hs : Convex ℝ S) :
    Convex ℝ {y : ℂ | (v * conj y).re ≤ r ∧ ((v * conj y).re = r → y ∈ S)} := by
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
  have he : (v * conj (a • x + b • y)).re =
      a * (v * conj x).re + b * (v * conj y).re := by
    rw [real_smul, real_smul, map_add, map_mul, map_mul, conj_ofReal, conj_ofReal,
      mul_add, mul_left_comm v, mul_left_comm v, add_re]
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  have ht : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
  refine ⟨he.trans_le ((add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy hb)).trans_eq ht), ?_⟩
  intro h
  rcases ha.eq_or_lt with h₁ | h₁
  · subst a
    rw [zero_add] at hab
    subst b
    rw [zero_smul, zero_add, one_smul] at h ⊢
    exact hy' h
  rcases hb.eq_or_lt with h₂ | h₂
  · subst b
    rw [add_zero] at hab
    subst a
    rw [zero_smul, add_zero, one_smul] at h ⊢
    exact hx' h
  refine hs (hx' ?_) (hy' ?_) ha hb hab
  · exact hx.eq_or_lt.resolve_right (fun hh ↦ by
      linarith [mul_lt_mul_of_pos_left hh h₁, mul_le_mul_of_nonneg_left hy hb])
  · exact hy.eq_or_lt.resolve_right (fun hh ↦ by
      linarith [mul_lt_mul_of_pos_left hh h₂, mul_le_mul_of_nonneg_left hx ha])

private theorem support_cap {u x y : ℂ} (hy : y ∈ dualCell u x) (z : ℂ) :
    ((z - x) * conj y).re = gridPotential u z - gridPotential u x →
        y ∈ convexHull ℝ {w | ∃ a, GridClosed u x a ∧ GridClosed u z a ∧ proj a = w} := by
  refine (show ((z - x) * conj y).re ≤ gridPotential u z - gridPotential u x ∧ _ from
    convexHull_min ?_ (convex_cap (z - x) (gridPotential u z - gridPotential u x)
    (convex_convexHull ℝ _)) hy).2
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨(ha.support z).1, fun he ↦ subset_convexHull ℝ _ ⟨a, ha, (ha.support z).2.mp he, rfl⟩⟩

/-- Every common dual point is a convex combination of shared labels. -/
theorem dualCell_inter (u x x' : ℂ) :
    dualCell u x ∩ dualCell u x' =
      convexHull ℝ {z | ∃ a : Label, GridClosed u x a ∧ GridClosed u x' a ∧ proj a = z} := by
  apply Set.Subset.antisymm
  · rintro y ⟨hy, hy'⟩
    have h' := dualCell_support hy' x
    rw [← neg_sub x' x, neg_mul, neg_re] at h'
    exact support_cap hy x' ((dualCell_support hy x').antisymm (by linarith))
  · exact Set.subset_inter (convexHull_mono (by rintro _ ⟨a, ha, -, rfl⟩; exact ⟨a, ha, rfl⟩))
      (convexHull_mono (by rintro _ ⟨a, -, hb, rfl⟩; exact ⟨a, hb, rfl⟩))

theorem dir_difference_im_ne_zero {i j : Fin 5} (hij : i ≠ j) :
    (dir i * conj (dir j)).im ≠ 0 := by
  rw [dir_mul_conj_dir]
  have hn := sub_ne_zero.mpr hij
  generalize i - j = k at hn ⊢
  intro h
  have he := normSq_eq_norm_sq (dir k)
  rw [norm_dir, normSq_apply, h, zero_mul, add_zero, one_pow] at he
  have hb : -1 < (dir k).re ∧ (dir k).re < 1 := by
    fin_cases k
    · exact (hn rfl).elim
    all_goals
      change -1 < (zeta ^ _).re ∧ (zeta ^ _).re < 1
      norm_num [re_zeta, re_zeta_sq, re_zeta_pow_three, re_zeta_pow_four]
      constructor <;> linarith [Real.one_lt_goldenRatio, Real.goldenRatio_lt_two]
  nlinarith [mul_pos (sub_pos.mpr hb.1) (sub_pos.mpr hb.2)]

/-- Two distinct grid heights determine the grid point. -/
theorem gridHeight_pair_injective {u x x' : ℂ} {i j : Fin 5} (hij : i ≠ j)
    (hi : gridHeight u x i = gridHeight u x' i)
    (hj : gridHeight u x j = gridHeight u x' j) : x = x' := by
  unfold gridHeight at hi hj
  rw [sub_left_inj] at hi hj
  let w := (x - x') * conj (dir i)
  have hr : w.re = 0 := by unfold w; rw [sub_mul, sub_re, hi, sub_self]
  have he : w * dir i = x - x' := by
    unfold w
    rw [mul_assoc, mul_comm (conj _), mul_conj', norm_dir, ofReal_one, one_pow, mul_one]
  have him : w.im = 0 := by
    have h : ((x - x') * conj (dir j)).re = 0 := by rw [sub_mul, sub_re, hj, sub_self]
    rw [← he, mul_assoc, mul_re, hr, zero_mul, zero_sub, neg_eq_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (dir_difference_im_ne_zero hij)
  rw [show w = 0 from Complex.ext hr him, zero_mul] at he
  exact sub_eq_zero.mp he.symm

private theorem strip_bound {u x : ℂ} {a b : Label} (ha : GridClosed u x a)
    (hb : GridClosed u x b) (i : Fin 5) : a i ≤ b i + 1 := by
  exact_mod_cast (show (a i : ℝ) ≤ b i + 1 by linarith [(ha i).1, (hb i).2])

private theorem common_height {u x x' : ℂ} {a b : Label} {i : Fin 5}
    (ha : GridClosed u x a) (ha' : GridClosed u x' a)
    (hb : GridClosed u x b) (hb' : GridClosed u x' b) (hi : a i ≠ b i) :
    gridHeight u x i = gridHeight u x' i := by
  rcases hi.lt_or_gt with h | h
  · have h' : (a i : ℝ) + 1 ≤ b i := by exact_mod_cast (show a i + 1 ≤ b i by omega)
    linarith [(ha i).2, (ha' i).2, (hb i).1, (hb' i).1]
  · have h' : (b i : ℝ) + 1 ≤ a i := by exact_mod_cast (show b i + 1 ≤ a i by omega)
    linarith [(ha i).1, (ha' i).1, (hb i).2, (hb' i).2]

/-- Distinct shared labels always differ by one unit coordinate step. -/
theorem common_labels_adjacent {u x x' : ℂ} (hne : x ≠ x') {a b : Label} (hab : a ≠ b)
    (ha : GridClosed u x a) (ha' : GridClosed u x' a)
    (hb : GridClosed u x b) (hb' : GridClosed u x' b) :
    ∃ i : Fin 5, b = a + basis i ∨ a = b + basis i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
  have he (j : Fin 5) (hj : j ≠ i) : a j = b j := by
    by_contra h
    exact hne (gridHeight_pair_injective hj (common_height ha ha' hb hb' h)
      (common_height ha ha' hb hb' hi))
  refine ⟨i, ?_⟩
  rcases hi.lt_or_gt with h | h
  · left
    funext j
    rw [Pi.add_apply, basis_apply]
    split_ifs with hj
    · subst j; have := strip_bound hb ha i; omega
    · rw [he j hj, add_zero]
  · right
    funext j
    rw [Pi.add_apply, basis_apply]
    split_ifs with hj
    · subst j; have := strip_bound ha hb i; omega
    · rw [he j hj, add_zero]

private theorem common_pair {u x x' : ℂ} (hne : x ≠ x') {a : Label} {i : Fin 5}
    (ha : GridClosed u x a) (ha' : GridClosed u x' a)
    (hb : GridClosed u x (a + basis i)) (hb' : GridClosed u x' (a + basis i)) :
    dualCell u x ∩ dualCell u x' = segment ℝ (proj a) (proj a + dir i) := by
  rw [dualCell_inter, ← convexHull_pair]
  congr 1
  ext z
  constructor
  · rintro ⟨b, hx, hx', rfl⟩
    have hi := common_height ha ha' hb hb' (i := i) (by simp [basis_apply])
    have he (j : Fin 5) (hj : j ≠ i) : b j = a j := by
      by_contra h
      exact hne (gridHeight_pair_injective hj (common_height hx hx' ha ha' h) hi)
    have h₁ := strip_bound hx ha i
    have h₂ := strip_bound hb hx i
    simp only [Pi.add_apply, basis_apply, ite_true] at h₂
    rcases (show b i = a i ∨ b i = a i + 1 by omega) with h | h
    · have : b = a := by
        funext j
        by_cases hj : j = i
        · exact hj ▸ h
        · exact he j hj
      simp [this]
    · have : b = a + basis i := by
        funext j
        by_cases hj : j = i
        · subst j; simp [basis_apply, h]
        · simp [basis_apply, hj, he j hj]
      simp [this]
  · rintro (rfl | h)
    · exact ⟨a, ha, ha', rfl⟩
    · exact ⟨_, hb, hb', by rw [map_add, proj_basis]; exact (Set.mem_singleton_iff.mp h).symm⟩

/-- Distinct dual cells meet in a face whose endpoints are incident labels. -/
theorem dualCell_inter_cases_of_subset {u x x' : ℂ} (hne : x ≠ x') {S : Set ℂ}
    (hs : ∀ a, GridClosed u x a → proj a ∈ S) :
    dualCell u x ∩ dualCell u x' = ∅ ∨ (∃ y ∈ S, dualCell u x ∩ dualCell u x' = {y}) ∨
      ∃ (y : ℂ) (i : Fin 5), y ∈ S ∧ y + dir i ∈ S ∧
        dualCell u x ∩ dualCell u x' = segment ℝ y (y + dir i) := by
  by_cases h : ∃ a, GridClosed u x a ∧ GridClosed u x' a
  · obtain ⟨a, ha, ha'⟩ := h
    by_cases h : ∃ b, a ≠ b ∧ GridClosed u x b ∧ GridClosed u x' b
    · obtain ⟨b, hne', hb, hb'⟩ := h
      obtain ⟨i, h | h⟩ := common_labels_adjacent hne hne' ha ha' hb hb'
      · subst b
        exact Or.inr (Or.inr ⟨_, i, hs _ ha, by simpa using hs _ hb,
          common_pair hne ha ha' hb hb'⟩)
      · subst a
        exact Or.inr (Or.inr ⟨_, i, hs _ hb, by simpa using hs _ ha,
          common_pair hne hb hb' ha ha'⟩)
    · refine Or.inr (Or.inl ⟨proj a, hs _ ha, ?_⟩)
      rw [dualCell_inter, ← convexHull_singleton (𝕜 := ℝ) (proj a)]
      congr 1
      ext z
      constructor
      · rintro ⟨b, hb, hb', rfl⟩
        have he : a = b := by_contra fun hn ↦ h ⟨b, hn, hb, hb'⟩
        simp [he]
      · rintro rfl; exact ⟨a, ha, ha', rfl⟩
  · left
    have he : {z | ∃ a : Label, GridClosed u x a ∧ GridClosed u x' a ∧ proj a = z} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨a, ha, ha', -⟩
      exact h ⟨a, ha, ha'⟩
    rw [dualCell_inter, he, convexHull_empty]

/-- Distinct dual cells meet only in the empty set, a vertex or a full unit segment. -/
theorem dualCell_inter_cases {u x x' : ℂ} (hne : x ≠ x') :
    dualCell u x ∩ dualCell u x' = ∅ ∨ (∃ y, dualCell u x ∩ dualCell u x' = {y}) ∨
      ∃ (y : ℂ) (i : Fin 5), dualCell u x ∩ dualCell u x' = segment ℝ y (y + dir i) := by
  simpa using dualCell_inter_cases_of_subset (u := u) (S := Set.univ) hne
    (fun _ _ ↦ Set.mem_univ _)

end TDCSG.Five.Label

end

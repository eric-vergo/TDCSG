/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PentagridDeepWalk
public import TDCSG.Walls.DeepPentagon
public import TDCSG.Walls.Golden
import all TDCSG.Walls.Golden
import all TDCSG.Walls.PenroseSlice

/-!
# Short differences of middle-level vertices

Scaling by the inverse golden step and removing the weight axis reduces the
short-vector problem to labels of squared length two.
-/

@[expose] public section

open Complex
open scoped goldenRatio ComplexConjugate Pointwise

namespace TDCSG.Five.Label

private theorem peel {a : Label} (hw : weight a < 0) :
    ∃ i, ∑ j, (a + basis i) j ^ 2 ≤ (∑ j, a j ^ 2) - 1 := by
  obtain ⟨i, hi⟩ : ∃ i, a i < 0 := by
    by_contra! h
    rw [weight_apply] at hw
    exact hw.not_ge (Finset.sum_nonneg fun i _ ↦ h i)
  refine ⟨i, ?_⟩
  have he (j : Fin 5) : (a + basis i) j ^ 2 = a j ^ 2 +
      if j = i then 2 * a i + 1 else 0 := by
    by_cases h : j = i
    · subst j; simp [basis_apply]; ring
    · simp [basis_apply, h]
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  omega

private theorem neg_pair {a : Label} (hw : weight a = -2) (hs : ∑ j, a j ^ 2 < 4) :
    ∃ i j, i ≠ j ∧ a = -(basis i + basis j) := by
  obtain ⟨i, hi⟩ := peel (show weight a < 0 by omega)
  obtain ⟨j, hj⟩ := peel (show weight (a + basis i) < 0 by simp [hw])
  let b := a + basis i + basis j
  have hb : weight b = 0 := by simp [b, hw]
  have heven : Even (∑ k, (b k ^ 2 - b k)) := by
    apply Finset.even_sum
    intro k _
    rcases Int.even_or_odd (b k) with h | h
    · exact (h.pow_of_ne_zero (by decide : 2 ≠ 0)).sub h
    · exact h.pow.sub_odd h
  rw [Finset.sum_sub_distrib, ← weight_apply b, hb, sub_zero, Int.even_iff] at heven
  have he : b = 0 := by
    funext k
    have h := Finset.single_le_sum (f := fun l ↦ b l ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ k)
    have hb' : ∑ l, b l ^ 2 < 2 := by unfold b; omega
    exact sq_eq_zero_iff.mp (le_antisymm (by omega) (sq_nonneg _))
  have hae : a = -(basis i + basis j) := eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact he)
  refine ⟨i, j, ?_, hae⟩
  rintro rfl
  have h := Finset.single_le_sum (f := fun k ↦ a k ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have : a i = -2 := by rw [hae]; simp [basis_apply]
  rw [this] at h
  norm_num at h
  omega

private theorem small_preimage {d : Label} (hw : weight d = 0 ∨ weight d = 1)
    (hp : ‖proj d‖ < 2 * (φ - 1)) (hi : ‖internal d‖ ≤ 2 * φ) :
    ∃ e : Label, weight e = -2 * weight d ∧ (∑ j, e j ^ 2) < 4 ∧
      d = goldenStep e + (fun _ ↦ weight d) ∧ internal d = -(φ : ℂ) * internal e := by
  let c : Label := fun _ ↦ weight d
  let e := d + goldenStep d - c
  have hc : proj c = 0 ∧ internal c = 0 := by
    rcases hw with h | h
    · have he : c = 0 := by funext i; exact h
      rw [he, map_zero]
      simp [internal, Lattice.mode]
    · have he : c = (fun _ ↦ 1) := by funext i; exact h
      rw [he]
      exact ones_data.2
  have he : weight e = -2 * weight d := by
    unfold e
    rw [map_sub, map_add, weight_goldenStep, weight_apply c]
    simp [c]
    ring
  have hd : d = goldenStep e + c := by
    have ht : goldenStep c = c + c := by funext j; rfl
    unfold e
    rw [map_sub, map_add, ht, add_comm (goldenStep d), goldenStep_sq_add]
    change d = d + c - (c + c) + c
    abel
  have hu : internal d = -(φ : ℂ) * internal e := by
    calc
      _ = internal (goldenStep e + c) := congrArg internal hd
      _ = _ := by rw [internal_add, hc.2, add_zero, internal_goldenStep]
  have ht : ‖internal e‖ ≤ 2 := by
    rw [hu, norm_mul, norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos Real.goldenRatio_pos,
      mul_comm 2] at hi
    exact le_of_mul_le_mul_left hi Real.goldenRatio_pos
  have hd' : proj e = (φ : ℂ) * proj d := by
    unfold e
    rw [map_sub, map_add, hc.1, proj_goldenStep]
    ring
  have hq : ‖proj e‖ < 2 := by
    rw [hd', norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos Real.goldenRatio_pos]
    exact (mul_lt_mul_of_pos_left hp Real.goldenRatio_pos).trans_eq
      (by nlinarith [Real.goldenRatio_sq])
  refine ⟨e, he, ?_, hd, hu⟩
  have h := parseval_five e
  have hs : (weight e : ℝ) ^ 2 ≤ 4 := by
    rw [he]; rcases hw with h | h <;> rw [h] <;> norm_num
  have hsq : ∑ j, (e j : ℝ) ^ 2 < 4 := by
    nlinarith [norm_nonneg (proj e), norm_nonneg (internal e)]
  exact_mod_cast hsq

private theorem middle_bounds {u x : ℂ} (hu : GenericShift u) {a : Label}
    (ha : GridClosed u x a) (hd : Deep a) :
    ‖internal a + u‖ ≤ φ ∧ ∀ i : Fin 5,
      (weight a = 2 → ((internal a + u) * conj (dir i)).re < φ ^ 2 / 2) ∧
      (weight a = 3 → -(φ ^ 2 / 2) < ((internal a + u) * conj (dir i)).re) := by
  have h : internal a + u ∈ cubeSlice (weight a : ℝ) :=
    (exists_gridClosed_iff u a).mp ⟨x, ha⟩
  have hn : ‖internal a + u‖ ≤ φ := by
    have he : ∃ c : ℂ, ‖c‖ = φ ∧ internal a + u ∈ c • cubeSlice 1 := by
      rw [cubeSlice_one]
      rcases hd with he | he
      · rw [he, Int.cast_ofNat, cubeSlice_two] at h
        exact ⟨_, by rw [norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos Real.goldenRatio_pos], h⟩
      · rw [he, Int.cast_ofNat, cubeSlice_three] at h
        exact ⟨_, by rw [norm_real, Real.norm_eq_abs, abs_of_pos Real.goldenRatio_pos], h⟩
    obtain ⟨c, hc, hz⟩ := he
    obtain ⟨w, hw, he⟩ := Set.mem_smul_set.mp hz
    rw [← he, smul_eq_mul, norm_mul, hc]
    exact mul_le_of_le_one_right Real.goldenRatio_pos.le (norm_le_one_of_cubeSlice_one hw)
  refine ⟨hn, fun i ↦ ⟨fun he ↦ ?_, fun he ↦ ?_⟩⟩
  · rw [he, Int.cast_ofNat] at h
    apply lt_of_le_of_ne (component_two h i)
    intro h'
    exact hu.ne_side a i (Or.inr (Or.inl rfl)) (by linarith)
  · rw [he, Int.cast_ofNat] at h
    have hl := complement_mem h
    rw [show (5 : ℝ) - 3 = 2 by norm_num] at hl
    have ht := component_two hl i
    rw [neg_mul, neg_re] at ht
    apply lt_of_le_of_ne (by linarith)
    intro h'
    exact hu.ne_side a i (Or.inr (Or.inr (Or.inl rfl))) (by linarith)

private theorem middle_diff {u x y : ℂ} (hu : GenericShift u) {a b : Label}
    (ha : GridClosed u x a) (hb : GridClosed u y b) (hda : Deep a) (hdb : Deep b) :
    ‖internal (b - a)‖ ≤ 2 * φ ∧ ∀ i : Fin 5,
      (weight a = weight b →
        -(φ * (1 + φ / 2)) < (internal (b - a) * conj (dir i)).re) ∧
      (weight a = 2 → weight b = 3 →
        -(φ ^ 2) < (internal (b - a) * conj (dir i)).re) := by
  obtain ⟨hna, hia⟩ := middle_bounds hu ha hda
  obtain ⟨hnb, hib⟩ := middle_bounds hu hb hdb
  rw [internal_sub, ← add_sub_add_right_eq_sub (internal b) (internal a) u]
  refine ⟨(norm_sub_le _ _).trans (by linarith), fun i ↦ ?_⟩
  rw [sub_mul, sub_re]
  have hu' (w : ℂ) (hw : ‖w‖ ≤ φ) : |(w * conj (dir i)).re| ≤ φ := by
    refine (abs_re_le_norm _).trans ?_
    rwa [norm_mul, norm_conj, norm_dir, mul_one]
  constructor
  · intro he
    rcases hda with h | h
    · linarith [(hia i).1 h, (abs_le.mp (hu' _ hnb)).1]
    · linarith [(hib i).2 (he ▸ h), (abs_le.mp (hu' _ hna)).2]
  · intro hw hw'
    linarith [(hib i).2 hw', (hia i).1 hw]

private theorem exclude_adjacent {d : Label}
    (hd : ∀ i, -(φ * (1 + φ / 2)) < (internal d * conj (dir i)).re)
    (j : Fin 5) (h : internal d = -(φ : ℂ) * internal (basis j - basis (j + 1))) :
    False := by
  have hh := hd (j + j)
  rw [h, internal_sub, internal_basis, internal_basis, sq (dir j), sq (dir (j + 1)),
    ← dir_add, ← dir_add, mul_assoc, sub_mul, dir_mul_conj_dir, dir_mul_conj_dir, sub_self,
    show j + 1 + (j + 1) - (j + j) = 2 by fin_cases j <;> rfl,
    dir_zero, neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    sub_re, one_re, show dir 2 = zeta ^ 2 by rfl, re_zeta_sq] at hh
  linarith

private theorem five_cases (i j : Fin 5) (h : i ≠ j) :
    j = i + 1 ∨ i = j + 1 ∨ j = i + 2 ∨ i = j + 2 := by
  revert i j
  decide

/-- Short differences on the same middle level are signed adjacent roots. -/
theorem deep_short_same {u x y : ℂ} (hu : GenericShift u) {a b : Label}
    (ha : GridClosed u x a) (hb : GridClosed u y b) (hda : Deep a)
    (hw : weight a = weight b) (hne : a ≠ b)
    (hp : ‖proj b - proj a‖ < 2 * (φ - 1)) : IsGoldenRoot 0 (b - a) := by
  have hdb : Deep b := by unfold Deep at *; rwa [← hw]
  obtain ⟨hi, hh⟩ := middle_diff hu ha hb hda hdb
  obtain ⟨-, hh'⟩ := middle_diff hu hb ha hdb hda
  have hw' : weight (b - a) = 0 := by rw [map_sub, hw, sub_self]
  rw [← map_sub] at hp
  obtain ⟨e, he, hs, hd, hu'⟩ := small_preimage (Or.inl hw') hp hi
  rw [hw', mul_zero] at he
  rw [hw', show (fun _ ↦ (0 : ℤ)) = (0 : Label) by rfl, add_zero] at hd
  have hn : e ≠ 0 := by
    rintro rfl
    rw [map_zero] at hd
    exact hne (sub_eq_zero.mp hd).symm
  obtain ⟨i, j, hij, rfl⟩ := exists_basis_sub_basis_of_sq_lt_four he hn hs
  rcases five_cases i j hij with rfl | rfl | rfl | rfl
  · exact (exclude_adjacent (fun l ↦ (hh l).1 hw) i hu').elim
  · exfalso
    apply exclude_adjacent (fun l ↦ (hh' l).1 hw.symm) j
    rw [← neg_sub b a, internal_neg, hu', ← neg_sub (basis (j + 1)) (basis j),
      internal_neg, mul_neg]
  · exact ⟨i + 3, Or.inr (hd.trans (step_diagonal _))⟩
  · rw [hd, ← neg_sub, map_neg, step_diagonal, neg_neg]
    exact ⟨j + 3, Or.inl rfl⟩

private theorem exclude_diagonal {d : Label}
    (hd : ∀ i, -(φ ^ 2) < (internal d * conj (dir i)).re)
    (j : Fin 5) (h : internal d = -(φ : ℂ) * internal (-(basis j + basis (j + 2)))) :
    False := by
  have hh := hd ((j + 1) + (j + 1))
  rw [h, internal_neg, internal_add, internal_basis, internal_basis, internal_step_two,
    neg_mul_neg, mul_assoc, mul_assoc, mul_conj', norm_dir, ofReal_one, one_pow, mul_one,
    mul_neg, neg_re, ← ofReal_mul, ofReal_re] at hh
  linarith

private theorem pair_step (i : Fin 5) :
    goldenStep (-(basis i + basis (i + 1))) + (fun _ ↦ 1) = basis (i + 3) := by
  revert i
  decide

/-- A short difference pointing from level two to level three is a positive unit step. -/
theorem deep_short_cross {u x y : ℂ} (hu : GenericShift u) {a b : Label}
    (ha : GridClosed u x a) (hb : GridClosed u y b) (hwa : weight a = 2) (hwb : weight b = 3)
    (hp : ‖proj b - proj a‖ < 2 * (φ - 1)) : ∃ i : Fin 5, b = a + basis i := by
  obtain ⟨hi, hh⟩ := middle_diff hu ha hb (Or.inl hwa) (Or.inr hwb)
  have hw : weight (b - a) = 1 := by rw [map_sub, hwa, hwb]; norm_num
  rw [← map_sub] at hp
  obtain ⟨e, he, hs, hd, hu'⟩ := small_preimage (Or.inr hw) hp hi
  rw [hw, mul_one] at he
  rw [hw] at hd
  obtain ⟨i, j, hij, rfl⟩ := neg_pair he hs
  rcases five_cases i j hij with rfl | rfl | rfl | rfl
  · exact ⟨i + 3, (sub_eq_iff_eq_add'.mp (hd.trans (pair_step i)))⟩
  · rw [add_comm (basis (j + 1))] at hd
    exact ⟨j + 3, (sub_eq_iff_eq_add'.mp (hd.trans (pair_step j)))⟩
  · exact (exclude_diagonal (fun l ↦ (hh l).2 hwa hwb) i hu').elim
  · rw [add_comm (basis (j + 2))] at hu'
    exact (exclude_diagonal (fun l ↦ (hh l).2 hwa hwb) j hu').elim

end TDCSG.Five.Label

end

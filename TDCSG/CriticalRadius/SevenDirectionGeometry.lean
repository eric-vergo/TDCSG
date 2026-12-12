/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FoldedWalk

import Mathlib.Analysis.Complex.Isometry
import TDCSG.CriticalRadius.LocalCopy
import TDCSG.CriticalRadius.SevenUpper

/-!
# Projections and symmetries of order-seven directions

Every set of at most four directions projects onto at most two real values or
can be rotated or reflected into the directions of exponents `0, 1, -1, -3`.

A sequence of distinct successive directions using at most four seventh roots has at most
two projected values after discarding its first direction, provided its alternating sums
of length two and three satisfy bounds given by the longest chord.
-/

@[expose] public section

open Complex Metric
open scoped ComplexConjugate Real

namespace TDCSG.Seven

open CriticalRadius

local notation "ζ" => FoldedWalk.zeta 7
local notation "θ" => (2 * Real.cos (2 * π / 7) : ℝ)

private noncomputable def direction (i : Fin 7) : ℂ := ζ ^ (i : ℕ)

private def possibleMiddle (S : Finset (Fin 7)) (y : Fin 7) : Prop :=
  y + 1 ∈ S ∨ y - 1 ∈ S ∨ (y + 2 ∈ S ∧ y - 2 ∈ S)

private def reflectionRepresentative (m y : Fin 7) : Fin 7 := min (y - m) (m - y)

private instance (S : Finset (Fin 7)) (y : Fin 7) : Decidable (possibleMiddle S y) :=
  inferInstanceAs (Decidable (y + 1 ∈ S ∨ y - 1 ∈ S ∨ (y + 2 ∈ S ∧ y - 2 ∈ S)))

-- Check all subsets of the seven indices, counting the reflected pairs of possible middles.
set_option maxRecDepth 4096 in
private theorem card_reflection_representatives :
    ∀ S : Finset (Fin 7), S.card ≤ 4 →
      ∃ m : Fin 7, ((S.filter (possibleMiddle S)).image (reflectionRepresentative m)).card ≤ 2 := by
  decide +kernel

private theorem direction_add (x y : Fin 7) : direction (x + y) = direction x * direction y := by
  simp only [direction, Fin.val_add,
    ← pow_eq_pow_mod _ (FoldedWalk.zeta_pow_order (n := 7) (by decide)), pow_add]

private theorem norm_direction (x : Fin 7) : ‖direction x‖ = 1 :=
  LocalCopy.norm_zeta_pow 7 x

private theorem direction_ne_zero (x : Fin 7) : direction x ≠ 0 := by
  intro h
  simpa [h] using norm_direction x

private theorem direction_neg (x : Fin 7) : direction (-x) = conj (direction x) := by
  apply mul_left_cancel₀ (direction_ne_zero x)
  rw [← direction_add, add_neg_cancel, mul_conj', norm_direction]
  simp [direction]

private theorem norm_real_sub_direction_neg (a : ℝ) (x : Fin 7) :
    ‖(a : ℂ) - direction (-x)‖ = ‖(a : ℂ) - direction x‖ := by
  simpa only [map_sub, conj_ofReal, direction_neg] using norm_conj ((a : ℂ) - direction x)

private theorem norm_direction_sub (x y : Fin 7) :
    ‖direction x - direction y‖ = ‖1 - direction (y - x)‖ := by
  have hy : direction y = direction x * direction (y - x) := by
    rw [← direction_add, add_comm x, sub_add_cancel]
  conv_lhs => rw [hy, ← mul_one_sub, norm_mul, norm_direction, one_mul]

private theorem sq_norm_real_sub_of_norm_one (a : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(a : ℂ) - z‖ ^ 2 = a ^ 2 + 1 - 2 * a * z.re := by
  rw [Complex.sq_norm, normSq_sub, normSq_ofReal, normSq_eq_norm_sq z, hz]
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, conj_re]
  ring

private theorem re_zeta_sq : (ζ ^ 2).re = (θ ^ 2 - 2) / 2 := by
  have him := Complex.sq_norm_sub_sq_re ζ
  rw [show ‖ζ‖ = 1 from Letter.norm_factor 7 .aInv, Coeffs.zeta_re] at him
  rw [pow_two, mul_re, Coeffs.zeta_re]
  linear_combination him

private theorem re_zeta_cube : (ζ ^ 3).re = (1 - θ - θ ^ 2) / 2 := by
  have him := Complex.sq_norm_sub_sq_re ζ
  rw [show ‖ζ‖ = 1 from Letter.norm_factor 7 .aInv] at him
  have h : (ζ ^ 3).re = 4 * (ζ).re ^ 3 - 3 * (ζ).re := by
    rw [show ζ ^ 3 = (ζ * ζ) * ζ by ring, mul_re, mul_re, mul_im]
    linear_combination 3 * (ζ).re * him
  rw [h, Coeffs.zeta_re]
  linear_combination (1 / 2 : ℝ) * theta_polynomial

/-- The longest chord between two seventh roots has length greater than `1.9`. -/
theorem one_point_nine_lt_norm_one_sub_zeta_cube : 1.9 < ‖1 - ζ ^ 3‖ := by
  have hθ : (1.24 : ℝ) < θ :=
    (by norm_num : (1.24 : ℝ) < 1.246979603717467).trans Coeffs.theta_bounds.1
  have hsq := pow_lt_pow_left₀ hθ (by norm_num) (n := 2) (by decide)
  apply (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).1
  have hnorm := sq_norm_real_sub_of_norm_one 1 (LocalCopy.norm_zeta_pow 7 3)
  rw [re_zeta_cube] at hnorm
  push_cast at hnorm
  nlinarith only [hθ, hsq, hnorm]

private theorem two_lt_norm_two_sub_zeta_sq : 2 < ‖2 - ζ ^ 2‖ := by
  have hlo : 0 ≤ θ := (by norm_num : (0 : ℝ) ≤ 1.246979603717467).trans
    Coeffs.theta_bounds.1.le
  have hhi : θ < 1.25 := Coeffs.theta_bounds.2.trans (by norm_num)
  have hsq := pow_lt_pow_left₀ hhi hlo (n := 2) (by decide)
  apply (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).1
  have hnorm := sq_norm_real_sub_of_norm_one 2 (LocalCopy.norm_zeta_pow 7 2)
  rw [re_zeta_sq] at hnorm
  push_cast at hnorm
  nlinarith only [hsq, hnorm]

private theorem norm_one_sub_zeta_cube_le_two : ‖1 - ζ ^ 3‖ ≤ 2 := by
  calc
    ‖1 - ζ ^ 3‖ ≤ ‖(1 : ℂ)‖ + ‖ζ ^ 3‖ := norm_sub_le _ _
    _ = 2 := by
      rw [norm_one, LocalCopy.norm_zeta_pow 7 3]
      norm_num

private theorem allowed_difference {x y : Fin 7} (hne : x ≠ y)
    (hpair : ‖direction x - direction y‖ < ‖1 - ζ ^ 3‖) :
    y - x = 1 ∨ y - x = 6 ∨ y - x = 2 ∨ y - x = 5 := by
  have hcases : ∀ d : Fin 7, d ≠ 0 → d ≠ 3 → d ≠ 4 →
      d = 1 ∨ d = 6 ∨ d = 2 ∨ d = 5 := by decide
  rw [norm_direction_sub] at hpair
  apply hcases _ (sub_ne_zero.mpr hne.symm)
  · intro h
    rw [h] at hpair
    exact (lt_irrefl _) hpair
  · intro h
    rw [h, show (4 : Fin 7) = -3 by decide, ← Complex.ofReal_one,
      norm_real_sub_direction_neg, Complex.ofReal_one] at hpair
    exact (lt_irrefl _) hpair

private theorem two_lt_backtrack_norm {x y : Fin 7} (h : x - y = 2 ∨ x - y = 5) :
    2 < ‖direction x - direction y + direction x‖ := by
  have hy : direction y = direction x * direction (y - x) := by
    rw [← direction_add, add_comm x, sub_add_cancel]
  have hnorm : ‖direction x - direction y + direction x‖ = ‖2 - direction (y - x)‖ := by
    rw [hy, show direction x - direction x * direction (y - x) + direction x =
      direction x * (2 - direction (y - x)) by ring, norm_mul, norm_direction, one_mul]
  rw [hnorm, ← neg_sub x y]
  rcases h with h | h
  · rw [h, ← Complex.ofReal_ofNat, norm_real_sub_direction_neg, Complex.ofReal_ofNat]
    exact two_lt_norm_two_sub_zeta_sq
  · rw [h, show -(5 : Fin 7) = 2 by decide]
    exact two_lt_norm_two_sub_zeta_sq

private theorem possibleMiddle_of_neighbors {S : Finset (Fin 7)} {x y z : Fin 7}
    (hx : x ∈ S) (hz : z ∈ S)
    (hl : x - y = 1 ∨ x - y = 6 ∨ x - y = 2 ∨ x - y = 5)
    (hr : z - y = 1 ∨ z - y = 6 ∨ z - y = 2 ∨ z - y = 5)
    (hback : x = z → ¬ (x - y = 2 ∨ x - y = 5)) : possibleMiddle S y := by
  have hl' : y + (x - y) ∈ S := by simpa only [add_comm y, sub_add_cancel] using hx
  have hr' : y + (z - y) ∈ S := by simpa only [add_comm y, sub_add_cancel] using hz
  have hneg₁ : (6 : Fin 7) = -1 := by decide
  have hneg₂ : (5 : Fin 7) = -2 := by decide
  rcases hl with h | h | hl | hl
  · exact .inl (h ▸ hl')
  · exact .inr (.inl (by simpa only [h, hneg₁, ← sub_eq_add_neg] using hl'))
  all_goals
    rcases hr with h | h | hr | hr
    · exact .inl (h ▸ hr')
    · exact .inr (.inl (by simpa only [h, hneg₁, ← sub_eq_add_neg] using hr'))
  · exact False.elim (hback (sub_left_injective (hl.trans hr.symm)) (.inl hl))
  · exact .inr (.inr ⟨hl ▸ hl', by simpa only [hr, hneg₂, ← sub_eq_add_neg] using hr'⟩)
  · exact .inr (.inr ⟨hr ▸ hr', by simpa only [hl, hneg₂, ← sub_eq_add_neg] using hl'⟩)
  · exact False.elim (hback (sub_left_injective (hl.trans hr.symm)) (.inr hl))

private theorem re_mul_direction_eq (m y : Fin 7) :
    (direction (-m) * direction y).re = (direction (reflectionRepresentative m y)).re := by
  rw [← direction_add, add_comm, ← sub_eq_add_neg]
  rcases min_choice (y - m) (m - y) with h | h
  · rw [reflectionRepresentative, h]
  · rw [reflectionRepresentative, h, ← neg_sub y m, direction_neg, conj_re]

private theorem exists_two_projections_of_card_image_le_two {S : Finset (Fin 7)} {m : Fin 7}
    (hS : (S.image (reflectionRepresentative m)).card ≤ 2) :
    ∃ U : ℂ, U ≠ 0 ∧ ∃ a b : ℝ, ∀ j ∈ S,
      (U * direction j).re = a ∨ (U * direction j).re = b := by
  let T := S.image (reflectionRepresentative m)
  have hT : T.card ≤ 2 := hS
  have hcover : ∃ a b : Fin 7, T ⊆ {a, b} := by
    by_cases h₂ : T.card = 2
    · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.mp h₂
      exact ⟨a, b, hab.le⟩
    · obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.mp (by omega : T.card ≤ 1)
      exact ⟨a, a, by simpa using ha⟩
  obtain ⟨a, b, hab⟩ := hcover
  refine ⟨direction (-m), direction_ne_zero _, (direction a).re, (direction b).re, fun j hj ↦ ?_⟩
  have hmem : reflectionRepresentative m j ∈ T := Finset.mem_image.mpr ⟨j, hj, rfl⟩
  rw [re_mul_direction_eq]
  exact (show reflectionRepresentative m j = a ∨ _ = b by simpa using hab hmem).imp
    (congrArg fun x ↦ (direction x).re) (congrArg fun x ↦ (direction x).re)

private def latticeDirectionIndices : Finset (Fin 7) := {0, 1, 6, 4}

-- Check all subsets of at most four indices up to rotation and reflection.
set_option maxRecDepth 4096 in
private theorem card_le_four_reflection_or_normalizable :
    ∀ S : Finset (Fin 7), S.card ≤ 4 →
      (∃ m : Fin 7, (S.image (reflectionRepresentative m)).card ≤ 2) ∨
      ∃ m : Fin 7, (∀ j ∈ S, j - m ∈ latticeDirectionIndices) ∨
        ∀ j ∈ S, m - j ∈ latticeDirectionIndices := by
  decide +kernel

private theorem direction_mem_of_mem_latticeDirectionIndices {j : Fin 7}
    (hj : j ∈ latticeDirectionIndices) :
    direction j ∈ ({1, ζ, conj ζ, conj (ζ ^ 3)} : Set ℂ) := by
  simp only [latticeDirectionIndices, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · simp [direction]
  · simp [direction]
  · rw [show (6 : Fin 7) = -1 by decide, direction_neg]
    simp [direction]
  · rw [show (4 : Fin 7) = -3 by decide, direction_neg]
    simp [direction]

/-- A direction sequence using at most four seventh roots that admits no two-valued
real projection on its tail has a rotation or reflection into the lattice directions. -/
theorem exists_normalizing_direction_isometry {k : ℕ → Fin 7} (hcard : (Set.range k).ncard ≤ 4)
    (hproj : ¬ ∃ U : ℂ, U ≠ 0 ∧ ∃ a b : ℝ, ∀ i,
      (U * ζ ^ (k (i + 1) : ℕ)).re = a ∨ (U * ζ ^ (k (i + 1) : ℕ)).re = b) :
    ∃ F : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ i, F (ζ ^ (k i : ℕ)) ∈
      ({1, ζ, conj ζ, conj (ζ ^ 3)} : Set ℂ) := by
  let S := (Set.range k).toFinite.toFinset
  have hS : S.card ≤ 4 := by simpa only [S, ← Set.ncard_eq_toFinset_card] using hcard
  have hk (i : ℕ) : k i ∈ S := (Set.range k).toFinite.mem_toFinset.mpr (Set.mem_range_self i)
  rcases card_le_four_reflection_or_normalizable S hS with ⟨m, hm⟩ | ⟨m, hm⟩
  · obtain ⟨U, hU, a, b, hab⟩ := exists_two_projections_of_card_image_le_two hm
    exact (hproj ⟨U, hU, a, b, fun i ↦ hab _ (hk (i + 1))⟩).elim
  let rot := _root_.rotation ⟨direction (-m), mem_sphere_zero_iff_norm.mpr (norm_direction _)⟩
  have hrot (i : ℕ) : rot (ζ ^ (k i : ℕ)) = direction (k i - m) := by
    change direction (-m) * direction (k i) = direction (k i - m)
    rw [← direction_add, sub_eq_add_neg, add_comm]
  rcases hm with hm | hm
  · refine ⟨rot, fun i ↦ ?_⟩
    rw [hrot]
    exact direction_mem_of_mem_latticeDirectionIndices (hm _ (hk i))
  · refine ⟨rot.trans conjLIE, fun i ↦ ?_⟩
    rw [LinearIsometryEquiv.trans_apply, conjLIE_apply, hrot, ← direction_neg, neg_sub]
    exact direction_mem_of_mem_latticeDirectionIndices (hm _ (hk i))

/-- At or below the longest order-seven chord, a direction sequence using at most four
roots projects onto at most two values from its second direction onward if every
two-direction displacement is strictly shorter than the given bound. -/
theorem exists_two_direction_projections_of_lt {k : ℕ → Fin 7} {r : ℝ}
    (hcard : (Set.range k).ncard ≤ 4) (hr : r ≤ ‖1 - ζ ^ 3‖)
    (hne : ∀ i, k i ≠ k (i + 1))
    (hpair : ∀ i, ‖ζ ^ (k i : ℕ) - ζ ^ (k (i + 1) : ℕ)‖ < r)
    (htriple : ∀ i, ‖ζ ^ (k i : ℕ) - ζ ^ (k (i + 1) : ℕ) + ζ ^ (k (i + 2) : ℕ)‖ ≤ r) :
    ∃ U : ℂ, U ≠ 0 ∧ ∃ a b : ℝ, ∀ i,
      (U * ζ ^ (k (i + 1) : ℕ)).re = a ∨ (U * ζ ^ (k (i + 1) : ℕ)).re = b := by
  let S := (Set.range k).toFinite.toFinset
  have hS : S.card ≤ 4 := by simpa only [S, ← Set.ncard_eq_toFinset_card] using hcard
  have hk (i : ℕ) : k i ∈ S := (Set.range k).toFinite.mem_toFinset.mpr (Set.mem_range_self i)
  obtain ⟨m, hm⟩ := card_reflection_representatives S hS
  obtain ⟨U, hU, a, b, hab⟩ := exists_two_projections_of_card_image_le_two hm
  refine ⟨U, hU, a, b, fun i ↦ hab _ (Finset.mem_filter.mpr ⟨hk _, ?_⟩)⟩
  have hl := allowed_difference (hne i).symm (by
    rw [norm_sub_rev]
    exact (hpair i).trans_le hr)
  have hr' := allowed_difference (hne (i + 1)) ((hpair (i + 1)).trans_le hr)
  have hback (he : k i = k (i + 2)) (hd : k i - k (i + 1) = 2 ∨ k i - k (i + 1) = 5) :
      False := by
    have ht : ‖direction (k i) - direction (k (i + 1)) + direction (k (i + 2))‖ ≤ r := htriple i
    rw [← he] at ht
    exact ((two_lt_backtrack_norm hd).trans_le ht).not_ge
      (hr.trans norm_one_sub_zeta_cube_le_two)
  exact possibleMiddle_of_neighbors (hk i) (hk (i + 2)) hl hr' hback

/-- Below the longest order-seven chord, a direction sequence using at most four roots
projects onto at most two values from its second direction onward. -/
theorem exists_two_direction_projections {k : ℕ → Fin 7} {r : ℝ}
    (hcard : (Set.range k).ncard ≤ 4) (hr : r < ‖1 - ζ ^ 3‖)
    (hne : ∀ i, k i ≠ k (i + 1))
    (hpair : ∀ i, ‖ζ ^ (k i : ℕ) - ζ ^ (k (i + 1) : ℕ)‖ ≤ r)
    (htriple : ∀ i, ‖ζ ^ (k i : ℕ) - ζ ^ (k (i + 1) : ℕ) + ζ ^ (k (i + 2) : ℕ)‖ ≤ r) :
    ∃ U : ℂ, U ≠ 0 ∧ ∃ a b : ℝ, ∀ i,
      (U * ζ ^ (k (i + 1) : ℕ)).re = a ∨ (U * ζ ^ (k (i + 1) : ℕ)).re = b := by
  exact exists_two_direction_projections_of_lt hcard le_rfl hne
    (fun i ↦ (hpair i).trans_lt hr) (fun i ↦ (htriple i).trans hr.le)

end TDCSG.Seven

end

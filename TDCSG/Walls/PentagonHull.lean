/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.Decagon
public import Mathlib.Analysis.Convex.Combination

/-!
# The five supporting lines of the regular pentagon

The triangle from the origin to the opposite edge of a minimizing direction
contains every point satisfying the five supporting inequalities.
-/

@[expose] public section

open Complex
open scoped goldenRatio ComplexConjugate

namespace TDCSG.Five.Label

/-- Extremal scalar products between pentagon vertices. -/
theorem component_dir_bounds (i j : Fin 5) :
    -(φ / 2) ≤ (dir i * conj (dir j)).re ∧ (dir i * conj (dir j)).re ≤ 1 := by
  rw [dir_mul_conj_dir]
  generalize i - j = k
  fin_cases k <;>
    change -(φ / 2) ≤ (zeta ^ _).re ∧ (zeta ^ _).re ≤ 1 <;>
    norm_num [re_zeta, re_zeta_sq, re_zeta_pow_three, re_zeta_pow_four] <;>
    (try constructor) <;> linarith [Real.one_lt_goldenRatio, Real.goldenRatio_lt_two]

private theorem vertex_mem (i : Fin 5) : dir i ∈ convexHull ℝ (Set.range dir) :=
  subset_convexHull ℝ _ (Set.mem_range_self _)

theorem zero_mem_pentagon : (0 : ℂ) ∈ convexHull ℝ (Set.range dir) := by
  have hs : ∑ i, dir i = 0 := by
    rw [Fin.sum_univ_five, dir_zero, show dir 1 = zeta by simp [dir]]
    exact one_add_zeta_add
  have h := (convex_convexHull ℝ (Set.range dir)).sum_mem
    (t := Finset.univ) (w := fun _ : Fin 5 ↦ (1 : ℝ) / 5)
    (by intros; norm_num) (by norm_num) (fun i _ ↦ vertex_mem i)
  rwa [← Finset.smul_sum, hs, smul_zero] at h

private theorem triangle_mem {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (i j : Fin 5) : a • dir i + b • dir j ∈ convexHull ℝ (Set.range dir) := by
  have h := (convex_convexHull ℝ (Set.range dir)).sum_mem
    (t := Finset.univ) (w := ![a, b, 1 - (a + b)]) (z := ![dir i, dir j, 0])
    (by
      intro k _
      fin_cases k
      · exact ha
      · exact hb
      · exact sub_nonneg.mpr hab)
    (by rw [Fin.sum_univ_three]; simp)
    (by
      intro k _
      fin_cases k
      · exact vertex_mem i
      · exact vertex_mem j
      · exact zero_mem_pentagon)
  simpa [Fin.sum_univ_three] using h

private noncomputable def coord (z : ℂ) (i : Fin 5) := (z * conj (dir i)).re

private theorem coord_linear (a b : ℝ) (x y : ℂ) (i : Fin 5) :
    coord (a • x + b • y) i = a * coord x i + b * coord y i := by
  simp only [coord, add_mul, smul_mul_assoc, add_re, smul_re, smul_eq_mul]

private theorem coord_ext {x y : ℂ} (i : Fin 5) (hx : coord x i = coord y i)
    (hy : coord x (i + 1) = coord y (i + 1)) : x = y := by
  have hi : zeta.im ≠ 0 := by
    intro h
    have he := conj_eq_iff_im.mpr h
    rw [conj_zeta] at he
    have h41 : (4 : ℕ) = 1 := isPrimitiveRoot_zeta.pow_inj (by decide) (by decide)
      (he.trans (pow_one _).symm)
    contradiction
  unfold coord at hx hy
  rw [dir_add, show dir 1 = zeta by simp [dir], map_mul, ← mul_assoc, ← mul_assoc,
    mul_re, mul_re (y * _), conj_im] at hy
  apply mul_right_cancel₀ (show conj (dir i) ≠ 0 by simp [dir_ne_zero])
  apply Complex.ext hx
  apply mul_right_cancel₀ hi
  rw [hx] at hy
  linarith

private theorem coord_pair (z : ℂ) (i : Fin 5) :
    coord z (i + 1) + coord z (i + 4) = (φ - 1) * coord z i := by
  have h : dir 1 + dir 4 = ((φ - 1 : ℝ) : ℂ) := by
    rw [ofReal_sub, ofReal_one, show dir 1 = zeta by simp [dir]]
    exact zeta_add_zeta_pow_four
  unfold coord
  rw [← add_re, ← mul_add, ← map_add, dir_add, dir_add, ← mul_add, h, map_mul,
    conj_ofReal, ← mul_assoc, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, mul_comm]

private theorem coord_triangle (a b : ℝ) (i : Fin 5) :
    coord (a • dir (i + 2) + b • dir (i + 3)) i = -(φ / 2) * (a + b) ∧
    coord (a • dir (i + 2) + b • dir (i + 3)) (i + 1) =
      (2 * φ - 1) / 2 * a - φ / 2 * (a + b) := by
  rw [coord_linear, coord_linear]
  unfold coord
  simp only [dir_mul_conj_dir, add_sub_cancel_left, add_sub_add_left_eq_sub,
    show (2 : Fin 5) - 1 = 1 by decide, show (3 : Fin 5) - 1 = 2 by decide,
    show dir 2 = zeta ^ 2 by rfl, show dir 3 = zeta ^ 3 by rfl,
    show dir 1 = zeta by simp [dir], re_zeta, re_zeta_sq, re_zeta_pow_three]
  constructor <;> ring

private theorem mem_of_min_coord {z : ℂ} (i : Fin 5) (hi : -(φ / 2) ≤ coord z i)
    (hm : ∀ j, coord z i ≤ coord z j) : z ∈ convexHull ℝ (Set.range dir) := by
  let d := (2 * φ - 1) / 2
  have hd : 0 < d := by unfold d; linarith [Real.one_lt_goldenRatio]
  let a := (coord z (i + 1) - coord z i) / d
  let b := (coord z (i + 4) - coord z i) / d
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr (hm _)) hd.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr (hm _)) hd.le
  have he : -(φ / 2) * (a + b) = coord z i := by
    unfold a b
    rw [← add_div, ← mul_div_assoc, div_eq_iff hd.ne']
    unfold d
    linear_combination -φ / 2 * coord_pair z i - coord z i / 2 * Real.goldenRatio_sq
  have hab : a + b ≤ 1 := by
    apply le_of_mul_le_mul_left _ Real.goldenRatio_pos
    linarith
  have hz : a • dir (i + 2) + b • dir (i + 3) = z := by
    obtain ⟨h₁, h₂⟩ := coord_triangle a b i
    apply coord_ext i (h₁.trans he)
    have h : d * a = coord z (i + 1) - coord z i := mul_div_cancel₀ _ hd.ne'
    unfold d at h
    linarith
  exact hz ▸ triangle_mem ha hb hab (i + 2) (i + 3)

/-- Five closed half-planes cut out the regular pentagon. -/
theorem mem_pentagon_iff {z : ℂ} :
    z ∈ convexHull ℝ (Set.range dir) ↔ ∀ i : Fin 5, -(φ / 2) ≤ (z * conj (dir i)).re := by
  constructor
  · intro hz i
    suffices convexHull ℝ (Set.range dir) ⊆ {x | -(φ / 2) ≤ coord x i} from this hz
    apply convexHull_min
    · rintro _ ⟨j, rfl⟩
      exact (component_dir_bounds j i).1
    · intro x hx y hy a b ha hb hab
      change -(φ / 2) ≤ coord x i at hx
      change -(φ / 2) ≤ coord y i at hy
      change -(φ / 2) ≤ coord (a • x + b • y) i
      rw [coord_linear]
      exact le_trans (by rw [← add_mul, hab, one_mul])
        (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb))
  · intro hz
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (coord z) Finset.univ_nonempty
    exact mem_of_min_coord i (hz i) (fun j ↦ hi j (Finset.mem_univ _))

end TDCSG.Five.Label

end

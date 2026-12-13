/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.RhombRadius
public import TDCSG.Walls.RhombStar
public import TDCSG.CriticalRadius.Five

/-!
# A sharp hole in every thick rhomb

The circumcentre of the triangle cut off by the short diagonal is exactly
the inverse golden ratio from its three corners. No other tile contributes
a nearer vertex.
-/

@[expose] public section

open Complex Metric
open scoped goldenRatio ComplexConjugate Real

namespace TDCSG.Five.Label

private theorem dot_next (i : Fin 5) :
    (dir i * conj (dir (i + 1))).re = (φ - 1) / 2 := by
  rw [dir_mul_conj_dir, show i - (i + 1) = 4 by
    rw [← sub_sub, sub_self]; rfl]
  exact re_zeta_pow_four

private theorem dot_prev (i : Fin 5) :
    (dir (i + 1) * conj (dir i)).re = (φ - 1) / 2 := by
  rw [dir_mul_conj_dir, add_sub_cancel_left, show dir 1 = zeta by simp [dir], re_zeta]

private theorem next_ne (i : Fin 5) : i ≠ i + 1 := by simp

private theorem solve_components (i : Fin 5) {s t R : ℝ} (hs : |s| ≤ R) (ht : |t| ≤ R) :
    ∃ a b : ℝ, |a| ≤ 2 * R ∧ |b| ≤ 2 * R ∧
      ((a • dir i + b • dir (i + 1)) * conj (dir i)).re = s ∧
      ((a • dir i + b • dir (i + 1)) * conj (dir (i + 1))).re = t := by
  let d := (φ - 1) / 2
  have hd : 0 < d := by unfold d; linarith [Real.one_lt_goldenRatio]
  have hd' : d < 1 / 2 := by unfold d; linarith [Real.goldenRatio_lt_two]
  have hn : (3 : ℝ) / 4 ≤ 1 - d ^ 2 := by nlinarith
  have hp : 0 < 1 - d ^ 2 := by linarith
  have hr : 0 ≤ R := (abs_nonneg _).trans hs
  have bound {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
      |(x - d * y) / (1 - d ^ 2)| ≤ 2 * R := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hd]
    nlinarith [mul_le_mul_of_nonneg_left hy hd.le, mul_le_mul_of_nonneg_left hn hr]
  refine ⟨_, _, bound hs ht, bound ht hs, ?_, ?_⟩
  all_goals
    rw [add_mul, add_re, smul_mul_assoc, smul_mul_assoc, smul_re, smul_re,
      smul_eq_mul, smul_eq_mul, mul_conj', norm_dir, ofReal_one, one_pow, one_re]
    first | rw [dot_next] | rw [dot_prev]
    rw [show (φ - 1) / 2 = d from rfl]
    field_simp
    ring

private theorem height_error (u : ℂ) (i : Fin 5) :
    |(⌈gridHeight u 0 i⌉ : ℤ) - gridHeight u 0 i| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.le_ceil _))]
  linarith [Int.ceil_lt_add_one (gridHeight u 0 i)]

private theorem bounded_crossing (u : ℂ) :
    ∃ x : ℂ, ‖x‖ ≤ 4 ∧ (∃ m : ℤ, gridHeight u x 0 = m) ∧ (∃ n : ℤ, gridHeight u x 1 = n) := by
  obtain ⟨a, b, ha, hb, hs, ht⟩ := solve_components 0 (height_error u 0) (height_error u 1)
  let x := a • dir 0 + b • dir (0 + 1)
  refine ⟨x, ?_, ⟨⌈gridHeight u 0 0⌉, ?_⟩, ⟨⌈gridHeight u 0 1⌉, ?_⟩⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_dir, norm_dir, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  · change (x * conj (dir 0)).re = _ at hs
    rw [gridHeight, hs]
    simp [gridHeight]
  · change (x * conj (dir 1)).re = _ at ht
    rw [gridHeight, ht]
    simp [gridHeight]

/-- Every generic window contains a thick rhomb near the origin. -/
theorem GenericShift.exists_thick {u : ℂ} (hu : GenericShift u) :
    ∃ z : ℂ, ‖z‖ ≤ 15 ∧ rhombVertices z 0 1 ⊆ penroseWindow u := by
  obtain ⟨x, hx, hp, hq⟩ := bounded_crossing u
  let a : Label := fun i ↦ ⌈gridHeight u x i⌉
  obtain ⟨ha, he⟩ := hu.crossing_vertices (by decide : (0 : Fin 5) ≠ 1) hp hq
  refine ⟨proj a, ?_, ?_⟩
  · have hb : ‖proj a - 5 / 2 * x‖ ≤ 5 := ha.norm_proj_sub_le
    have hn := norm_le_norm_sub_add (proj a) (5 / 2 * x)
    rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_ofNat] at hn
    linarith
  · rw [← he]
    rintro _ ⟨b, hb, rfl⟩
    exact hu.proj_mem_penroseWindow hb

/-- The same bounded search region supplies a thick rhomb for either one-sided limit. -/
theorem penroseSide_exists_thick (k : ℕ) :
    ∃ z : ℂ, ‖z‖ ≤ 15 ∧ rhombVertices z 0 1 ⊆ penroseSide k := by
  obtain ⟨u, hu, he⟩ := exists_generic_penroseSide k 17
  obtain ⟨z, hz, hs⟩ := hu.exists_thick
  refine ⟨z, hz, fun p hp ↦ ((Set.ext_iff.mp he p).mpr ⟨hs hp, ?_⟩).1⟩
  have ht := mem_closedBall.mp (gridRhomb_subset_closedBall z 0 1 (subset_convexHull ℝ _ hp))
  rw [mem_closedBall, dist_zero_right]
  rw [dist_eq_norm] at ht
  linarith [norm_le_norm_sub_add p z]

private theorem two_thirds : φ - 1 < 2 / 3 := by
  nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]

private theorem coordinates {p : ℂ} (hp : ‖p‖ < φ - 1) (i : Fin 5) :
    ∃ a b : ℝ, |a| ≤ 4 / 3 ∧ |b| ≤ 4 / 3 ∧ p = a • dir i + b • dir (i + 1) := by
  have h (j : Fin 5) : |(p * conj (dir j)).re| ≤ 2 / 3 := by
    apply (abs_re_le_norm _).trans
    rw [norm_mul, norm_conj, norm_dir, mul_one]
    exact (hp.trans two_thirds).le
  obtain ⟨a, b, ha, hb, hi, hj⟩ := solve_components i (h i) (h (i + 1))
  refine ⟨a, b, by linarith, by linarith, ?_⟩
  exact (gridHeight_pair_injective (u := 0) (x' := p) (next_ne i)
    (congrArg (· - _) hi) (congrArg (· - _) hj)).symm

private theorem point_mem (z : ℂ) (i j : Fin 5) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    z + a • dir i + b • dir j ∈ gridRhomb z i j := by
  have add {x d : ℂ} {t : ℝ} (hx : x ∈ gridRhomb z i j) (hd : x + d ∈ gridRhomb z i j)
      (ht : t ∈ Set.Icc (0 : ℝ) 1) : x + t • d ∈ gridRhomb z i j := by
    have he := convex_convexHull ℝ (rhombVertices z i j) hx hd
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    rwa [sub_smul, one_smul, smul_add, ← add_assoc, sub_add_cancel] at he
  have corner {x : ℂ} (h : x ∈ rhombVertices z i j) : x ∈ gridRhomb z i j :=
    subset_convexHull ℝ _ h
  apply add _ _ hb
  · apply add _ _ ha <;> apply corner <;> simp [rhombVertices]
  · rw [add_right_comm]
    apply add _ _ ha <;> apply corner <;> simp [rhombVertices, add_right_comm z (dir j)]

private theorem quarter_mem (z : ℂ) (i : Fin 5) {p : ℂ} (hp : ‖p‖ < φ - 1) :
    z + (φ + 1)⁻¹ • (dir i + dir (i + 1)) + (1 / 4 : ℝ) • p ∈ gridRhomb z i (i + 1) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := coordinates hp i
  have bound {s : ℝ} (hs : |s| ≤ 4 / 3) :
      (φ + 1)⁻¹ + 1 / 4 * s ∈ Set.Icc (0 : ℝ) 1 := by
    have hp : 0 < φ + 1 := by linarith [Real.goldenRatio_pos]
    have hl : 1 / 3 ≤ (φ + 1)⁻¹ := by
      rw [← one_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hp]
      linarith [Real.goldenRatio_lt_two]
    have hh : (φ + 1)⁻¹ ≤ 1 / 2 := by
      rw [← one_div, div_le_div_iff₀ hp (by norm_num : (0 : ℝ) < 2)]
      linarith [Real.one_lt_goldenRatio]
    constructor <;> linarith [abs_le.mp hs]
  convert point_mem z i (i + 1) (bound ha) (bound hb) using 1
  simp only [add_smul, smul_add, smul_smul]
  abel

private theorem corner_bound (z : ℂ) (i : Fin 5) :
    let c := z + (φ + 1)⁻¹ • (dir i + dir (i + 1))
    ‖c - z‖ = φ - 1 ∧ ∀ p ∈ rhombVertices z i (i + 1), φ - 1 ≤ ‖c - p‖ := by
  let d := (φ + 1)⁻¹ • (dir i + dir (i + 1))
  obtain ⟨hd, h₁, h₂⟩ := circumcenter_dist (norm_dir i) (norm_dir (i + 1)) (dot_next i)
  have he : dir i + dir (i + 1) - d = φ • d := by
    have hp : φ + 1 ≠ 0 := by linarith [Real.goldenRatio_pos]
    rw [sub_eq_iff_eq_add, show φ • d + d = (φ + 1) • d by rw [add_smul, one_smul]]
    exact (smul_inv_smul₀ hp _).symm
  have ho : ‖dir i + dir (i + 1) - d‖ = 1 := by
    rw [he, norm_smul, Real.norm_of_nonneg Real.goldenRatio_pos.le, show ‖d‖ = _ from hd]
    nlinarith [Real.goldenRatio_sq]
  change ‖z + d - z‖ = _ ∧ ∀ p ∈ _, φ - 1 ≤ ‖z + d - p‖
  refine ⟨by rw [add_sub_cancel_left]; exact hd, fun p hp ↦ ?_⟩
  simp only [rhombVertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · rw [add_sub_cancel_left]; exact hd.ge
  · rw [norm_sub_rev, add_sub_add_left_eq_sub]; exact h₁.ge
  · rw [norm_sub_rev, add_sub_add_left_eq_sub]; exact h₂.ge
  · rw [norm_sub_rev, add_assoc, add_sub_add_left_eq_sub, ho]
    linarith [Real.goldenRatio_lt_two]

/-- The thick triangle's circumcentre is a hole even when all other vertices
of the tiling are included. -/
theorem RhombTiling.thick_hole {S : Set ℂ} (h : RhombTiling S) {z : ℂ} {i : Fin 5}
    (ht : rhombVertices z i (i + 1) ⊆ S) :
    ∃ x : ℂ, (∃ p ∈ S, ‖x - p‖ = φ - 1) ∧ ∀ p ∈ S, φ - 1 ≤ ‖x - p‖ := by
  let c := z + (φ + 1)⁻¹ • (dir i + dir (i + 1))
  have hc := corner_bound z i
  refine ⟨c, ⟨z, ht (by simp [rhombVertices]), hc.1⟩, fun p hp ↦ ?_⟩
  by_cases hm : p ∈ gridRhomb z i (i + 1)
  · exact hc.2 p (by rw [← h.corners z i _ (next_ne i) ht]; exact ⟨hp, hm⟩)
  by_contra! hlt
  have hp' : ‖p - c‖ < φ - 1 := by rwa [norm_sub_rev]
  have hq := quarter_mem z i hp'
  have hs := h.separated_from_tile hp ⟨z, i, i + 1, next_ne i, ht, rfl⟩ hm hq
  change (1 : ℝ) / 2 ≤ ‖c + (1 / 4 : ℝ) • (p - c) - p‖ at hs
  rw [show c + (1 / 4 : ℝ) • (p - c) - p = (3 / 4 : ℝ) • (c - p) by module,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)] at hs
  linarith [two_thirds]

theorem GenericShift.hole {u : ℂ} (hu : GenericShift u) :
    ∃ x : ℂ, (∃ p ∈ penroseWindow u, ‖x - p‖ = φ - 1) ∧
      ∀ p ∈ penroseWindow u, φ - 1 ≤ ‖x - p‖ := by
  obtain ⟨z, -, hz⟩ := hu.exists_thick
  exact hu.rhombTiling.thick_hole (i := 0) hz

theorem penroseSide_hole (k : ℕ) :
    ∃ x : ℂ, (∃ p ∈ penroseSide k, ‖x - p‖ = φ - 1) ∧
      ∀ p ∈ penroseSide k, φ - 1 ≤ ‖x - p‖ := by
  obtain ⟨z, -, hz⟩ := penroseSide_exists_thick k
  exact (penroseSide_rhombTiling k).thick_hole (i := 0) hz

/-- Every unit rhomb tiling containing a thick rhomb has the same exact
covering radius. -/
theorem RhombTiling.cover_iff {S : Set ℂ} (h : RhombTiling S) {z : ℂ} {i : Fin 5}
    (ht : rhombVertices z i (i + 1) ⊆ S) (R : ℝ) :
    (∀ x : ℂ, ∃ p ∈ S, ‖x - p‖ ≤ R) ↔ φ - 1 ≤ R := by
  constructor
  · intro hc
    obtain ⟨x, -, hx⟩ := h.thick_hole ht
    obtain ⟨p, hp, hh⟩ := hc x
    exact (hx p hp).trans hh
  · intro hr x
    obtain ⟨p, hp, hh⟩ := h.cover x
    exact ⟨p, hp, hh.trans hr⟩

theorem GenericShift.cover_iff {u : ℂ} (hu : GenericShift u) (R : ℝ) :
    (∀ x : ℂ, ∃ p ∈ penroseWindow u, ‖x - p‖ ≤ R) ↔ φ - 1 ≤ R := by
  obtain ⟨z, -, hz⟩ := hu.exists_thick
  exact hu.rhombTiling.cover_iff (i := 0) hz R

theorem penroseSide_cover_iff (k : ℕ) (R : ℝ) :
    (∀ x : ℂ, ∃ p ∈ penroseSide k, ‖x - p‖ ≤ R) ↔ φ - 1 ≤ R := by
  obtain ⟨z, -, hz⟩ := penroseSide_exists_thick k
  exact (penroseSide_rhombTiling k).cover_iff (i := 0) hz R

/-- The raw exterior coordinates space neighbouring vertices two units apart. -/
theorem penroseSide_double_cover_iff (k : ℕ) (R : ℝ) :
    (∀ x : ℂ, ∃ p ∈ penroseSide k, ‖x - 2 * p‖ ≤ R) ↔ 2 * (φ - 1) ≤ R := by
  rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 2), ← penroseSide_cover_iff k]
  constructor
  · intro h x
    obtain ⟨p, hp, hh⟩ := h (2 * x)
    rw [← mul_sub, norm_mul, Complex.norm_ofNat] at hh
    exact ⟨p, hp, (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mpr hh⟩
  · intro h x
    obtain ⟨p, hp, hh⟩ := h (x / 2)
    refine ⟨p, hp, ?_⟩
    rw [show x - 2 * p = 2 * (x / 2 - p) by ring, norm_mul, Complex.norm_ofNat]
    exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mp hh

theorem double_cover_lt_critical : 2 * (φ - 1) < √(3 + φ) := by
  have h : 2 < √(3 + φ) := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [Real.one_lt_goldenRatio]
  linarith [Real.goldenRatio_lt_two]

theorem finite_GG_double_cover : Finite (GG 5 5 (2 * (φ - 1)) (2 * (φ - 1))) :=
  (CriticalRadius.finite_GG_five_iff _).mpr double_cover_lt_critical

end TDCSG.Five.Label

end

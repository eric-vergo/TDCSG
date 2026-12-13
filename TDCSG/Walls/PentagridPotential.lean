/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.Pentagrid

/-!
# Supporting slopes of the pentagrid potential

At each point the projected closed-strip labels are the active slopes of a
convex piecewise affine function. Their convex hull is the dual cell.
-/

@[expose] public section

open Complex Filter Topology
open scoped ComplexConjugate

namespace TDCSG.Five.Label

/-- The cell dual to a grid point, including all of its faces. -/
noncomputable def dualCell (u x : ℂ) : Set ℂ :=
  convexHull ℝ {z | ∃ a : Label, GridClosed u x a ∧ proj a = z}

/-- A point lying on grid lines of two different families. -/
def GridCrossing (u x : ℂ) : Prop :=
  ∃ i j : Fin 5, i ≠ j ∧ (∃ m : ℤ, gridHeight u x i = m) ∧
    (∃ n : ℤ, gridHeight u x j = n)


theorem gridClosed_ceil (u x : ℂ) : GridClosed u x (fun i ↦ ⌈gridHeight u x i⌉) := by
  intro i
  exact ⟨by linarith [Int.ceil_lt_add_one (gridHeight u x i)], Int.le_ceil _⟩

theorem gridClosed_finite (u x : ℂ) : {a : Label | GridClosed u x a}.Finite := by
  refine (Set.Finite.pi' fun i ↦
    Set.finite_Icc ⌈gridHeight u x i⌉ ⌊gridHeight u x i + 1⌋).subset ?_
  intro a ha i
  exact ⟨Int.ceil_le.mpr (ha i).2, Int.le_floor.mpr (by linarith [(ha i).1])⟩

/-- The physical projection of each incident label is within five of the scaled point. -/
theorem GridClosed.norm_proj_sub_le {u x : ℂ} {a : Label} (ha : GridClosed u x a) :
    ‖proj a - 5 / 2 * x‖ ≤ 5 := by
  rw [← realProj_gridHeight u x, proj_apply, realProj, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum
    (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ ?_) (by norm_num))
  rw [← sub_mul, norm_mul, norm_dir, mul_one, ← ofReal_intCast, ← ofReal_sub, norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (ha i).2)]
  linarith [(ha i).1]

/-- Nearby grid points can lose incident labels but cannot acquire new ones. -/
theorem eventually_gridClosed (u x : ℂ) :
    ∀ᶠ z in 𝓝 x, ∀ a : Label, GridClosed u z a → GridClosed u x a := by
  have he : ∀ᶠ z in 𝓝 x, ∀ i, (⌈gridHeight u x i⌉ : ℝ) - 1 < gridHeight u z i ∧
      gridHeight u z i < (⌊gridHeight u x i⌋ : ℝ) + 1 := by
    apply eventually_all.mpr
    intro i
    have ht : ContinuousAt (fun z ↦ gridHeight u z i) x := by unfold gridHeight; fun_prop
    exact ht.eventually (Ioo_mem_nhds (by linarith [Int.ceil_lt_add_one (gridHeight u x i)])
      (Int.lt_floor_add_one _))
  filter_upwards [he] with z hz a ha i
  have hlo : ⌈gridHeight u x i⌉ - 1 < a i := by
    exact_mod_cast (hz i).1.trans_le (ha i).2
  have hhi : a i - 1 < ⌊gridHeight u x i⌋ + 1 := by
    exact_mod_cast (ha i).1.trans_lt (hz i).2
  exact ⟨by exact_mod_cast (Int.le_floor.mp
    (show a i - 1 ≤ ⌊gridHeight u x i⌋ by omega)), Int.ceil_le.mp (by omega)⟩

/-- A single strip contributes an affine function of its height. -/
noncomputable def gridStripPlane (n : ℤ) (t : ℝ) : ℝ := n * t - n * ((n : ℝ) - 1) / 2

private theorem line_le (t : ℝ) (n : ℤ) :
    gridStripPlane n t ≤ gridStripPlane ⌈t⌉ t ∧
      (gridStripPlane n t = gridStripPlane ⌈t⌉ t ↔ n - (1 : ℝ) ≤ t ∧ t ≤ n) := by
  have hlo := Int.le_ceil t
  have hhi := Int.ceil_lt_add_one t
  have hdiff : gridStripPlane ⌈t⌉ t - gridStripPlane n t =
      ((⌈t⌉ : ℝ) - n) * (2 * t - ⌈t⌉ - n + 1) / 2 := by unfold gridStripPlane; ring
  rcases lt_trichotomy n ⌈t⌉ with h | rfl | h
  · have hn : (n : ℝ) + 1 ≤ ⌈t⌉ := by exact_mod_cast (show n + 1 ≤ ⌈t⌉ by omega)
    have hp : 0 < gridStripPlane ⌈t⌉ t - gridStripPlane n t := by
      rw [hdiff]
      exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
    exact ⟨by linarith, iff_of_false (by linarith) (fun hh ↦ by linarith [hh.2])⟩
  · exact ⟨le_rfl, iff_of_true rfl ⟨by linarith, hlo⟩⟩
  · have hn : (⌈t⌉ : ℝ) + 1 ≤ n := by exact_mod_cast (show ⌈t⌉ + 1 ≤ n by omega)
    have hp : 0 ≤ gridStripPlane ⌈t⌉ t - gridStripPlane n t := by
      rw [hdiff]
      exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (by norm_num)
    refine ⟨by linarith, ?_⟩
    rw [eq_comm, ← sub_eq_zero, hdiff, div_eq_zero_iff, mul_eq_zero]
    constructor
    · rintro ((h | h) | h) <;> constructor <;> linarith
    · intro hh
      exact Or.inl (Or.inr (by linarith [hh.1]))

/-- The affine function encoded by a label. -/
noncomputable def gridPlane (u : ℂ) (a : Label) (x : ℂ) : ℝ :=
  ∑ i, gridStripPlane (a i) (gridHeight u x i)

/-- The upper envelope of the label planes. -/
noncomputable def gridPotential (u x : ℂ) : ℝ :=
  gridPlane u (fun i ↦ ⌈gridHeight u x i⌉) x

theorem gridPlane_le (u x : ℂ) (a : Label) : gridPlane u a x ≤ gridPotential u x :=
  Finset.sum_le_sum fun _ _ ↦ (line_le _ _).1

theorem gridPlane_eq_iff {u x : ℂ} {a : Label} :
    gridPlane u a x = gridPotential u x ↔ GridClosed u x a := by
  unfold gridPotential gridPlane
  rw [Finset.sum_eq_sum_iff_of_le (fun i _ ↦ (line_le _ _).1)]
  simp only [Finset.mem_univ, forall_true_left, (line_le _ _).2, GridClosed]

theorem gridPlane_sub (u x z : ℂ) (a : Label) :
    gridPlane u a z - gridPlane u a x = ((z - x) * conj (proj a)).re := by
  rw [gridPlane, gridPlane, ← Finset.sum_sub_distrib, proj_apply, map_sum, Finset.mul_sum,
    re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, map_intCast, mul_left_comm, mul_re, intCast_re, intCast_im, zero_mul,
    sub_zero, sub_mul, sub_re]
  unfold gridStripPlane gridHeight
  ring

/-- The tangent determined by an incident label is exact precisely on its closed strips. -/
theorem GridClosed.support {u x : ℂ} {a : Label} (ha : GridClosed u x a) (z : ℂ) :
    ((z - x) * conj (proj a)).re ≤ gridPotential u z - gridPotential u x ∧
      (((z - x) * conj (proj a)).re = gridPotential u z - gridPotential u x ↔
        GridClosed u z a) := by
  rw [← gridPlane_sub u, gridPlane_eq_iff.mpr ha, sub_le_sub_iff_right,
    sub_left_inj, gridPlane_eq_iff]
  exact ⟨gridPlane_le _ _ _, Iff.rfl⟩

/-- Locally every increment is given by a slope active at the base point. -/
theorem eventually_gridPotential_sub (u x : ℂ) :
    ∀ᶠ z in 𝓝 x, ∃ a : Label, GridClosed u x a ∧
      gridPotential u z - gridPotential u x = ((z - x) * conj (proj a)).re := by
  filter_upwards [eventually_gridClosed u x] with z hz
  have ha := hz _ (gridClosed_ceil u z)
  exact ⟨_, ha, ((ha.support z).2.mpr (gridClosed_ceil u z)).symm⟩

theorem continuous_gridPotential (u : ℂ) : Continuous (gridPotential u) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : ∀ᶠ z in 𝓝 x, ∀ a ∈ {a : Label | GridClosed u x a},
      |((z - x) * conj (proj a)).re| < ε := by
    apply (eventually_all_finite (gridClosed_finite u x)).mpr
    intro a _
    have ht : ContinuousAt (fun z ↦ |((z - x) * conj (proj a)).re|) x := by fun_prop
    exact ht.eventually (gt_mem_nhds (by simpa))
  filter_upwards [eventually_gridPotential_sub u x, he] with z hz h
  obtain ⟨a, ha, heq⟩ := hz
  rw [Real.dist_eq, heq]
  exact h a ha

end TDCSG.Five.Label

end

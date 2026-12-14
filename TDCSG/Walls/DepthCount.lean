/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.DepthWindow
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real

/-!
# Quadratic growth of the local depth image

The count uses distinct physical points. A half-size disk is covered by
small disks around endpoints. Smaller disjoint disks give the upper bound.
-/

public section

open Filter MeasureTheory Metric Set
open scoped Real

namespace TDCSG.Five

open Label

private theorem disk_area (x : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (closedBall x t) = t ^ 2 * π := by
  simp [Measure.real, ENNReal.toReal_ofReal ht]

private theorem cover_area (s : Finset ℂ) {t ρ : ℝ} (ht : 0 ≤ t) (hρ : 0 ≤ ρ)
    (h : ∀ x : ℂ, ‖x‖ ≤ ρ → ∃ y ∈ s, dist x y ≤ t) :
    ρ ^ 2 ≤ s.card * t ^ 2 := by
  have hs : closedBall (0 : ℂ) ρ ⊆ ⋃ y ∈ s, closedBall y t := by
    intro x hx
    obtain ⟨y, hy, he⟩ := h x (by simpa using hx)
    exact mem_biUnion hy (mem_closedBall.mpr he)
  have hf : volume (⋃ y ∈ s, closedBall y t) ≠ ⊤ :=
    (measure_biUnion_lt_top s.finite_toSet fun _ _ ↦ measure_closedBall_lt_top).ne
  have he := (measureReal_mono hs hf).trans
    (measureReal_biUnion_finset_le s fun y ↦ closedBall y t)
  rw [disk_area _ hρ] at he
  simp only [disk_area _ ht, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at he
  exact le_of_mul_le_mul_right he Real.pi_pos

private theorem pack_area (s : Finset ℂ) {t ρ : ℝ} (ht : 0 ≤ t) (hρ : 0 ≤ ρ)
    (hs : ∀ y ∈ s, ‖y‖ ≤ ρ)
    (hd : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2 * t < dist x y) :
    s.card * t ^ 2 ≤ (ρ + t) ^ 2 := by
  have h : (⋃ y ∈ s, closedBall y t) ⊆ closedBall (0 : ℂ) (ρ + t) := by
    intro x hx
    obtain ⟨y, hy, he⟩ := mem_iUnion₂.mp hx
    rw [mem_closedBall, dist_zero_right]
    rw [mem_closedBall, dist_eq_norm] at he
    linarith [norm_sub_norm_le x y, hs y hy]
  have hd' : PairwiseDisjoint (↑s : Set ℂ) (fun y ↦ closedBall y t) := by
    intro x hx y hy hne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hxz := mem_closedBall.mp hz
    rw [dist_comm] at hxz
    exact (hd x hx y hy hne).not_ge (by
      linarith [dist_triangle x z y, mem_closedBall.mp hz'])
  have he := measureReal_mono (μ := volume) h (measure_closedBall_lt_top.ne)
  rw [measureReal_biUnion_finset hd' (fun _ _ ↦ measurableSet_closedBall)
    (fun _ _ ↦ measure_closedBall_lt_top.ne), disk_area _ (add_nonneg hρ ht)] at he
  simp only [disk_area _ ht, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at he
  exact le_of_mul_le_mul_right he Real.pi_pos

/-- Every fixed smaller central disk contains quadratically many distinct endpoints
by signed depth n. There is no filtering by affine class or tiling membership. -/
theorem depthImage_quadratic {r ρ : ℝ} (hρ : 0 < ρ) (hr : ρ < r - criticalRadius 5) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      a * (n : ℝ) ^ 2 ≤ ((depthImage r n ∩ closedBall 0 ρ).ncard : ℝ) ∧
        ((depthImage r n ∩ closedBall 0 ρ).ncard : ℝ) ≤ b * (n : ℝ) ^ 2 := by
  obtain ⟨D, hD, h⟩ := depthImage_coverage (ρ := ρ / 2) (r := r) (by positivity) (by linarith)
  let d := shortChord / 6
  have hd : 0 < d := div_pos shortChord_pos (by norm_num)
  refine ⟨(ρ / 2) ^ 2 / D ^ 2, (ρ + d) ^ 2 / d ^ 2, by positivity, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (D / (ρ / 2)))]
    with n hn hn₁ hnD
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hf := (finite_depthImage r n).inter_of_left (closedBall 0 ρ)
  rw [ncard_eq_toFinset_card _ hf]
  let s := hf.toFinset
  have hs (x : ℂ) : x ∈ s ↔ x ∈ depthImage r n ∧ ‖x‖ ≤ ρ := by
    simp [s]
  constructor
  · have hb : D / n ≤ ρ / 2 := by
      rw [div_le_iff₀ hn₀, mul_comm]
      exact (div_le_iff₀ (by positivity)).mp hnD
    have he : (ρ / 2) ^ 2 ≤ s.card * (D / n) ^ 2 := by
      apply cover_area s (by positivity) (by positivity)
      intro x hx
      obtain ⟨u, -, hu, hu'⟩ := hn x hx
      refine ⟨_, (hs _).mpr ⟨hu, ?_⟩, hu'⟩
      rw [dist_comm, dist_eq_norm] at hu'
      linarith [norm_sub_norm_le (2 * proj u) x]
    rw [div_pow D, ← mul_div_assoc, le_div_iff₀ (by positivity)] at he
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact he
  · have he : s.card * (d / n) ^ 2 ≤ (ρ + d / n) ^ 2 := by
      apply pack_area s (by positivity) hρ.le (fun x hx ↦ ((hs x).mp hx).2)
      intro x hx y hy hne
      have hd' := depthImage_separation ((hs x).mp hx).1 ((hs y).mp hy).1 hne
      rw [← mul_div_assoc, div_lt_iff₀ hn₀]
      unfold d
      linarith [shortChord_pos]
    have hb : d / n ≤ d := div_le_self hd.le hn'
    have he' := he.trans (pow_le_pow_left₀ (by positivity) (add_le_add_right hb ρ) 2)
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at he'
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact he'

end TDCSG.Five

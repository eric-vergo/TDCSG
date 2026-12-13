/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarCode
import all TDCSG.Walls.StarCode
import TDCSG.Walls.ModelDensity

/-!
# Internal starts of middle-level edges

For every side and every basis direction, the closure of the internal starts
of its directed edges contains the open lens
`‖x‖ < 5/4 ∧ ‖x + internal (basis i)‖ < 5/4`.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped goldenRatio ComplexConjugate Pointwise

namespace TDCSG.Five.Label

private theorem dense_weight_zero_proj :
    Dense {z | ∃ a : Label, weight a = 0 ∧ proj a = z} := by
  obtain ⟨B, _, hb⟩ := relativelyDense_internalDisk zero_lt_one
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_pos.mpr Real.one_lt_goldenRatio).le (show φ - 1 < 1 by
      linarith [Real.goldenRatio_lt_two])
  intro z
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := ((ht.mul_const B).eventually_lt_const
    (show 0 * B < ε by simpa using hε)).exists
  let c := ((φ : ℂ) - 1) ^ n
  have hc : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast (sub_pos.mpr Real.one_lt_goldenRatio).ne')
  obtain ⟨_, ⟨a, ha, rfl, -⟩, he⟩ := hb (z / c)
  refine ⟨_, ⟨goldenStep^[n] a, weight_goldenStep_iterate n ha, rfl⟩, ?_⟩
  rw [dist_eq_norm, proj_goldenStep_iterate]
  have he' : ‖c‖ = (φ - 1) ^ n := by
    rw [show c = _ from rfl, norm_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr Real.one_lt_goldenRatio)]
  have h := (mul_le_mul_of_nonneg_left he (norm_nonneg c)).trans_lt (he'.symm ▸ hn)
  rw [← norm_mul, mul_sub, mul_div_cancel₀ _ hc] at h
  exact h

/-- Each integral weight level projects densely into the internal plane. -/
theorem dense_internal_weight (m : ℤ) :
    Dense {z | ∃ a : Label, weight a = m ∧ internal a = z} := by
  let c : Label := m • basis 0
  have hc : weight c = m := by
    unfold c
    rw [map_zsmul]
    simp
  intro z
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, ⟨a, ha, rfl⟩, hd⟩ := dense_weight_zero_proj.exists_dist_lt
    (z - internal c) hε
  let b : Label := fun i ↦ a (doubleIndex i)
  have hb : weight b = 0 := (Equiv.sum_comp doubleIndex a).trans ha
  have hi : internal b = proj a := by
    change (∑ i, (b i : ℂ) * dir i ^ 2) = ∑ i, (a i : ℂ) * dir i
    refine Fintype.sum_equiv doubleIndex _ _ fun i ↦ ?_
    rw [sq, ← dir_add]
    rfl
  refine ⟨_, ⟨b + c, by rw [map_add, hb, hc, zero_add], rfl⟩, ?_⟩
  rw [internal_add, hi, dist_eq_norm]
  rw [dist_eq_norm, sub_sub, add_comm (internal c)] at hd
  exact hd

private theorem mem_scaled_pentagon_of_small {z c : ℂ} (hc : ‖c‖ = φ)
    (hz : ‖z‖ < 5 / 4) : z ∈ c • convexHull ℝ (range dir) := by
  have hne : c ≠ 0 := norm_ne_zero_iff.mp (hc ▸ Real.goldenRatio_pos.ne')
  have hφ : 3 / 2 < φ := by nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  have hv : ‖z / c‖ ≤ φ / 2 := by
    rw [norm_div, hc, div_le_iff₀ Real.goldenRatio_pos]
    nlinarith [Real.goldenRatio_sq]
  refine mem_smul_set.mpr ⟨z / c, mem_pentagon_iff.mpr ?_, mul_div_cancel₀ _ hne⟩
  intro j
  apply (abs_le.mp _).1
  exact (Complex.abs_re_le_norm _).trans (by
    rw [norm_mul, Complex.norm_conj, norm_dir, mul_one]; exact hv)

/-- Small internal points of both middle layers belong to either one-sided set. -/
theorem mem_penroseSide_of_middle (k : ℕ) {a : Label} (ha : weight a = 2 ∨ weight a = 3)
    (hi : ‖internal a‖ < 5 / 4) : proj a ∈ penroseSide k := by
  have ht : Tendsto (fun ε : ℝ ↦ internal a + (-1 : ℂ) ^ k * ε) (𝓝[>] 0) (𝓝 (internal a)) := by
    have hc : Continuous (fun ε : ℝ ↦ internal a + (-1 : ℂ) ^ k * ε) := by fun_prop
    simpa [ContinuousWithinAt] using hc.continuousWithinAt (x := 0) (s := Ioi 0)
  filter_upwards [ht.norm.eventually_lt_const hi] with ε hε
  have hφ : ‖(φ : ℂ)‖ = φ := Complex.norm_of_nonneg Real.goldenRatio_pos.le
  rcases ha with ha | ha
  · exact ⟨a, rfl, .inr (.inl ⟨ha, mem_scaled_pentagon_of_small (by rwa [norm_neg]) hε⟩)⟩
  let e : Label := fun _ ↦ 1
  have he : weight e = 5 := by simp [weight_apply, e]
  have hp : proj e = 0 := (proj_zero_iff_const _).mpr ⟨1, fun _ ↦ rfl⟩
  refine ⟨a - e, by rw [map_sub, hp, sub_zero], .inr (.inr (.inl
    ⟨by rw [map_sub, ha, he]; norm_num, ?_⟩))⟩
  rw [internal_sub, (internal_eq_zero_iff_proj_eq_zero _).mpr hp, sub_zero]
  exact mem_scaled_pentagon_of_small hφ hε

/-- Both middle windows contain the indicated open lens, with a dense supply of
actual directed edges on either one-sided vertex set. -/
theorem starLens_subset_closure (k : ℕ) (i : Fin 5) :
    {x | ‖x‖ < 5 / 4 ∧ ‖x + internal (basis i)‖ < 5 / 4} ⊆
      closure {x | ∃ a : Label, x = internal a ∧ proj a ∈ penroseSide k ∧
        proj (a + basis i) ∈ penroseSide k} := by
  let U := {x : ℂ | ‖x‖ < 5 / 4 ∧ ‖x + internal (basis i)‖ < 5 / 4}
  have ho : IsOpen U := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (continuous_id.add continuous_const).norm continuous_const)
  intro x hx
  have hd := ho.closure_inter (s := {z | ∃ a : Label, weight a = 2 ∧ internal a = z})
    (show x ∈ closure _ ∩ U from ⟨dense_internal_weight 2 x, hx⟩)
  refine closure_mono ?_ hd
  rintro _ ⟨⟨a, ha, rfl⟩, hi, hj⟩
  exact ⟨a, rfl, mem_penroseSide_of_middle k (.inl ha) hi,
    mem_penroseSide_of_middle k (.inr (by simp [ha])) (by rwa [internal_add])⟩

end TDCSG.Five.Label

end

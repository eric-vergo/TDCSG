/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Linear suspensions of the two golden rotations
-/

@[expose] public section

namespace TDCSG.Suspension

noncomputable section

def alpha : ℝ := 1 / Real.goldenRatio

def beta : ℝ := 1 / (Real.goldenRatio + 2)

abbrev Circle := AddCircle (1 : ℝ)

abbrev Torus := Circle × Circle

/-- Unit vertical speed, with horizontal speed `τ`. -/
def flow (τ t : ℝ) (p : Torus) : Torus :=
  (p.1 + ↑(τ * t), p.2 + ↑t)

/-- Degree minus five on the horizontal circle, with an integral shear. -/
def cover (p : Torus) : Torus :=
  (2 • p.2 - 5 • p.1, p.2)

/-- Translations by fifths in the horizontal direction. -/
def deck (i : Fin 5) : Torus ≃ₜ Torus :=
  Homeomorph.addRight (i.val • (↑((1 : ℝ) / 5) : Circle), 0)

/-- The three section marks indexed in their circular order for `0 < τ < 1`. -/
def mark (τ : ℝ) (i : Fin 3) : Torus :=
  (↑((i.val : ℝ) * ((1 - τ) / 2)), 0)

theorem alpha_add_five_beta : alpha + 5 * beta = 2 := by
  have := Real.goldenRatio_pos
  unfold alpha beta
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

theorem alpha_mem_Ioo : alpha ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [alpha, one_div]
  exact ⟨inv_pos.mpr Real.goldenRatio_pos, inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio⟩

theorem beta_mem_Ioo : beta ∈ Set.Ioo (0 : ℝ) 1 := by
  have := Real.goldenRatio_pos
  rw [beta, one_div]
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

theorem alpha_irrational : Irrational alpha := by
  simpa [alpha] using Real.goldenRatio_irrational.inv

theorem beta_irrational : Irrational beta := by
  simpa [beta] using (Real.goldenRatio_irrational.add_natCast 2).inv

@[simp]
theorem flow_zero (τ : ℝ) (p : Torus) : flow τ 0 p = p := by
  simp [flow]

theorem flow_add (τ s t : ℝ) (p : Torus) :
    flow τ (s + t) p = flow τ t (flow τ s p) := by
  simp [flow, mul_add, add_assoc]

theorem continuous_flow (τ : ℝ) :
    Continuous (fun u : ℝ × Torus => flow τ u.1 u.2) := by
  unfold flow
  fun_prop

theorem flow_one (τ : ℝ) (x : Circle) : flow τ 1 (x, 0) = (x + ↑τ, 0) := by
  simp [flow, AddCircle.coe_period]

theorem first_return (τ : ℝ) (x : Circle) :
    IsLeast {t : ℝ | 0 < t ∧ (flow τ t (x, 0)).2 = 0} 1 := by
  refine ⟨⟨one_pos, by rw [flow_one]⟩, fun t ht => ?_⟩
  by_contra! h
  have he : (t : Circle) = 0 := by simpa [flow] using ht.2
  exact ht.1.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨ht.1.le, h⟩).mp he)

theorem cover_flow (t : ℝ) (p : Torus) : cover (flow beta t p) = flow alpha t (cover p) := by
  have he : (↑(alpha * t) : Circle) = 2 • (↑t : Circle) - 5 • (↑(beta * t) : Circle) := by
    rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, ← AddCircle.coe_sub]
    congr 1
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination t * alpha_add_five_beta
  refine Prod.ext ?_ rfl
  simp only [cover, flow, he, smul_add]
  abel

private def shear : Torus ≃ₜ Torus where
  toFun p := (2 • p.2 - p.1, p.2)
  invFun p := (2 • p.2 - p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem five_covering :
    IsAddQuotientCoveringMap (5 • · : Circle → Circle)
      (nsmulAddMonoidHom (α := Circle) 5).ker :=
  AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero 1 5

theorem cover_surjective : Function.Surjective cover := by
  rintro ⟨x, y⟩
  obtain ⟨z, hz⟩ := five_covering.surjective (2 • y - x)
  exact ⟨(z, y), by simp [cover, hz]⟩

theorem isCoveringMap_cover : IsCoveringMap cover := by
  have h : IsLocalHomeomorph (fun p : Torus => (5 • p.1, p.2)) := by
    intro p
    obtain ⟨e, hp, he⟩ := five_covering.isCoveringMap.isLocalHomeomorph p.1
    exact ⟨e.prod (OpenPartialHomeomorph.refl Circle), ⟨hp, Set.mem_univ _⟩,
      funext fun q => Prod.ext (congrFun he q.1) rfl⟩
  exact isLocalHomeomorph_iff_isCoveringMap.mp (shear.isLocalHomeomorph.comp h)

end

end TDCSG.Suspension

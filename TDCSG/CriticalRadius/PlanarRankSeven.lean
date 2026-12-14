/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.PlanarRankTubes
public import TDCSG.CriticalRadius.SevenDirections
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# A finite family of tubes in integer coordinates

Selecting a largest direction coordinate gives a chart with all slopes
bounded by one. The choice of chart, slopes, intercepts and coloring can
vary with every prefix. At seven we use the six nonredundant root powers.
-/

@[expose] public section

open Set Metric

namespace TDCSG.CriticalRadius.PlanarRank

variable {d M : ℕ} {H : AddSubgroup ℂ}

/-- A direction chart and its bounded slopes. -/
abbrev Chart (d : ℕ) := Fin d × closedBall (0 : Fin d → ℝ) 1

/-- Subtract the linear trend predicted by one chosen coordinate. -/
noncomputable def residual (b : H →+ (Fin d → ℤ)) (t : Chart d) : H →+ (Fin d → ℝ) where
  toFun z i := b z i - (b z t.1 : ℝ) * t.2.val i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp; ring

theorem continuous_residual (b : H →+ (Fin d → ℤ)) (z : H) :
    Continuous fun t ↦ residual b t z := by
  apply continuous_pi
  intro i
  have h : Continuous (fun j : Fin d ↦ (b z j : ℝ)) := continuous_of_discreteTopology
  exact continuous_const.sub ((h.comp continuous_fst).mul
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))

theorem proper_residual {b : H →+ (Fin d → ℤ)} (hb : Function.Injective b) (t : Chart d) :
    ∃ h : H →+ ℤ, ∀ (L : ℤ) (R : ℝ),
      {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R ∧ ‖residual b t z‖ ≤ R}.Finite := by
  let h : H →+ ℤ :=
    { toFun := fun z ↦ b z t.1
      map_zero' := by simp
      map_add' := by simp }
  refine ⟨h, fun L R ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_int_ge (R + L)
  have hf : {u : Fin d → ℤ | ∀ i, u i ∈ Icc (-N) N}.Finite :=
    Set.Finite.pi' fun _ ↦ finite_Icc _ _
  refine (hf.preimage hb.injOn).subset ?_
  rintro z ⟨hz, -, hr⟩ i
  have ht : |t.2.val i| ≤ 1 :=
    (norm_le_pi_norm t.2.val i).trans (mem_closedBall_zero_iff.mp t.2.property)
  have hu : |(b z t.1 : ℝ)| ≤ L := by exact_mod_cast (show |b z t.1| ≤ L from hz)
  have hv : |(b z t.1 : ℝ) * t.2.val i| ≤ L := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans hu
  have hs : |(b z i : ℝ) - (b z t.1 : ℝ) * t.2.val i| ≤ R :=
    (norm_le_pi_norm (residual b t z) i).trans hr
  have he : |(b z i : ℝ)| ≤ N := by
    rw [abs_le] at hv hs ⊢
    constructor <;> linarith
  exact abs_le.mp (by exact_mod_cast he : |b z i| ≤ N)

/-- The map from six integral coefficients to doubled root displacements. -/
noncomputable def sevenEval : (Fin 6 → ℤ) →+ ℂ :=
  (Fintype.linearCombination ℤ
    (fun i : Fin 6 ↦ 2 * FoldedWalk.zeta 7 ^ (i : ℕ))).toAddMonoidHom

theorem sevenEval_injective : Function.Injective sevenEval := by
  have hli : LinearIndependent ℚ (fun i : Fin 6 ↦ 2 * FoldedWalk.zeta 7 ^ (i : ℕ)) :=
    linearIndependent_seven_zeta_pow.map_injOn (LinearMap.mulLeft ℚ 2)
      (mul_right_injective₀ (two_ne_zero' ℂ)).injOn
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply funext
  exact Fintype.linearIndependent_iff.mp (hli.restrict_scalars' ℤ) x
    (by simpa only [sevenEval, LinearMap.toAddMonoidHom_coe, Fintype.linearCombination_apply]
      using hx)

/-- Integral coordinates relative to the six doubled powers. -/
noncomputable def sevenCoordinates : sevenEval.range →+ (Fin 6 → ℤ) :=
  (AddMonoidHom.ofInjective sevenEval_injective).symm.toAddMonoidHom

/-- At order seven, arbitrary finite-length witnesses of bounded width
and multiplicity force rational degree at most twelve. -/
theorem degree_seven {B : ℝ}
    (h : ∀ m, Tubes 7 m M (criticalRadius 7 + 1 / ((m : ℝ) + 1)) B
      (residual sevenCoordinates)) :
    IsAlgebraic ℚ (criticalRadius 7) ∧ (minpoly ℚ (criticalRadius 7)).natDegree ≤ 12 := by
  have hb : Function.Injective sevenCoordinates :=
    (AddMonoidHom.ofInjective sevenEval_injective).symm.injective
  simpa only [show Nat.totient 7 = 6 by decide] using
    degree_of_tubes (n := 7) (by decide) (continuous_residual _) (proper_residual hb) h

end TDCSG.CriticalRadius.PlanarRank

end

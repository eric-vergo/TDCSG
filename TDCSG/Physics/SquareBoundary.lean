/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareBoundaryDirichlet

/-!
# Natural boundaries of the signed square capacity and its Dirichlet spectrum
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift Finset
open scoped ComplexConjugate

namespace TDCSG.Physics.ActionReadout.Square.Census.Boundary

open Filter Topology

theorem analytic_off {z : ℂ} (hz : rho * ‖z‖ < 1) (hp : z ≠ 1 / 6) :
    AnalyticAt ℂ chart z := by
  have hn : 1 - 6 * z ≠ 0 := by
    intro h
    apply hp
    linear_combination -h / 6
  have ha : AnalyticAt ℂ pole z :=
    ((show AnalyticAt ℂ (fun w ↦ 1 - 6 * w) z by fun_prop).inv hn).div_const
  unfold chart
  simp_rw [add_assoc]
  exact ha.add (continued hz).2

/-- The geometric singularity of the dimension series is a simple pole. -/
theorem residue :
    Tendsto (fun z ↦ (z - 1 / 6) * chart z) (𝓝[≠] (1 / 6 : ℂ)) (𝓝 (-1 / 368640)) := by
  let z : ℂ := 1 / 6
  have hz : rho * ‖z‖ < 1 := by
    norm_num [z, norm_div]
    linarith [rho_lt_six]
  have ht : Tendsto (fun w ↦ w - z) (𝓝[≠] z) (𝓝 0) := by
    simpa using (tendsto_id.sub_const z).mono_left (nhdsWithin_le_nhds (s := {z}ᶜ) (a := z))
  have ha := (continued hz).2.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
  have hh := (ht.mul ha).const_add (-1 / 368640)
  rw [zero_mul, add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hn : 1 - 6 * w ≠ 0 := by
    intro h
    apply hw
    change w = 1 / 6
    linear_combination -h / 6
  dsimp only [chart, pole, z]
  have hc := mul_inv_cancel₀ hn
  linear_combination hc / 368640

/-- The pole-subtracted power series has the same natural boundary. -/
theorem natural_boundary_subtracted {z : ℂ} (hz : rho * ‖z‖ = 1) {F : ℂ → ℂ}
    (hf : MeromorphicAt F z) :
    ¬ F =ᶠ[𝓝[{u | rho * ‖u‖ < 1}] z]
      (fun u ↦ ∑' k : ℕ, ((capacity projective k : ℂ) - 6 ^ k / 61440) * u ^ k) := by
  intro he
  apply natural_boundary hz ((pole_meromorphic z).fun_add hf)
  filter_upwards [he, self_mem_nhdsWithin] with w hw hm
  rw [hw, (continued hm).1.tsum_eq, chart, add_assoc]

end TDCSG.Physics.ActionReadout.Square.Census.Boundary

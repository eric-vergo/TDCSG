/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.AnalyticPeriods
public import TDCSG.Continuation.BridgeAlgebra
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Agreement between analytic continuation and strict chord motions

For a given lift, agreement means equality of all centered coefficients.
For an entire function this is equivalent to periodicity by the displacement.
Agreement on both possible increments at irrational slope forces constancy.
-/

@[expose] public section

open Function Set Filter Topology TDCSG.Continuation

namespace TDCSG.Suspension

noncomputable section

namespace Chord

variable {n : ℕ} (C : Chord n) {t r : ℝ} {k : ℕ}
    {f : ℂ → ℂ} {γ : Path (C.point t) (C.point (C.next^[k] t))}

/-- A test for any particular analytic branch reached along a prescribed path. -/
theorem lift_motion_iff_coeff (h : wordCost n (C.path t k) (C.point t) < r)
    {a : HolGerm (C.point t)} {b : HolGerm (C.point (C.next^[k] t))}
    (hl : AnalyticPath.Lift γ a.val b.val) :
    AnalyticPath.Lift γ a.val ((C.motion h).transport a).val ↔
      ∀ j, b.coeff j = a.coeff j := by
  constructor
  · intro hm
    rw [HolGerm.ext (hl.unique hm)]
    exact C.coeff_transport h a
  · intro he
    have hb : b = (C.motion h).transport a :=
      HolGerm.coeff_injective (funext fun j => (he j).trans (C.coeff_transport h a j).symm)
    rwa [← hb]

/-- For an entire function the choice of base path drops out. -/
theorem lift_motion_iff_periodic (h : wordCost n (C.path t k) (C.point t) < r)
    (hf : ∀ z, AnalyticAt ℂ f z) (γ : Path (C.point t) (C.point (C.next^[k] t))) :
    AnalyticPath.Lift γ f ((C.motion h).transport (.of (hf _))).val ↔
      Periodic f (C.point (C.next^[k] t) - C.point t) := by
  let d := C.point (C.next^[k] t) - C.point t
  have he : (C.motion h).back = fun z => z + -d := by
    ext1 z
    simp only [Motion.back, motion, inv_one, one_mul, d]
    abel
  change AnalyticPath.Lift γ f (f ∘ (C.motion h).back : ℂ → ℂ) ↔ Periodic f d
  rw [he]
  have hl := AnalyticPath.entire γ hf
  constructor
  · intro hm
    have ha : AnalyticOnNhd ℂ (f ∘ fun z => z + -d) univ :=
      fun z _ => (hf _).comp (analyticAt_id.add analyticAt_const)
    have hp : Periodic f (-d) :=
      congrFun (ha.eq_of_eventuallyEq (fun z _ => hf z) (Germ.coe_eq.mp (hm.unique hl)))
    simpa using hp.neg
  · intro hp
    rw [show (f ∘ fun z => z + -d) = f from funext hp.neg]
    exact hl

/-- Periods of both one-step branches generate every lattice period. -/
theorem periodic_lattice (h₀ : Periodic f (C.period (0, 1)))
    (h₁ : Periodic f (C.period (1, 1))) (p : ℤ × ℤ) : Periodic f (C.period p) := by
  have he : p = p.1 • ((1, 1) - (0, 1) : ℤ × ℤ) + p.2 • ((0, 1) : ℤ × ℤ) := by
    ext <;> simp
  conv_rhs => rw [he, map_add, map_zsmul, map_sub, map_zsmul]
  exact ((h₁.sub_period h₀).zsmul _).add_period (h₀.zsmul _)

/-- Two incommensurate return periods force an entire observable to be constant. -/
theorem constant_of_return_periods (hi : Irrational C.tau)
    (hf : ∀ z, AnalyticAt ℂ f z) (h₀ : Periodic f (C.period (0, 1)))
    (h₁ : Periodic f (C.period (1, 1))) : f = fun _ => f 0 := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  have hline (u : ℝ) : f (u • C.spanVec) = f 0 := by
    refine (transverse_dense hi).induction_on (p := fun v => f (v • C.spanVec) = f 0)
      u (isClosed_eq (by fun_prop) continuous_const) ?_
    intro p
    change f (C.period p) = f 0
    simpa only [zero_add] using C.periodic_lattice h₀ h₁ p 0
  have ht : Tendsto (fun u : ℝ => u • C.spanVec) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Continuous (fun u : ℝ => u • C.spanVec) := by fun_prop
      simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact smul_ne_zero (show u ≠ 0 from hu) C.spanVec_ne
  exact AnalyticOnNhd.eq_of_frequently_eq (fun z _ => hf z) (fun _ _ => analyticAt_const)
    (ht.frequently (Eventually.of_forall hline).frequently)

/-- Once one route works, a second route works exactly when the resulting
loop preserves the starting branch. No independent lift of the second route is assumed. -/
theorem lift_motion_iff_loop (h : wordCost n (C.path t k) (C.point t) < r)
    {a : HolGerm (C.point t)}
    (hl : AnalyticPath.Lift γ a.val ((C.motion h).transport a).val)
    (δ : Path (C.point t) (C.point (C.next^[k] t))) :
    AnalyticPath.Lift δ a.val ((C.motion h).transport a).val ↔
      AnalyticPath.Lift (δ.trans γ.symm) a.val a.val := by
  refine ⟨fun hd => hd.trans hl.symm, fun he => ?_⟩
  obtain ⟨b, hb, hb'⟩ := AnalyticPath.lift_trans_iff.mp he
  have hb'' := hb'.symm
  rw [Path.symm_symm] at hb''
  rwa [← hb''.unique hl]

/-- For a branch satisfying an entire equation `q ∘ u = f`, local injectivity of
`q` at the initial value reduces the test to that value and a period of `f`. -/
theorem lift_motion_iff_branch (h : wordCost n (C.path t k) (C.point t) < r)
    {q u v : ℂ → ℂ} (hq : ∀ z, AnalyticAt ℂ q z) (hf : ∀ z, AnalyticAt ℂ f z)
    (hu : AnalyticAt ℂ u (C.point t)) (hv : AnalyticAt ℂ v (C.point (C.next^[k] t)))
    (hl : AnalyticPath.Lift γ u v) (he : q ∘ u =ᶠ[𝓝 (C.point t)] f)
    {U : Set ℂ} (hU : U ∈ 𝓝 (u (C.point t))) (hi : InjOn q U) :
    AnalyticPath.Lift γ u ((C.motion h).transport (.of hu)).val ↔
      v (C.point (C.next^[k] t)) = u (C.point t) ∧
        Periodic f (C.point (C.next^[k] t) - C.point t) := by
  have hqv : AnalyticPath.Lift γ (q ∘ u) (q ∘ v) :=
    hl.map₂ hl (fun a _ => q a) (fun ha _ => (hq _).comp ha)
  rw [Germ.coe_eq.mpr he] at hqv
  have hvo := Germ.coe_eq.mp (hqv.unique (AnalyticPath.entire γ hf))
  have hbo := he.comp_tendsto (C.motion h).back_tendsto
  have hper := C.lift_motion_iff_periodic h hf γ
  constructor
  · intro hm
    have hb : v =ᶠ[𝓝 (C.point (C.next^[k] t))] u ∘ (C.motion h).back :=
      Germ.coe_eq.mp (hl.unique hm)
    refine ⟨by simpa using hb.eq_of_nhds, hper.mp ?_⟩
    have eq : q ∘ v =ᶠ[𝓝 (C.point (C.next^[k] t))] f ∘ (C.motion h).back :=
      (hb.fun_comp q).trans hbo
    rw [Germ.coe_eq.mpr eq] at hqv
    exact hqv
  · rintro ⟨hval, hp⟩
    have hfb : f =ᶠ[𝓝 (C.point (C.next^[k] t))] f ∘ (C.motion h).back :=
      Germ.coe_eq.mp ((AnalyticPath.entire γ hf).unique (hper.mpr hp))
    have heq := (hvo.trans hfb).trans hbo.symm
    have hb : v =ᶠ[𝓝 (C.point (C.next^[k] t))] u ∘ (C.motion h).back := by
      filter_upwards [heq, hv.continuousAt (hval.symm ▸ hU),
        (C.motion h).back_tendsto (hu.continuousAt hU)] with z hz hvz huz
      exact hi hvz huz hz
    rw [Germ.coe_eq.mpr hb] at hl
    exact hl

end Chord
end
end TDCSG.Suspension

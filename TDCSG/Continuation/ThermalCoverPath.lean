/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.BridgeObservable
public import TDCSG.Continuation.ThermalCoverSeries

/-!
# Transport of inverse germs and thermal observations
-/

@[expose] public section

open Filter Topology Finset ZMod Metric
open scoped Real

namespace TDCSG.Continuation.ThermalCover

noncomputable section

variable {N : ℕ} [NeZero N] {x : ℂ}

open Element

/-- The regular inverse element over `x ^ N`, taking value `x`. -/
def root (N : ℕ) [NeZero N] (hx : x ≠ 0) : Element :=
  branch (Cyclic.analytic_coord N 0) (Cyclic.regular (NeZero.ne N) hx)

theorem root_value (N : ℕ) [NeZero N] (hx : x ≠ 0) : (root N hx).value = x :=
  value_branch ..

theorem root_inverts (N : ℕ) [NeZero N] (hx : x ≠ 0) :
    Inverts (Cyclic.analytic_coord N 0) (root N hx) := inverts_branch ..

theorem root_base (N : ℕ) [NeZero N] (hx : x ≠ 0) : (root N hx).base = x ^ N := by
  rw [← (root_inverts N hx).apply, root_value, Cyclic.coord, sub_zero]

/-- Read a holomorphic observable in the local inverse coordinate. -/
def view (N : ℕ) [NeZero N] (hx : x ≠ 0) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f x) : Element :=
  observe (root N hx) (show AnalyticAt ℂ f _ by rwa [root_value])

theorem view_eq_iff (N : ℕ) [NeZero N] (hx : x ≠ 0) {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    view N hx hf = view N hx hg ↔ f =ᶠ[𝓝 x] g := by
  rw [view, view, (root_inverts N hx).observe_eq_iff, root_value]

private theorem root_rotate (j : ZMod N) (hx : x ≠ 0)
    (h : stdAddChar j * x ≠ 0) :
    post (g := fun z ↦ stdAddChar j * z)
      (fun _ ↦ analyticAt_const.mul analyticAt_id) (root N hx) = root N h := by
  have hi : Inverts (Cyclic.analytic_coord N 0)
      (post (g := fun z ↦ stdAddChar j * z)
        (fun _ ↦ analyticAt_const.mul analyticAt_id) (root N hx)) := by
    generalize he : root N hx = e
    have hi := root_inverts N hx
    rw [he] at hi
    rcases e with ⟨z, p⟩
    obtain ⟨u, hu, rfl⟩ := p.exists_rep
    apply (inverts_of_iff _ (hf := analyticAt_const.mul hu)).mpr
    filter_upwards [(inverts_of_iff _ (hf := hu)).mp hi] with w hw
    simpa only [Function.comp_apply, Pi.mul_apply, Cyclic.coord, sub_zero, mul_pow, phase_pow_order,
      one_mul] using hw
  exact hi.eq_branch _ (by rw [value_post, root_value])

theorem view_rotate (j : ZMod N) (hx : x ≠ 0) (h : stdAddChar j * x ≠ 0)
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f (stdAddChar j * x)) (hg : AnalyticAt ℂ g x)
    (he : (fun z ↦ f (stdAddChar j * z)) =ᶠ[𝓝 x] g) :
    view N h hf = view N hx hg := by
  have ha : AnalyticAt ℂ (fun z ↦ f (stdAddChar j * z)) x :=
    hf.comp (analyticAt_const.mul analyticAt_id)
  rw [← (view_eq_iff N hx ha hg).mpr he]
  unfold view
  generalize_proofs h₁ h₂
  revert h₁
  rw [← root_rotate j hx h]
  intro h₁
  rfl

/-- A positive angle upstairs projects to `N` times the angle downstairs. -/
def arc (x : ℂ) (θ : ℝ) (t : unitInterval) : ℂ :=
  Complex.exp (↑(t.val * θ) * Complex.I) * x

omit [NeZero N] in
theorem arc_pow (θ : ℝ) (t : unitInterval) :
    arc x θ t ^ N = arc (x ^ N) (N * θ) t := by
  rw [arc, arc, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  congr 2
  ring

/-- A path of inverse germs and the forced path of observations on it. -/
def Transport (N : ℕ) (x : ℂ) (θ : ℝ) (f : ℂ → ℂ) (a b : Element) : Prop :=
  ∃ s p : C(unitInterval, Element), p 0 = a ∧ p 1 = b ∧ ∀ t,
    Inverts (Cyclic.analytic_coord N 0) (s t) ∧ (s t).value = arc x θ t ∧
    (s t).base = arc (x ^ N) (N * θ) t ∧ (s t).base ≠ 0 ∧ ‖(s t).base‖ < 1 ∧
    ∃ h : AnalyticAt ℂ f (s t).value, p t = observe (s t) h

theorem transport (N : ℕ) [NeZero N] (hx : x ≠ 0) (hd : ‖x‖ < 1) (θ : ℝ)
    {f : ℂ → ℂ} (hf : ∀ z, ‖z‖ < 1 → AnalyticAt ℂ f z)
    {y : ℂ} (hy : y ≠ 0) (ha : Complex.exp (θ * Complex.I) * x = y)
    (hb : ‖y‖ < 1) :
    Transport N x θ f (view N hx (hf x hd)) (view N hy (hf y hb)) := by
  have hn (t) : arc x θ t ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hx
  have hm (t) : ‖arc x θ t‖ < 1 := by
    rwa [arc, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  let s : C(unitInterval, Element) := ⟨fun t ↦ root N (hn t),
    (continuous_branch (Cyclic.analytic_coord N 0)).comp
      ((show Continuous (arc x θ) by unfold arc; fun_prop).subtype_mk
        (fun t ↦ Cyclic.regular (NeZero.ne N) (hn t)))⟩
  have hv (t) : (s t).value = arc x θ t := root_value N (hn t)
  have hp (t) : AnalyticAt ℂ f (s t).value := by rw [hv]; exact hf _ (hm t)
  have he {z : ℂ} (hz : z ≠ 0) (ht : ‖z‖ < 1) (t : unitInterval) (h : arc x θ t = z) :
      observe (s t) (hp t) = view N hz (hf z ht) := by subst z; rfl
  refine ⟨s, ⟨_, continuous_observe s hp⟩, he hx hd 0 (by simp [arc]),
    he hy hb 1 (by simpa [arc] using ha), fun t ↦ ⟨root_inverts N (hn t), hv t,
      (root_base N (hn t)).trans
      (arc_pow _ _), ?_, ?_, hp t, rfl⟩⟩
  · change (root N (hn t)).base ≠ 0
    rw [root_base]
    exact pow_ne_zero N (hn t)
  · change ‖(root N (hn t)).base‖ < 1
    rw [root_base, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (hm t) (NeZero.ne N)

/-- The angle upstairs for `j.val` positive loops. -/
def angle (j : ZMod N) : ℝ := 2 * π * j.val / N

theorem angle_exp (j : ZMod N) : Complex.exp (angle j * Complex.I) = stdAddChar j := by
  rw [stdAddChar_apply, toCircle_apply, angle]
  push_cast
  congr 1
  ring

/-- Loop transport twists the entire germ of the series. -/
theorem loop (c : ZMod N → ℂ) (j : ZMod N) (hx : x ≠ 0) (hd : ‖x‖ < 1) :
    Transport N x (angle j) (kernel c) (view N hx (kernel_analytic c hd))
      (view N hx (kernel_analytic (twist c j) hd)) := by
  have hn : stdAddChar j * x ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mp ((norm_phase j).symm ▸ one_ne_zero)) hx
  have hm : ‖stdAddChar j * x‖ < 1 := by rwa [norm_mul, norm_phase, one_mul]
  rw [← view_rotate j hx hn (kernel_analytic c hm) (kernel_analytic (twist c j) hd) (by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hd)]
      with z hz using kernel_rotate c j hz)]
  exact transport N hx hd _ (fun _ ↦ kernel_analytic c) hn (by rw [angle_exp]) hm

theorem fermi_analytic (hd : ‖x‖ < 1) : AnalyticAt ℂ fermi x := by
  have h := regular (a := -1) (by simp) hd
  exact analyticAt_id.div (analyticAt_const.add analyticAt_id) (by
    simpa [sub_eq_add_neg] using sub_ne_zero.mpr h.symm)

/-- Rebase at `(-x)^N` then read branch `j` in the local coordinate at `-x`. -/
theorem shifted (j : ZMod N) (hx : x ≠ 0) (hd : ‖x‖ < 1) :
    ∃ h : AnalyticAt ℂ (fun z ↦ fermi (stdAddChar j * z)) (-x),
      Transport N x (π + angle j) fermi (view N hx (fermi_analytic hd))
        (view N (neg_ne_zero.mpr hx) h) := by
  have hn : stdAddChar j * -x ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mp ((norm_phase j).symm ▸ one_ne_zero)) (neg_ne_zero.mpr hx)
  have hm : ‖stdAddChar j * -x‖ < 1 := by rwa [norm_mul, norm_phase, one_mul, norm_neg]
  refine ⟨(fermi_analytic hm).comp (analyticAt_const.mul analyticAt_id), ?_⟩
  rw [← view_rotate j (neg_ne_zero.mpr hx) hn (fermi_analytic hm) _ .rfl]
  refine transport N hx hd _ (fun _ ↦ fermi_analytic) hn ?_ hm
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, angle_exp]
  ring

end

end TDCSG.Continuation.ThermalCover

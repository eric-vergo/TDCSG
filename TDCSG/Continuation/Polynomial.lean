/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.BridgeLift
public import TDCSG.Continuation.PolynomialCode
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Polynomial tests for continuation along a path
-/

@[expose] public section

open Filter Metric Set Topology Polynomial TDCSG.Continuation.Element

namespace TDCSG.Continuation.AnalyticPath

noncomputable section

variable {x y : ℂ} {γ : Path x y} {a : Germ (𝓝 x) ℂ} {b : Germ (𝓝 y) ℂ}

/-- A disk and polynomial approximations used during a set of parameter times. -/
structure Patch where
  times : Set unitInterval
  center : ℂ
  radius : ℝ
  code : ℕ → PolyCode

namespace Patch

/-- Decode the finite rational coefficients at the requested precision. -/
def poly (p : Patch) (k : ℕ) : ℂ[X] := decode (p.code k)

def disk (p : Patch) : Set ℂ := ball p.center p.radius

def limit (p : Patch) (z : ℂ) := limUnder atTop fun n ↦ (p.poly n).eval z

/-- A uniform Cauchy bound involving polynomial evaluations alone. -/
def Rapid (p : Patch) : Prop :=
  ∀ k : ℕ, ∀ m ≥ k, ∀ n ≥ k, ∀ z ∈ p.disk,
    dist ((p.poly m).eval z) ((p.poly n).eval z) ≤ (1 / 2 : ℝ) ^ k

/-- Patches used simultaneously must agree to each prescribed accuracy. -/
def Match (p q : Patch) : Prop :=
  ∀ k : ℕ, ∀ z ∈ p.disk ∩ q.disk,
    dist ((p.poly k).eval z) ((q.poly k).eval z) ≤ (1 / 2 : ℝ) ^ k

end Patch

/-- A finite parameter cover with countably many uniform polynomial bounds.
Both endpoints specify germs of limits, including all nearby values. -/
def PolynomialTransport (γ : Path x y) (a : Germ (𝓝 x) ℂ) (b : Germ (𝓝 y) ℂ) : Prop :=
  ∃ S : Finset Patch,
    (∀ t, ∃ p ∈ S, t ∈ p.times) ∧
    (∀ p ∈ S, IsOpen p.times ∧ MapsTo γ p.times p.disk ∧ p.Rapid) ∧
    (∀ p ∈ S, ∀ q ∈ S, (p.times ∩ q.times).Nonempty → p.Match q) ∧
    (∀ p ∈ S, 0 ∈ p.times → (p.limit : Germ (𝓝 x) ℂ) = a) ∧
    (∀ p ∈ S, 1 ∈ p.times → (p.limit : Germ (𝓝 y) ℂ) = b)

private theorem decay : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

namespace Patch

variable {p q : Patch}

theorem Rapid.uniform (h : p.Rapid) :
    TendstoUniformlyOn (fun n z ↦ (p.poly n).eval z) p.limit atTop p.disk := by
  have hc : UniformCauchySeqOn (fun n z ↦ (p.poly n).eval z) atTop p.disk := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := (decay.eventually (gt_mem_nhds hε)).exists
    exact ⟨k, fun m hm n hn z hz ↦ lt_of_le_of_lt (h k m hm n hn z hz) hk⟩
  exact hc.tendstoUniformlyOn_of_tendsto fun _ hz ↦
    tendsto_nhds_limUnder (CompleteSpace.complete (hc.cauchy_map hz))

theorem Rapid.analytic (h : p.Rapid) : AnalyticOnNhd ℂ p.limit p.disk :=
  (h.uniform.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n ↦ (p.poly n).differentiableOn) isOpen_ball).analyticOnNhd
      isOpen_ball

theorem Match.agree (h : p.Match q) (hp : p.Rapid) (hq : q.Rapid) :
    EqOn p.limit q.limit (p.disk ∩ q.disk) := by
  intro z hz
  apply dist_le_zero.mp
  exact le_of_tendsto_of_tendsto
    ((hp.uniform.tendsto_at hz.1).dist (hq.uniform.tendsto_at hz.2)) decay
    (Eventually.of_forall fun k ↦ h k z hz)

private def Approx (p : Patch) (f : ℂ → ℂ) : Prop :=
  ∀ k : ℕ, ∀ z ∈ p.disk, dist (f z) ((p.poly k).eval z) ≤ (1 / 2 : ℝ) ^ k / 2

private theorem approx_exists {f : ℂ → ℂ} (hf : AnalyticAt ℂ f x) :
    ∃ (r : ℝ) (P : ℕ → PolyCode), 0 < r ∧ AnalyticOnNhd ℂ f (ball x r) ∧
      ∀ k : ℕ, ∀ z ∈ ball x r, dist (f z) ((decode (P k)).eval z) ≤ (1 / 2 : ℝ) ^ k / 2 := by
  obtain ⟨p, R, h⟩ := hf
  obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h.r_pos
  have hu := Metric.tendstoUniformlyOn_iff.mp (h.tendstoUniformlyOn' hr')
  let ε (k : ℕ) := (1 / 2 : ℝ) ^ k / 4
  have hε (k : ℕ) : 0 < ε k := by unfold ε; positivity
  choose N hN using fun k : ℕ ↦ (hu (ε k) (hε k)).exists
  let Q (k : ℕ) : ℂ[X] := ∑ i ∈ Finset.range (N k), (X - C x) ^ i * C (p.coeff i)
  choose P hP using fun k ↦ exists_code (Q k) x r (ε k) (hε k)
  refine ⟨r, P, by exact_mod_cast hr, h.analyticOnNhd.mono ?_, ?_⟩
  · rw [← Metric.eball_coe]
    exact Metric.eball_subset_eball hr'.le
  · intro k z hz
    have ht : dist (f z) ((Q k).eval z) < ε k := by
      simpa [Q, FormalMultilinearSeries.partialSum,
        FormalMultilinearSeries.apply_eq_pow_smul_coeff, Polynomial.eval_finsetSum] using hN k z hz
    apply (dist_triangle _ ((Q k).eval z) _).trans
    apply (add_le_add ht.le (hP k z hz).le).trans
    unfold ε
    linarith

private theorem dist_bound {f g : ℂ → ℂ} (hp : p.Approx f) (hq : q.Approx g)
    {k m n : ℕ} (hm : k ≤ m) (hn : k ≤ n) {z : ℂ} (hz : z ∈ p.disk) (hz' : z ∈ q.disk)
    (he : f z = g z) :
    dist ((p.poly m).eval z) ((q.poly n).eval z) ≤ (1 / 2 : ℝ) ^ k := by
  have h₁ := hp m z hz
  rw [dist_comm, he] at h₁
  apply (dist_triangle _ (g z) _).trans
  apply (add_le_add h₁ (hq n z hz')).trans
  have hs {i : ℕ} (hi : k ≤ i) : (1 / 2 : ℝ) ^ i ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hi
  linarith [hs hm, hs hn]

private theorem Approx.rapid {f : ℂ → ℂ} (hp : p.Approx f) : p.Rapid :=
  fun _ _ hm _ hn _ hz ↦ dist_bound hp hp hm hn hz hz rfl

private theorem Approx.eqOn {f : ℂ → ℂ} (hp : p.Approx f) : EqOn p.limit f p.disk := by
  intro z hz
  apply dist_le_zero.mp
  have ht := tendsto_const_nhds (x := f z) |>.dist (hp.rapid.uniform.tendsto_at hz)
  rw [dist_comm]
  exact le_of_tendsto_of_tendsto ht decay
    (Eventually.of_forall fun k ↦ (hp k z hz).trans (half_le_self (by positivity)))

end Patch

private theorem change_base {f : ℂ → ℂ} (h : x = y) (hx : AnalyticAt ℂ f x)
    (hy : AnalyticAt ℂ f y) : of hx = of hy := by subst y; rfl

namespace Patch

private structure Tracks (p : Patch) (γ : Path x y) (s : unitInterval → Element) : Prop where
  isOpen : IsOpen p.times
  maps : MapsTo γ p.times p.disk
  approx : p.Approx p.limit
  follows : ∀ t, t ∈ p.times → ∃ h : AnalyticAt ℂ p.limit (γ t), s t = of h

variable {s : unitInterval → Element} {p q : Patch}

private theorem tracks_exists (hs : Continuous s) (hb : ∀ t, (s t).base = γ t)
    (t : unitInterval) : ∃ p : Patch, p.Tracks γ s ∧ t ∈ p.times := by
  obtain ⟨f, hf, he⟩ := (s t).exists_rep
  obtain ⟨r, P, hr, ha, hp⟩ := approx_exists hf
  let D := ball (s t).base r
  let p : Patch := ⟨s ⁻¹' sheet f D, (s t).base, r, P⟩
  have h : p.Approx f := hp
  have hm : MapsTo γ p.times p.disk := by
    intro u hu
    rw [← hb]
    exact hu.1
  refine ⟨p, ⟨(isOpen_sheet _ isOpen_ball).preimage hs, hm, ?_, ?_⟩, ?_⟩
  · intro k z hz
    rw [h.eqOn hz]
    exact h k z hz
  · intro u hu
    obtain ⟨hf', he'⟩ := hu.2
    have hf'' := ha _ (hm hu)
    refine ⟨h.rapid.analytic _ (hm hu), (congrArg (Element.mk (s u).base) he').trans
      ((change_base (hb u) hf' hf'').trans (of_eq_iff.mpr ?_))⟩
    exact (h.eqOn.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hm hu))).symm
  · refine ⟨mem_ball_self hr, hf, ?_⟩
    exact eq_of_heq (Element.mk.inj he).2

private theorem Tracks.match_of_meet (hp : p.Tracks γ s) (hq : q.Tracks γ s)
    (ht : (p.times ∩ q.times).Nonempty) : p.Match q := by
  obtain ⟨t, ht, ht'⟩ := ht
  obtain ⟨_, he⟩ := hp.follows t ht
  obtain ⟨_, he'⟩ := hq.follows t ht'
  have heq : EqOn p.limit q.limit (p.disk ∩ q.disk) :=
    (hp.approx.rapid.analytic.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      (hq.approx.rapid.analytic.mono inter_subset_right)
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      ⟨hp.maps ht, hq.maps ht'⟩ (of_eq_iff.mp (he.symm.trans he'))
  exact fun _ _ hz ↦ dist_bound hp.approx hq.approx le_rfl le_rfl hz.1 hz.2 (heq hz)

private theorem Tracks.endpoint {t : unitInterval} {f : ℂ → ℂ} {z : ℂ} {hf : AnalyticAt ℂ f z}
    (hp : p.Tracks γ s) (ht : t ∈ p.times) (he : γ t = z) (hs : s t = of hf) :
    (p.limit : Germ (𝓝 z) ℂ) = f := by
  subst z
  obtain ⟨_, he'⟩ := hp.follows t ht
  exact Germ.coe_eq.mpr (of_eq_iff.mp (he'.symm.trans hs))

end Patch

theorem Lift.polynomialTransport (h : Lift γ a b) : PolynomialTransport γ a b := by
  classical
  obtain ⟨f, g, hf, hg, rfl, rfl, s, hs⟩ := h
  choose P hP hmem using Patch.tracks_exists s.continuous hs
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun t ↦ (P t).times)
    (fun t ↦ (hP t).isOpen) (fun t _ ↦ mem_iUnion.mpr ⟨t, hmem t⟩)
  have ht (p : Patch) (hp : p ∈ T.image P) : p.Tracks γ s := by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp
    exact hP t
  refine ⟨T.image P, ?_, fun p hp ↦ ⟨(ht p hp).isOpen, (ht p hp).maps,
    (ht p hp).approx.rapid⟩, fun p hp q hq ↦ (ht p hp).match_of_meet (ht q hq),
    fun p hp h₀ ↦ (ht p hp).endpoint h₀ γ.source s.source,
    fun p hp h₁ ↦ (ht p hp).endpoint h₁ γ.target s.target⟩
  intro t
  obtain ⟨u, hu, htu⟩ := mem_iUnion₂.mp (hT (mem_univ t))
  exact ⟨P u, Finset.mem_image_of_mem P hu, htu⟩

theorem PolynomialTransport.lift (h : PolynomialTransport γ a b) : Lift γ a b := by
  obtain ⟨S, hcov, hpatch, hmatch, h₀, h₁⟩ := h
  choose P hP hmem using hcov
  have hm (t) := (hpatch _ (hP t)).2.1
  have hr (t) := (hpatch _ (hP t)).2.2
  have ha (t) := (hr t).analytic (γ t) (hm t (hmem t))
  let s := fun t ↦ of (ha t)
  have hc : Continuous s := by
    rw [continuous_def]
    intro U hU
    rw [isOpen_iff_mem_nhds]
    intro t ht
    filter_upwards [(hpatch _ (hP t)).1.eventually_mem (hmem t),
      γ.continuous.continuousAt.eventually (hU _ _ (ha t) ht)] with u hu hu'
    have he := (hmatch _ (hP u) _ (hP t) ⟨u, hmem u, hu⟩).agree (hr u) (hr t)
    have he' : s u = of ((hr t).analytic _ (hm t hu)) :=
      of_eq_iff.mpr (he.eventuallyEq_of_mem ((isOpen_ball.inter isOpen_ball).mem_nhds
        ⟨hm u (hmem u), hm t hu⟩))
    change s u ∈ U
    rw [he']
    exact hu' _
  have hf : AnalyticAt ℂ (P 0).limit x := γ.source ▸ ha 0
  have hg : AnalyticAt ℂ (P 1).limit y := γ.target ▸ ha 1
  exact ⟨_, _, hf, hg, h₀ _ (hP 0) (hmem 0), h₁ _ (hP 1) (hmem 1),
    ⟨⟨s, hc⟩, change_base γ.source (ha 0) hf, change_base γ.target (ha 1) hg⟩, fun _ ↦ rfl⟩

/-- Analytic continuation between prescribed germs is equivalent to transport
by a finite family of polynomial sequences with uniform geometric error bounds. -/
theorem lift_iff_polynomialTransport : Lift γ a b ↔ PolynomialTransport γ a b :=
  ⟨Lift.polynomialTransport, PolynomialTransport.lift⟩

end

end TDCSG.Continuation.AnalyticPath

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ResidueChart

/-!
# Algebraic continuation by scalar residues

A finite cover of the time interval by patches with purely algebraic data
on their disks characterizes the full graph of analytic continuation.
-/

@[expose] public section

open Filter Metric Set Topology TDCSG.Continuation.Element

namespace TDCSG.Continuation.AnalyticPath

noncomputable section

/-- A chart with a distinguished element and the times at which it is used. -/
structure ResiduePatch where
  times : Set unitInterval
  chart : ResidueChart
  a : chart.A

namespace ResiduePatch

def disk (p : ResiduePatch) := p.chart.disk

def value (p : ResiduePatch) := p.chart.value p.a

end ResiduePatch

/-- The conditions on the time cover, independent of the overlap test. -/
def ResidueCover {x y : ℂ} (γ : Path x y) (S : Finset ResiduePatch) : Prop :=
  (∀ t, ∃ p ∈ S, t ∈ p.times) ∧
  ∀ p ∈ S, IsOpen p.times ∧ MapsTo γ p.times p.disk

variable {x y : ℂ} {γ : Path x y} {a : Germ (𝓝 x) ℂ} {b : Germ (𝓝 y) ℂ}

/-- Only simultaneous patches must agree. The two endpoint tests use
the entire prescribed germs. -/
def ResidueTransport (γ : Path x y) (a : Germ (𝓝 x) ℂ) (b : Germ (𝓝 y) ℂ) : Prop :=
  ∃ S : Finset ResiduePatch, ResidueCover γ S ∧
    (∀ p ∈ S, ∀ q ∈ S, (p.times ∩ q.times).Nonempty → EqOn p.value q.value (p.disk ∩ q.disk)) ∧
    (∀ p ∈ S, 0 ∈ p.times → (p.value : Germ (𝓝 x) ℂ) = a) ∧
    (∀ p ∈ S, 1 ∈ p.times → (p.value : Germ (𝓝 y) ℂ) = b)

private theorem of_eq_of_base_eq {f : ℂ → ℂ} (h : x = y) (hx : AnalyticAt ℂ f x)
    (hy : AnalyticAt ℂ f y) : of hx = of hy := by subst y; rfl

namespace ResiduePatch

theorem analytic (p : ResiduePatch) : AnalyticOnNhd ℂ p.value p.disk :=
  p.chart.analytic p.a

private structure Tracks (p : ResiduePatch) (γ : Path x y) (s : unitInterval → Element) : Prop where
  isOpen : IsOpen p.times
  maps : MapsTo γ p.times p.disk
  follows : ∀ t, t ∈ p.times → ∃ h : AnalyticAt ℂ p.value (γ t), s t = of h

variable {s : unitInterval → Element} {p q : ResiduePatch}

private theorem tracks_exists (hs : Continuous s) (hb : ∀ t, (s t).base = γ t)
    (t : unitInterval) : ∃ p : ResiduePatch, p.Tracks γ s ∧ t ∈ p.times := by
  obtain ⟨f, hf, he⟩ := (s t).exists_rep
  obtain ⟨r, hr, ha⟩ := nhds_basis_closedBall.mem_iff.mp hf.eventually_analyticAt
  obtain ⟨D, hD, _, hall⟩ := ResidueChart.exists_closedDisk (s t).base hr
  obtain ⟨a, ha'⟩ := hall f (fun _ hz ↦ ha hz)
  let p : ResiduePatch := ⟨s ⁻¹' sheet f D.disk, D, a⟩
  have hm : MapsTo γ p.times p.disk := by
    intro u hu
    rw [← hb]
    exact hu.1
  refine ⟨p, ⟨(isOpen_sheet _ isOpen_ball).preimage hs, hm, ?_⟩, ?_⟩
  · intro u hu
    obtain ⟨hf', he'⟩ := hu.2
    have hf'' : AnalyticAt ℂ f (γ u) := hb u ▸ hf'
    refine ⟨p.analytic _ (hm hu), (congrArg (Element.mk (s u).base) he').trans
      ((of_eq_of_base_eq (hb u) hf' hf'').trans (of_eq_iff.mpr ?_))⟩
    exact (ha'.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hm hu))).symm
  · exact ⟨hD.symm ▸ mem_ball_self hr, hf, eq_of_heq (Element.mk.inj he).2⟩

private theorem Tracks.agree (hp : p.Tracks γ s) (hq : q.Tracks γ s)
    (ht : (p.times ∩ q.times).Nonempty) : EqOn p.value q.value (p.disk ∩ q.disk) := by
  obtain ⟨t, ht, ht'⟩ := ht
  obtain ⟨_, he⟩ := hp.follows t ht
  obtain ⟨_, he'⟩ := hq.follows t ht'
  exact (p.analytic.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (q.analytic.mono inter_subset_right) ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    ⟨hp.maps ht, hq.maps ht'⟩ (of_eq_iff.mp (he.symm.trans he'))

private theorem Tracks.endpoint {t : unitInterval} {f : ℂ → ℂ} {z : ℂ} {hf : AnalyticAt ℂ f z}
    (hp : p.Tracks γ s) (ht : t ∈ p.times) (he : γ t = z) (hs : s t = of hf) :
    (p.value : Germ (𝓝 z) ℂ) = f := by
  subst z
  obtain ⟨_, he'⟩ := hp.follows t ht
  exact Germ.coe_eq.mpr (of_eq_iff.mp (he'.symm.trans hs))

end ResiduePatch

theorem Lift.residueTransport (h : Lift γ a b) : ResidueTransport γ a b := by
  classical
  obtain ⟨f, g, hf, hg, rfl, rfl, s, hs⟩ := h
  choose P hP hmem using ResiduePatch.tracks_exists s.continuous hs
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun t ↦ (P t).times)
    (fun t ↦ (hP t).isOpen) (fun t _ ↦ mem_iUnion.mpr ⟨t, hmem t⟩)
  have ht (p : ResiduePatch) (hp : p ∈ T.image P) : p.Tracks γ s := by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp
    exact hP t
  refine ⟨T.image P, ⟨?_, fun p hp ↦ ⟨(ht p hp).isOpen, (ht p hp).maps⟩⟩,
    fun p hp q hq ↦ (ht p hp).agree (ht q hq),
    fun p hp h₀ ↦ (ht p hp).endpoint h₀ γ.source s.source,
    fun p hp h₁ ↦ (ht p hp).endpoint h₁ γ.target s.target⟩
  intro t
  obtain ⟨u, hu, htu⟩ := mem_iUnion₂.mp (hT (mem_univ t))
  exact ⟨P u, Finset.mem_image_of_mem P hu, htu⟩

theorem ResidueTransport.lift (h : ResidueTransport γ a b) : Lift γ a b := by
  obtain ⟨S, ⟨hcov, hpatch⟩, hagree, h₀, h₁⟩ := h
  choose P hP hmem using hcov
  have hm (t) := (hpatch _ (hP t)).2
  have ha (t) := (P t).analytic (γ t) (hm t (hmem t))
  let s := fun t ↦ of (ha t)
  have hc : Continuous s := by
    rw [continuous_def]
    intro U hU
    rw [isOpen_iff_mem_nhds]
    intro t ht
    filter_upwards [(hpatch _ (hP t)).1.eventually_mem (hmem t),
      γ.continuous.continuousAt.eventually (hU _ _ (ha t) ht)] with u hu hu'
    have he := hagree _ (hP u) _ (hP t) ⟨u, hmem u, hu⟩
    have he' : s u = of ((P t).analytic _ (hm t hu)) :=
      of_eq_iff.mpr (he.eventuallyEq_of_mem ((isOpen_ball.inter isOpen_ball).mem_nhds
        ⟨hm u (hmem u), hm t hu⟩))
    change s u ∈ U
    rw [he']
    exact hu' _
  have hf : AnalyticAt ℂ (P 0).value x := γ.source ▸ ha 0
  have hg : AnalyticAt ℂ (P 1).value y := γ.target ▸ ha 1
  exact ⟨_, _, hf, hg, h₀ _ (hP 0) (hmem 0), h₁ _ (hP 1) (hmem 1),
    ⟨⟨s, hc⟩, of_eq_of_base_eq γ.source (ha 0) hf, of_eq_of_base_eq γ.target (ha 1) hg⟩,
    fun _ ↦ rfl⟩

/-- Analytic continuation between arbitrary prescribed germs is equivalent to a finite
time cover by algebraic charts whose scalar residues agree on the required overlaps. -/
theorem lift_iff_residueTransport : Lift γ a b ↔ ResidueTransport γ a b :=
  ⟨Lift.residueTransport, ResidueTransport.lift⟩

theorem mem_domain_iff_residueTransport : a ∈ domain γ ↔ ∃ b, ResidueTransport γ a b := by
  simp only [mem_domain, lift_iff_residueTransport]

theorem continuation_iff_residueTransport (a : domain γ) (b : domain γ.symm) :
    continuation γ a = b ↔ ResidueTransport γ a.val b.val :=
  (continuation_iff a b).trans lift_iff_residueTransport

end

end TDCSG.Continuation.AnalyticPath

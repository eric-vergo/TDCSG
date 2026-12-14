/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.NaturalBoundaryLine
public import TDCSG.Continuation.WordAtlas

/-!
# Exact path domain at a natural line

The sheet of the initial function is both open and closed in the space of
holomorphic elements. This handles arbitrary paths, including tangencies.
-/

@[expose] public section

open Filter Set Topology Metric

namespace TDCSG.Continuation.NaturalBoundary

noncomputable section

open Element AnalyticPath

variable {a : ℝ} {F P R : ℂ → ℂ} {x y : ℂ} {γ : Path x y}

/-- A function defined by its values on a left half-plane, with a natural line
even for meromorphic continuation. Values outside the half-plane are ignored. -/
structure NaturalLine (a : ℝ) (F : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ F {z | z.re < a}
  obstruction : ∀ ⦃s : ℂ⦄, s.re = a → ∀ ⦃f : ℂ → ℂ⦄, MeromorphicAt f s →
    ¬ f =ᶠ[𝓝[{z | z.re < a}] s] F

theorem naturalLine_series (a : ℝ) : NaturalLine a (series a) :=
  ⟨analyticOnNhd_series a, fun _ hs _ hf ↦ no_meromorphic hs hf⟩

/-- The formula with the dyadic series is needed only near the proposed line.
The multiplier and correction may depend on the boundary point. -/
theorem naturalLine_of_local (ha : AnalyticOnNhd ℂ F {z | z.re < a})
    (h : ∀ s : ℂ, s.re = a → ∃ P R : ℂ → ℂ, MeromorphicAt P s ∧
      (¬ ∀ᶠ z in 𝓝[≠] s, P z = 0) ∧ MeromorphicAt R s ∧
      F =ᶠ[𝓝[{z | z.re < a}] s] (fun z ↦ P z * series a z + R z)) :
    NaturalLine a F := by
  refine ⟨ha, fun s hs f hf he ↦ ?_⟩
  obtain ⟨P, R, hP, hn, hR, he'⟩ := h s hs
  exact no_meromorphic_mul_add hs hP hn hR hf (he.trans he')

theorem naturalLine_mul_add (hP : AnalyticOnNhd ℂ P {z | z.re ≤ a})
    (hR : AnalyticOnNhd ℂ R {z | z.re ≤ a})
    (hn : ∀ s : ℂ, s.re = a → P s ≠ 0) :
    NaturalLine a (fun z ↦ P z * series a z + R z) := by
  apply naturalLine_of_local
  · intro z hz
    have hz' : z.re ≤ a := (show z.re < a from hz).le
    exact ((hP _ hz').mul (analyticOnNhd_series a _ hz)).add (hR _ hz')
  intro s hs
  refine ⟨P, R, (hP _ hs.le).meromorphicAt, ?_, (hR _ hs.le).meromorphicAt, .rfl⟩
  intro he
  have hne := (hP _ hs.le).continuousAt.eventually_ne (hn s hs)
  exact (he.and (eventually_nhdsWithin_of_eventually_nhds hne)).exists.elim
    (fun _ h ↦ h.2 h.1)

/-- A finite collection of derivative readings at interior points cannot distinguish
a prescribed entire function from a function with this natural boundary.
The orders may depend on the point. -/
theorem exists_matching (a : ℝ) (S : Finset ℂ) (m : ℂ → ℕ)
    (hS : ∀ z ∈ S, z.re < a) (hR : ∀ z : ℂ, AnalyticAt ℂ R z) :
    ∃ G, NaturalLine a G ∧
      ∀ z ∈ S, ∀ j ≤ m z, iteratedDeriv j G z = iteratedDeriv j R z := by
  classical
  let P (T : Finset ℂ) (w : ℂ) := ∏ z ∈ T, (w - z) ^ (m z + 1)
  have hP (T : Finset ℂ) (w : ℂ) : AnalyticAt ℂ (P T) w :=
    Finset.analyticAt_fun_prod _ fun _ _ ↦ by fun_prop
  have hn (w : ℂ) (hw : w.re = a) : P S w ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro z hz
    exact pow_ne_zero _ (sub_ne_zero.mpr (fun he ↦ (hS z hz).ne (he ▸ hw)))
  refine ⟨_, naturalLine_mul_add (fun w _ ↦ hP S w) (fun w _ ↦ hR w) hn, ?_⟩
  intro z hz j hj
  have hs := analyticOnNhd_series a z (hS z hz)
  have h := (hP S z).fun_mul hs
  rw [iteratedDeriv_fun_add h.contDiffAt (hR z).contDiffAt, add_eq_right]
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h).mp _ j (Nat.lt_succ_of_le hj)
  apply (natCast_le_analyticOrderAt h).mpr
  refine ⟨_, (hP (S.erase z) z).fun_mul hs, Eventually.of_forall fun w ↦ ?_⟩
  simp only [P, smul_eq_mul, ← mul_assoc]
  exact congrArg (· * series a w)
    (Finset.mul_prod_erase S (fun u ↦ (w - u) ^ (m u + 1)) hz).symm

namespace NaturalLine

theorem isClopen_sheet (h : NaturalLine a F) : IsClopen (sheet F {z | z.re < a}) := by
  refine ⟨isOpen_compl_iff.mp ?_, isOpen_sheet _ (isOpen_left a)⟩
  intro f s hf hs
  by_cases hsa : a < s.re
  · filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).eventually_mem hsa]
      with z hz hz' hz''
    exact (show a < z.re from hz).not_ge (show z.re < a from hz''.1).le
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  have ha : AnalyticOnNhd ℂ f (ball s r) := fun _ hz ↦ hr' hz
  filter_upwards [ball_mem_nhds s hr] with z hz hz' hz''
  obtain ⟨hz₁, hz₂, he⟩ := hz''
  have he' : f =ᶠ[𝓝 z] F := (HolGerm.of_eq_iff (hf := hz') (hg := hz₂)).mp he
  have heq := (ha.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (h.analytic.mono inter_subset_right) ((convex_ball s r).inter (convex_left a)).isPreconnected
    ⟨hz, hz₁⟩ he'
  rcases (le_of_not_gt hsa).eq_or_lt with heq' | hlt
  · exact h.obstruction heq' hf.meromorphicAt
      (heq.eventuallyEq_of_mem (Metric.mem_nhdsWithin_iff.mpr ⟨r, hr, Subset.rfl⟩))
  apply hs
  exact ⟨hlt, h.analytic s hlt, (HolGerm.of_eq_iff (hf := hf) (hg := h.analytic s hlt)).mpr
    (heq.eventuallyEq_of_mem (inter_mem (ball_mem_nhds s hr) ((isOpen_left a).mem_nhds hlt)))⟩

theorem lift (h : NaturalLine a F) (hγ : ∀ t, (γ t).re < a) :
    Lift γ F F := by
  have hx : x.re < a := γ.source ▸ hγ 0
  have hy : y.re < a := γ.target ▸ hγ 1
  have he {u v : ℂ} (huv : u = v) (hu : AnalyticAt ℂ F u) (hv : AnalyticAt ℂ F v) :
      of hu = of hv := by subst v; rfl
  refine ⟨F, F, h.analytic _ hx, h.analytic _ hy, rfl, rfl, ?_, ?_⟩
  · exact ⟨⟨fun t ↦ of (h.analytic _ (hγ t)), (continuous_sectionOf h.analytic).comp
      (γ.continuous.subtype_mk hγ)⟩, he γ.source _ _, he γ.target _ _⟩
  · exact fun _ ↦ rfl

/-- All visits count, including those between the endpoints. -/
theorem mem_domain_iff (h : NaturalLine a F) (hx : x.re < a) :
    (F : Germ (𝓝 x) ℂ) ∈ domain γ ↔ ∀ t, (γ t).re < a := by
  refine ⟨fun hm ↦ ?_, fun hγ ↦ mem_domain.mpr ⟨_, h.lift hγ⟩⟩
  obtain ⟨_, f, g, hf, hg, he, _, p, hp⟩ := mem_domain.mp hm
  have h₀ : p 0 ∈ sheet F {z | z.re < a} := by
    rw [p.source, (of_eq_iff (hf := hf) (hg := h.analytic x hx)).mpr (Germ.coe_eq.mp he)]
    exact ⟨hx, h.analytic _ hx, rfl⟩
  have hall := (h.isClopen_sheet.preimage p.continuous).eq_univ ⟨0, h₀⟩
  intro t
  have ht : p t ∈ sheet F {z | z.re < a} := Set.eq_univ_iff_forall.mp hall t
  rw [← hp t]
  exact ht.1

theorem lift_iff (h : NaturalLine a F) (hx : x.re < a) (u : Germ (𝓝 y) ℂ) :
    Lift γ F u ↔ (∀ t, (γ t).re < a) ∧ u = (F : Germ (𝓝 y) ℂ) := by
  constructor
  · intro hl
    have hγ := (h.mem_domain_iff hx).mp (mem_domain.mpr ⟨_, hl⟩)
    exact ⟨hγ, hl.unique (h.lift hγ)⟩
  · rintro ⟨hγ, rfl⟩
    exact h.lift hγ

/-- The graph of continuation on each universal disk-word chart. -/
theorem wordTransport_iff (h : NaturalLine a F) {D : ResidueChart}
    (hD : UniversalWordChart D) (hx : x.re < a) (u : Germ (𝓝 y) ℂ) :
    WordTransport D γ F u ↔ (∀ t, (γ t).re < a) ∧ u = (F : Germ (𝓝 y) ℂ) :=
  (lift_iff_wordTransport hD).symm.trans (h.lift_iff hx u)

end NaturalLine

end

end TDCSG.Continuation.NaturalBoundary

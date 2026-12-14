/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.PeriodicSeriesPole
public import TDCSG.Continuation.WordAtlas

/-!
# Exact path domain of a periodic Dirichlet series

The coordinate difference times the continued series is entire. Transporting this
product to any visit to one forces the mean to vanish. Conversely the explicit
functions supply lifts on all admissible paths.
-/

@[expose] public section

open Filter Set Finset Topology

namespace TDCSG.Continuation.PeriodicSeries

noncomputable section

variable {q b k : ℕ} {a : ℕ → ℂ} {s : ℂ}

open AnalyticPath Element

variable {x y : ℂ} {γ : Path x y}

/-- At mean zero use the entire chart, including its value at one.
Otherwise the choice at the excluded pole is immaterial. -/
def extension (q : ℕ) (a : ℕ → ℂ) : ℂ → ℂ :=
  if mean q a = 0 then PeriodicSeries.entire q a else quotient q a

theorem centered_of_mean_zero (hq : 0 < q) (ha : Function.Periodic a q) (hm : mean q a = 0) :
    Centered q a := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  exact ⟨hq, ha, (div_eq_zero_iff.mp hm).resolve_right hq'⟩

theorem extension_eq_series (hq : 0 < q) (ha : Function.Periodic a q) (hs : 1 < s.re) :
    extension q a s = series 0 a s := by
  unfold extension
  split
  · exact entire_eq_series (centered_of_mean_zero hq ha (by assumption)) hs
  · exact quotient_eq_series hq ha hs

theorem analyticAt_extension (hq : 0 < q) (ha : Function.Periodic a q)
    (hs : mean q a = 0 ∨ s ≠ 1) : AnalyticAt ℂ (extension q a) s := by
  unfold extension
  split
  · exact analyticAt_entire (centered_of_mean_zero hq ha (by assumption)) s
  · exact analyticAt_quotient hq ha (hs.resolve_left (by assumption))

private theorem lift_along {f : ℂ → ℂ} (hf : ∀ t, AnalyticAt ℂ f (γ t)) :
    Lift γ f f := by
  have h : AnalyticOnNhd ℂ f (Set.range γ) := by
    rintro _ ⟨t, rfl⟩
    exact hf t
  have hx : AnalyticAt ℂ f x := γ.source ▸ hf 0
  have hy : AnalyticAt ℂ f y := γ.target ▸ hf 1
  have he {u v : ℂ} (huv : u = v) (hu : AnalyticAt ℂ f u) (hv : AnalyticAt ℂ f v) :
      of hu = of hv := by subst v; rfl
  refine ⟨f, f, hx, hy, rfl, rfl, ?_, ?_⟩
  · exact ⟨⟨fun t ↦ of (hf t), (continuous_sectionOf h).comp
      (γ.continuous.subtype_mk (fun t ↦ Set.mem_range_self t))⟩,
      he γ.source _ _, he γ.target _ _⟩
  · exact fun _ ↦ rfl

theorem lift_series (hq : 0 < q) (ha : Function.Periodic a q) (hx : 1 < x.re)
    (hγ : mean q a = 0 ∨ ∀ t, γ t ≠ 1) : Lift γ (series 0 a) (extension q a) := by
  have he : (series 0 a : Germ (𝓝 x) ℂ) = extension q a := by
    apply Germ.coe_eq.mpr
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).eventually_mem hx]
      with w hw using (extension_eq_series hq ha hw).symm
  rw [he]
  exact lift_along (fun t ↦ analyticAt_extension hq ha (hγ.imp_right (· t)))

private theorem visit_one (hm : (series 0 a : Germ (𝓝 x) ℂ) ∈ domain γ)
    (ht : ∃ t, γ t = 1) :
    ∃ (δ : Path x 1) (u : ℂ → ℂ), Lift δ (series 0 a) u := by
  obtain ⟨t, ht⟩ := ht
  obtain ⟨_, f, _, hf, _, he, _, p, hp⟩ := mem_domain.mp hm
  have hu : ∃ (u : ℂ → ℂ) (h : AnalyticAt ℂ u 1), p t = of h := by
    have hb := (hp t).trans ht
    rw [← hb]
    exact (p t).exists_rep
  obtain ⟨u, hu, hu'⟩ := hu
  let δ : Path x 1 := ⟨⟨fun v ↦ γ (t * v), by fun_prop⟩, by simp, by simp [ht]⟩
  exact ⟨δ, u, f, u, hf, hu, he, rfl, ⟨⟨fun v ↦ p (t * v), by fun_prop⟩,
    by simp, by simp [hu']⟩, fun _ ↦ hp _⟩

/-- The only obstruction for a germ from the initial half-plane is a path
visiting one with nonzero mean. The visit can occur at an interior time. -/
theorem mem_domain_iff (hq : 0 < q) (ha : Function.Periodic a q) (hx : 1 < x.re) :
    (series 0 a : Germ (𝓝 x) ℂ) ∈ domain γ ↔ mean q a = 0 ∨ ∀ t, γ t ≠ 1 := by
  refine ⟨fun hm ↦ ?_, fun hγ ↦ mem_domain.mpr ⟨_, lift_series hq ha hx hγ⟩⟩
  by_cases h : ∀ t, γ t ≠ 1
  · exact Or.inr h
  left
  push Not at h
  obtain ⟨δ, u, hu⟩ := visit_one hm h
  let z := fun s : ℂ ↦ s - 1
  have hz : ∀ s, AnalyticAt ℂ z s := fun _ ↦ analyticAt_id.sub analyticAt_const
  have hp := (AnalyticPath.entire δ hz).mul hu
  have he : (z : Germ (𝓝 x) ℂ) * series 0 a = cleared q a := by
    rw [← Germ.coe_mul]
    apply Germ.coe_eq.mpr
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).eventually_mem hx]
      with w hw
    have hw' : w ≠ 1 := by rintro rfl; simp at hw
    simp only [Pi.mul_apply, cleared, ite_eq_right hw', quotient_eq_series hq ha hw, z]
  rw [he, ← Germ.coe_mul] at hp
  have he' :=
    (Germ.coe_eq.mp (hp.unique (AnalyticPath.entire δ (analyticAt_cleared hq ha)))).eq_of_nhds
  simpa [z, cleared] using he'.symm

/-- Full graph on any of the fixed disk-word charts, with an arbitrary target germ. -/
theorem wordTransport_iff {D : ResidueChart} (hD : UniversalWordChart D)
    (hq : 0 < q) (ha : Function.Periodic a q) (hx : 1 < x.re) (u : Germ (𝓝 y) ℂ) :
    WordTransport D γ (series 0 a) u ↔
      (mean q a = 0 ∨ ∀ t, γ t ≠ 1) ∧ u = (extension q a : Germ (𝓝 y) ℂ) := by
  rw [← lift_iff_wordTransport hD]
  constructor
  · intro h
    have hγ := (mem_domain_iff hq ha hx).mp (mem_domain.mpr ⟨_, h⟩)
    exact ⟨hγ, h.unique (lift_series hq ha hx hγ)⟩
  · rintro ⟨hγ, rfl⟩
    exact lift_series hq ha hx hγ

end

end TDCSG.Continuation.PeriodicSeries

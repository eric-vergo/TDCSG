/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.GermTaylor
import TDCSG.CriticalRadius.OrbitQuotient
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Germ transport near a strict return

The finite set of slopes upgrades separate continuity of the Taylor
coefficients to simultaneous local equality. One analytic function inducing
all nearby transports has an additional obstruction at accumulation points.
-/

@[expose] public section

open Set Filter Metric Topology TDCSG.CriticalRadius

namespace TDCSG.Continuation.ReturnGermLimit

variable {n : ℕ} {s : ℝ} {x y u : ℂ} {p : HolGerm x}

/-- Continuity at the source of each Taylor coefficient in local coordinates.
The tolerance must hold along every strict motion with a nearby endpoint. -/
def CoeffContinuous (n : ℕ) (s : ℝ) (p : HolGerm x) : Prop :=
  ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ δ > (0 : ℝ), ∀ y (a : Motion n s x y),
    dist y x < δ → dist ((a.transport p).coeff k) (p.coeff k) < ε

/-- One analytic function inducing all the transported germs near the source. -/
def LocalRepresentative (n : ℕ) (s : ℝ) (p : HolGerm x) : Prop :=
  ∃ f : ℂ → ℂ, ∀ᶠ y in 𝓝 x, ∃ hf : AnalyticAt ℂ f y,
    ∀ a : Motion n s x y, a.transport p = HolGerm.of hf

/-- A slope realized at endpoints arbitrarily close to the source, possibly there. -/
def NearSlope (n : ℕ) (s : ℝ) (x u : ℂ) : Prop :=
  x ∈ closure {y | ∃ a : Motion n s x y, a.slope = u}

theorem motion_iff (hn : n ≠ 0) : Nonempty (Motion n s x y) ↔ y ∈ strictOrbit n s x := by
  constructor
  · rintro ⟨a⟩
    obtain ⟨r, hr, h⟩ := a.legal
    exact ⟨r, hr, by simpa using h.eval_mem_orbit⟩
  rintro ⟨r, hr, h⟩
  rw [← image_reachableFrames_eq_orbit hn] at h
  obtain ⟨⟨v, b⟩, hb, rfl⟩ := h
  exact ⟨⟨v, r, hr, by simpa using (show ReachableFrame n r x (v, b) from hb)⟩⟩

theorem CoeffContinuous.pow_eq_one (h : CoeffContinuous n s p) (hu : NearSlope n s x u)
    (k : ℕ) (hk : p.coeff k ≠ 0) : u ^ k = 1 := by
  by_contra hne
  have hdiff : p.coeff k * u⁻¹ ^ k ≠ p.coeff k := by
    rwa [ne_eq, inv_pow, mul_eq_left₀ hk, inv_eq_one]
  obtain ⟨δ, hδ, hd⟩ := h k _ (dist_pos.mpr hdiff)
  obtain ⟨z, ⟨a, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp hu δ hδ
  have hl := hd z a (by rwa [dist_comm])
  rw [coeff_transport] at hl
  exact lt_irrefl _ hl

private theorem coeff_of_pow (a : Motion n s x y)
    (h : ∀ k, p.coeff k ≠ 0 → a.slope ^ k = 1) : (a.transport p).coeff = p.coeff := by
  funext k
  rw [coeff_transport]
  by_cases hk : p.coeff k = 0
  · rw [hk, zero_mul]
  rw [inv_pow, h k hk, inv_one, mul_one]

private theorem eventually_of_slopes (hn : n ≠ 0)
    (h : ∀ u, NearSlope n s x u → ∀ k, p.coeff k ≠ 0 → u ^ k = 1) :
    ∀ᶠ y in 𝓝 x, ∀ a : Motion n s x y, (a.transport p).coeff = p.coeff := by
  have he : ∀ᶠ y in 𝓝 x, ∀ u ∈ {u : ℂ | u ^ n = 1},
      (∃ a : Motion n s x y, a.slope = u) → NearSlope n s x u := by
    apply (eventually_all_finite (finite_setOf_pow_eq_one hn)).mpr
    intro u _
    by_cases hu : NearSlope n s x u
    · exact Eventually.of_forall fun _ _ ↦ hu
    rw [NearSlope, mem_closure_iff_frequently, not_frequently] at hu
    exact hu.mono fun _ hy ha ↦ (hy ha).elim
  filter_upwards [he] with y hy a
  exact coeff_of_pow a (h _ (hy _ (a.slope_pow hn) ⟨a, rfl⟩))

private theorem continuous_of_eventually (h : ∀ᶠ y in 𝓝 x,
    ∀ a : Motion n s x y, (a.transport p).coeff = p.coeff) : CoeffContinuous n s p := by
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp h
  exact fun _ _ hε ↦ ⟨δ, hδ, fun _ a ha ↦ by rwa [hd ha a, dist_self]⟩

/-- A test on the finite set of limiting slopes. -/
theorem coeff_iff (hn : n ≠ 0) (p : HolGerm x) :
    CoeffContinuous n s p ↔ ∀ u, NearSlope n s x u → ∀ k, p.coeff k ≠ 0 → u ^ k = 1 :=
  ⟨fun h _ hu ↦ h.pow_eq_one hu, fun h ↦ continuous_of_eventually (eventually_of_slopes hn h)⟩

/-- One neighborhood works for all coefficients with zero error. -/
theorem coeff_iff_eventually (hn : n ≠ 0) (p : HolGerm x) :
    CoeffContinuous n s p ↔
      ∀ᶠ y in 𝓝 x, ∀ a : Motion n s x y, (a.transport p).coeff = p.coeff :=
  ⟨fun h ↦ eventually_of_slopes hn ((coeff_iff hn p).mp h), continuous_of_eventually⟩

theorem CoeffContinuous.pathIndependent (h : CoeffContinuous n s p) (hn : n ≠ 0) :
    PathIndependent n s p :=
  (pathIndependent_iff hn p).mpr fun a ↦
    HolGerm.coeff_injective (((coeff_iff_eventually hn p).mp h).self_of_nhds a)

/-- Divisibility by the order suffices at every endpoint. -/
theorem coeff_eq_of_dvd (hn : n ≠ 0) (h : ∀ k, p.coeff k ≠ 0 → n ∣ k)
    (a : Motion n s x y) : (a.transport p).coeff = p.coeff := by
  apply coeff_of_pow
  intro k hk
  obtain ⟨j, rfl⟩ := h k hk
  rw [pow_mul, a.slope_pow hn, one_pow]

theorem coeff_iff_of_primitive (hn : n ≠ 0) (hu : NearSlope n s x u)
    (hp : IsPrimitiveRoot u n) (p : HolGerm x) :
    CoeffContinuous n s p ↔ ∀ k, p.coeff k ≠ 0 → n ∣ k :=
  ⟨fun h k hk ↦ (hp.pow_eq_one_iff_dvd k).mp (h.pow_eq_one hu k hk),
    fun h ↦ continuous_of_eventually (Eventually.of_forall fun _ ↦ coeff_eq_of_dvd hn h)⟩

private theorem representative_of_constant (h : p.val.IsConstant) :
    LocalRepresentative n s p := by
  obtain ⟨f, hf, rfl⟩ := p.exists_rep
  obtain ⟨c, hc⟩ := h
  refine ⟨fun _ ↦ c, Eventually.of_forall fun y ↦ ⟨analyticAt_const, fun a ↦ ?_⟩⟩
  rw [Motion.transport_of, HolGerm.of_eq_iff]
  exact a.back_tendsto.eventually hc

/-- At a nonisolated source the value alone forces the representative to be constant. -/
theorem representative_iff_of_accPt (hn : n ≠ 0) (ha : AccPt x (𝓟 (strictOrbit n s x)))
    (p : HolGerm x) : LocalRepresentative n s p ↔ p.val.IsConstant := by
  refine ⟨?_, representative_of_constant⟩
  rintro ⟨f, h⟩
  obtain ⟨hf, he⟩ := h.self_of_nhds
  have hp := he (Motion.refl n s x)
  rw [Motion.transport_refl] at hp
  rw [hp]
  refine ⟨f x, (hf.frequently_eq_iff_eventually_eq (g := fun _ ↦ f x) analyticAt_const).mp ?_⟩
  apply frequently_nhdsWithin_iff.mpr
  refine ((accPt_iff_frequently.mp ha).and_eventually h).mono ?_
  rintro y ⟨⟨hne, hy⟩, hfy, hey⟩
  obtain ⟨a⟩ := (motion_iff hn).mpr hy
  have heq := hey a
  rw [hp, Motion.transport_of, HolGerm.of_eq_iff] at heq
  exact ⟨by simpa using heq.eq_of_nhds.symm, hne⟩

/-- At an isolated source it suffices to pass the ordinary loop test. -/
theorem representative_iff_of_isolated (hn : n ≠ 0) (ha : ¬ AccPt x (𝓟 (strictOrbit n s x)))
    (p : HolGerm x) : LocalRepresentative n s p ↔ PathIndependent n s p := by
  rw [pathIndependent_iff hn]
  constructor
  · rintro ⟨f, h⟩ a
    obtain ⟨_, he⟩ := h.self_of_nhds
    exact (he a).trans ((he (.refl n s x)).symm.trans (Motion.transport_refl n s p))
  intro h
  rw [accPt_iff_frequently, not_frequently] at ha
  obtain ⟨f, hf, rfl⟩ := p.exists_rep
  refine ⟨f, ?_⟩
  filter_upwards [ha, hf.eventually_analyticAt] with y hy hfy
  refine ⟨hfy, fun a ↦ ?_⟩
  have he : y = x := by_contra fun hne ↦ hy ⟨hne, (motion_iff hn).mp ⟨a⟩⟩
  subst y
  exact h a

theorem representative_iff (hn : n ≠ 0) (p : HolGerm x) :
    LocalRepresentative n s p ↔ p.val.IsConstant ∨
      PathIndependent n s p ∧ ¬ AccPt x (𝓟 (strictOrbit n s x)) := by
  by_cases ha : AccPt x (𝓟 (strictOrbit n s x))
  · simp [ha, representative_iff_of_accPt hn ha]
  simp only [ha, not_false_eq_true, and_true]
  exact ⟨fun h ↦ .inr ((representative_iff_of_isolated hn ha p).mp h),
    fun h ↦ h.elim representative_of_constant (representative_iff_of_isolated hn ha p).mpr⟩

end TDCSG.Continuation.ReturnGermLimit

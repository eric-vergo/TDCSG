/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.Germ
public import Mathlib.Analysis.Analytic.OfScalars

/-!
# Taylor coordinates on the space of germs

Transport multiplies coefficient number `k` by the inverse slope to the power `k`.
For a primitive loop of order `n`, its fixed germs have support in the multiples of `n`.
-/

@[expose] public section

open Filter Topology FormalMultilinearSeries

namespace TDCSG.Continuation

noncomputable section

variable {n : ℕ} {r : ℝ} {x y : ℂ} {f : ℂ → ℂ}

namespace HolGerm

theorem exists_series (p : HolGerm x) :
    ∃ q : FormalMultilinearSeries ℂ ℂ ℂ,
      ∀ (f : ℂ → ℂ) (hf : AnalyticAt ℂ f x), p = of hf → HasFPowerSeriesAt f q x := by
  obtain ⟨g, hg, rfl⟩ := p.exists_rep
  obtain ⟨q, hq⟩ := hg
  exact ⟨q, fun _ _ he ↦ hq.congr (of_eq_iff.mp he)⟩

/-- The ordinary Taylor coefficients in the local coordinate `z - x`. -/
def coeff (p : HolGerm x) : ℕ → ℂ := p.exists_series.choose.coeff

theorem hasSum (hf : AnalyticAt ℂ f x) :
    ∀ᶠ z in 𝓝 x, HasSum (fun k ↦ (z - x) ^ k * (of hf).coeff k) (f z) :=
  hasFPowerSeriesAt_iff'.mp ((of hf).exists_series.choose_spec f hf rfl)

/-- Taylor coefficients can be read from any convergent scalar expansion. -/
theorem coeff_eq (hf : AnalyticAt ℂ f x) {c : ℕ → ℂ}
    (hc : ∀ᶠ z in 𝓝 x, HasSum (fun k ↦ (z - x) ^ k * c k) (f z)) :
    (of hf).coeff = c := by
  have hp : HasFPowerSeriesAt f (ofScalars ℂ c) x := by
    rw [hasFPowerSeriesAt_iff']
    simpa only [coeff_ofScalars, smul_eq_mul] using hc
  funext k
  rw [coeff, ((of hf).exists_series.choose_spec f hf rfl).eq_formalMultilinearSeries hp,
    coeff_ofScalars]

theorem coeff_injective : Function.Injective (coeff (x := x)) := by
  intro p q h
  obtain ⟨f, hf, rfl⟩ := p.exists_rep
  obtain ⟨g, hg, rfl⟩ := q.exists_rep
  apply of_eq_iff.mpr
  filter_upwards [hasSum hf, hasSum hg] with z h₁ h₂
  rw [h] at h₁
  exact h₁.unique h₂

end HolGerm

theorem coeff_transport (a : Motion n r x y) (p : HolGerm x) (k : ℕ) :
    (a.transport p).coeff k = p.coeff k * a.slope⁻¹ ^ k := by
  obtain ⟨f, hf, rfl⟩ := p.exists_rep
  rw [Motion.transport_of]
  refine congrFun (HolGerm.coeff_eq (a.back_analytic hf)
    (c := fun j ↦ (HolGerm.of hf).coeff j * a.slope⁻¹ ^ j) ?_) k
  filter_upwards [a.back_tendsto.eventually (HolGerm.hasSum hf)] with z hz
  convert hz using 1 <;> try rfl
  funext j
  simp only [Motion.back, add_sub_cancel_left, mul_pow]
  ring

/-- A loop fixes a germ exactly when it fixes every nonzero Taylor term. -/
theorem transport_eq_iff (a : Motion n r x x) (p : HolGerm x) :
    a.transport p = p ↔ ∀ k, p.coeff k ≠ 0 → a.slope ^ k = 1 := by
  rw [← HolGerm.coeff_injective.eq_iff, funext_iff]
  apply forall_congr'
  intro k
  by_cases hk : p.coeff k = 0
  · simp [coeff_transport, hk]
  rw [coeff_transport, inv_pow, mul_eq_left₀ hk, inv_eq_one]
  tauto

/-- A loop with primitive derivative detects path independence for the entire orbit. -/
theorem pathIndependent_iff_of_primitive (hn : n ≠ 0) (a : Motion n r x x)
    (ha : IsPrimitiveRoot a.slope n) (p : HolGerm x) :
    PathIndependent n r p ↔ ∀ k, p.coeff k ≠ 0 → n ∣ k := by
  rw [pathIndependent_iff hn]
  constructor
  · exact fun h k hk ↦ (ha.pow_eq_one_iff_dvd k).mp ((transport_eq_iff a p).mp (h a) k hk)
  · intro h b
    apply (transport_eq_iff b p).mpr
    intro k hk
    obtain ⟨j, rfl⟩ := h k hk
    rw [pow_mul, b.slope_pow hn, one_pow]

end

end TDCSG.Continuation

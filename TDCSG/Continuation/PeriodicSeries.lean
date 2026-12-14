/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.PeriodicSeriesExamples
public import TDCSG.Continuation.PeriodicSeriesTail

/-!
# Continuation of Dirichlet series with periodic coefficients

`continuation` states the analytic result directly for an ordinary Dirichlet
series. See `mem_domain_iff` and `wordTransport_iff` for the exact path domain
and endpoint, and `norm_entire_sub_truncate_le` for certified finite estimates.
-/

@[expose] public section

open Filter Set Finset Topology

namespace TDCSG.Continuation.PeriodicSeries

noncomputable section

variable {q b k : ℕ} {a : ℕ → ℂ} {s : ℂ}

theorem hasSum_extension (hq : 0 < q) (ha : Function.Periodic a q) (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ a (n + 1) / ((n : ℂ) + 1) ^ s) (extension q a s) := by
  rw [extension_eq_series hq ha hs]
  apply (summable_series hq ha (k := 0) (s := s) (by simpa)).hasSum.congr_fun
  intro n
  simp [delta, div_eq_mul_inv, Complex.cpow_neg]

/-- The entire chart of a centered sequence and the two-base quotient agree
at every point where the quotient is used. -/
theorem extension_eq_quotient (hq : 0 < q) (ha : Function.Periodic a q) (hs : s ≠ 1) :
    extension q a s = quotient q a s := by
  by_cases hm : mean q a = 0
  · have h₁ : AnalyticOnNhd ℂ (fun z ↦ (z - 1) * extension q a z) univ :=
      fun z _ ↦ (analyticAt_id.sub analyticAt_const).mul (analyticAt_extension hq ha (.inl hm))
    have h₂ : AnalyticOnNhd ℂ (cleared q a) univ := fun z _ ↦ analyticAt_cleared hq ha z
    have he : (fun z ↦ (z - 1) * extension q a z) = cleared q a := by
      refine h₁.eq_of_eventuallyEq h₂ (z₀ := 2) ?_
      have hx : 1 < (2 : ℂ).re := by norm_num
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).eventually_mem hx]
        with w hw
      have hw' : w ≠ 1 := by rintro rfl; simp at hw
      rw [cleared, ite_eq_right hw', extension_eq_series hq ha hw, quotient_eq_series hq ha hw]
    exact mul_left_cancel₀ (sub_ne_zero.mpr hs) ((congrFun he s).trans (ite_eq_right hs))
  · simp [extension, hm]

/-- For every positive period the Dirichlet series has a single-valued continuation.
It is entire at mean zero. Otherwise it has exactly one simple pole with the
specified residue. -/
theorem continuation (hq : 0 < q) (ha : Function.Periodic a q) :
    ∃ F : ℂ → ℂ,
      (∀ s : ℂ, 1 < s.re → HasSum (fun n : ℕ ↦ a (n + 1) / ((n : ℂ) + 1) ^ s) (F s)) ∧
      (∀ s, mean q a = 0 ∨ s ≠ 1 → AnalyticAt ℂ F s) ∧
      (∀ s, AnalyticAt ℂ (fun z ↦ if z = 1 then mean q a else (z - 1) * F z) s) ∧
      Tendsto (fun s ↦ (s - 1) * F s) (𝓝[≠] 1) (𝓝 (mean q a)) := by
  refine ⟨extension q a, fun _ ↦ hasSum_extension hq ha, fun _ ↦ analyticAt_extension hq ha,
    ?_, ?_⟩
  · have he : (fun z ↦ if z = 1 then mean q a else (z - 1) * extension q a z) = cleared q a := by
      funext z
      unfold cleared
      split
      · rfl
      · rw [extension_eq_quotient hq ha (by assumption)]
    rw [he]
    exact analyticAt_cleared hq ha
  · refine (tendsto_residue hq ha).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [extension_eq_quotient hq ha (show z ≠ 1 from hz)]

end

end TDCSG.Continuation.PeriodicSeries

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.PeriodicSeries
public import Mathlib.NumberTheory.LSeries.ZMod

/-!
# Downstream check against the Hurwitz zeta construction

This comparison imports both independently proved continuations. The module
`PeriodicSeries` itself does not use the L-function API.
-/

@[expose] public section

open Filter Topology Set

namespace TDCSG.Continuation.PeriodicSeries

variable {q : ℕ} [NeZero q] (a : ZMod q → ℂ) {s : ℂ}

/-- The periodic continuation agrees with the congruence L-function everywhere
on the punctured plane, including the zeros of each individual base factor. -/
theorem extension_eq_LFunction (hs : s ≠ 1) :
    extension q (fun n ↦ a n) s = ZMod.LFunction a s := by
  have hq := NeZero.pos q
  have ha : Function.Periodic (fun n : ℕ ↦ a n) q := by
    intro n
    simp
  have he : AnalyticOnNhd ℂ (extension q (fun n ↦ a n)) ({1}ᶜ : Set ℂ) :=
    fun _ hw ↦ analyticAt_extension hq ha (.inr hw)
  have hf : AnalyticOnNhd ℂ (ZMod.LFunction a) ({1}ᶜ : Set ℂ) :=
    DifferentiableOn.analyticOnNhd (fun w hw ↦ (ZMod.differentiableAt_LFunction a w
      (.inl hw)).differentiableWithinAt) isOpen_compl_singleton
  have hc := (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  refine he.eqOn_of_preconnected_of_eventuallyEq hf hc (z₀ := 2) (by simp) ?_ hs
  have hV : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hV] with w hw
  rw [ZMod.LFunction_eq_LSeries a hw, LSeries, (ZMod.LSeriesSummable_of_one_lt_re a hw
    |>.tsum_eq_zero_add), LSeries.term_zero, zero_add]
  symm
  apply HasSum.tsum_eq
  apply (hasSum_extension hq ha hw).congr_fun
  intro n
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
  simp

end TDCSG.Continuation.PeriodicSeries

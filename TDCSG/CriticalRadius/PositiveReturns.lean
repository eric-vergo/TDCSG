/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalOrbit
import TDCSG.CriticalRadius.LineReturnMotion
import TDCSG.CriticalRadius.StrictOrbit

/-!
# Positive returns on a horizontal interval

A finite family of translations that returns every point of an open interval to a smaller
closed interval forces critical-radius algebraicity when one additive function strictly
increases on all those translations.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalWalk

open Complex Set

/-- An interval of orbit returns that strictly increase a common additive function gives
an infinite orbit. -/
theorem infinite_GG_of_positive_returns {n : ℕ} {V : ℂ} (hV : V ≠ 0) {r y a b : ℝ}
    (hab : a ≤ b) (h : ℝ →+ ℝ)
    (hcover : ∀ x ∈ Icc a b, ∃ d : ℝ, 0 < h d ∧ x + d ∈ Icc a b ∧
      V * linePoint (x + d) y ∈ orbit n n r r (V * linePoint x y)) : Infinite (GG n n r r) := by
  let p (x : ℝ) := V * linePoint x y
  have hp : Function.Injective p := by
    intro x z hxz
    simpa only [linePoint_re] using congrArg Complex.re (mul_left_cancel₀ hV hxz)
  apply infinite_GG_of_infinite_orbit (p := p a)
  intro hfin
  let C := {x ∈ Icc a b | p x ∈ orbit n n r r (p a)}
  have hC : C.Finite := (hfin.preimage hp.injOn).inter_of_right _
  obtain ⟨x, hx, hmax⟩ := Set.exists_max_image C h hC
    ⟨a, left_mem_Icc.mpr hab, mem_orbit_self _ _ _ _ _⟩
  obtain ⟨d, hd, hxd, hmove⟩ := hcover x hx.1
  have hmem : x + d ∈ C := by
    refine ⟨hxd, ?_⟩
    rw [← orbit_eq_of_mem hx.2]
    exact hmove
  have hle := hmax _ hmem
  rw [map_add] at hle
  exact (lt_add_of_pos_right (h x) hd).not_ge hle

/-- A finite family of tested translations forces critical-radius algebraicity if it returns
every point of an open interval to a closed subinterval and each shift strictly increases a
common additive function. -/
theorem isAlgebraic_criticalRadius_of_positive_returns {ι : Type*} [Finite ι] {n : ℕ} {V : ℂ}
    (hV : V ≠ 0) (hValg : IsAlgebraic ℚ V) {F : ι → Finset ℂ} {d : ι → ℝ}
    (h : ℝ →+ ℝ) (hpos : ∀ i, 0 < h (d i))
    (hF : ∀ i z, z ∈ F i → IsAlgebraic ℚ z) (hreal : ∀ i, Realizes n V (d i) (F i))
    {A a b B y : ℝ} (hAa : A < a) (hab : a ≤ b) (hbB : b < B)
    (hcover : ∀ x ∈ Ioo A B, ∃ i, Valid (F i) (criticalRadius n / ‖V‖) y x ∧
      x + d i ∈ Icc a b) : IsAlgebraic ℚ (criticalRadius n) := by
  by_contra hr
  have hnorm := norm_pos_iff.mpr hV
  have hr' : ¬ IsAlgebraic ℚ (criticalRadius n / ‖V‖) := by
    intro hdiv
    exact hr (by simpa only [div_mul_cancel₀ _ hnorm.ne'] using hdiv.mul (isAlgebraic_norm hValg))
  obtain ⟨s, hs, y', l, u, hlu, hsmall⟩ :=
    exists_lt_radius_of_interval_return_cover hr' hF hAa hab hbB hcover
  refine ((lt_div_iff₀ hnorm).mp hs).not_ge (criticalRadius_le ?_)
  refine infinite_GG_of_positive_returns (y := y') hV hlu h fun x hx ↦ ?_
  obtain ⟨i, htest, hret⟩ := hsmall x hx
  exact ⟨d i, hpos i, hret, hreal i s y' x htest⟩

/-- Translating words that cover an open interval with positive returns to a closed subinterval
force critical-radius algebraicity. The interval endpoints and the chart height are arbitrary. -/
theorem isAlgebraic_criticalRadius_of_positive_word_returns {ι : Type*} [Finite ι] {n : ℕ}
    (hn : n ≠ 0) {V : ℂ} (hV : V ≠ 0) (hValg : IsAlgebraic ℚ V)
    {word : ι → List Letter} {d : ι → ℝ} (h : ℝ →+ ℝ) (hpos : ∀ i, 0 < h (d i))
    {A a b B y : ℝ} (hAa : A < a) (hab : a ≤ b) (hbB : b < B)
    (hglob : ∀ i z, globalWord n (word i) z = z + V * (d i : ℂ))
    (hcover : ∀ x ∈ Ioo A B, ∃ i,
      WordValid n (criticalRadius n) (word i) (V * linePoint x y) (V * linePoint x y) ∧
      x + d i ∈ Icc a b) : IsAlgebraic ℚ (criticalRadius n) := by
  choose F hF hreal htest using fun i ↦ exists_realizes_word_support hn hV hValg (hglob i)
  refine isAlgebraic_criticalRadius_of_positive_returns hV hValg h hpos hF hreal
    (y := y) hAa hab hbB fun x hx ↦ ?_
  obtain ⟨i, hvalid, hret⟩ := hcover x hx
  refine ⟨i, (htest i (criticalRadius n / ‖V‖) y x).mpr ?_, hret⟩
  rwa [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hV)]

end TDCSG.CriticalRadius.IntervalWalk

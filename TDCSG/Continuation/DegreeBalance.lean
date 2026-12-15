/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.DegreeBalanceArithmetic
public import TDCSG.Continuation.DegreeBalanceExample

/-!
# Exceptional readings at prescribed cyclotomic degree ratios

The cutoff for refinements may tend to infinity without losing the imposed degree ratio.
This keeps strict signs at finite samples and allows the final crossing weights to vary.
-/

@[expose] public section

namespace TDCSG.Continuation.DegreeBalance

open ExceptionalReading OpeningSynthesis CriticalRadius

/-- Any number of distinct exceptional weights above `a` can fail to distinguish two
principal rows with prescribed base tests and rational totient ratio `Y / X` (first over second). -/
theorem unbounded_ratio {u v X Y : ℕ} (hu : 0 < u) (hv : 0 < v) (hX : 0 < X) (hY : 0 < Y)
    (B k : ℕ) {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ Refines B u n ∧ Refines B v m ∧
      X * n.totient = Y * m.totient ∧
      Inequivalent (1 : DirichletCharacter ℂ n) (1 : DirichletCharacter ℂ m) ∧
      ∃ z : Fin k → ℝ, StrictAnti z ∧ ∀ i, z i ∈ Set.Ioo a 1 ∧
        principal n (z i) = principal m (z i) ∧ IsAlgebraic ℚ (z i) ∧ Irrational (z i) :=
  SeparationSynthesis.unbounded_with (P := fun n m ↦ X * n.totient = Y * m.totient)
    (fun _ _ R hn hm ↦ refines_ratio hn hm hX hY R) hu hv B k ha.1 ha.2

/-- The two disk experiments have prescribed residue counts and cyclotomic degree ratio
`Y / X` (first over second). Their principal readings tie at arbitrarily many weights chosen
together while their golden two-contact tests disagree at every bound. Taking `X = Y` gives
equal degrees. -/
theorem contrast_ratio {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) (d e k : ℕ) {a : ℝ}
    (ha : a ∈ Set.Ico (0 : ℝ) 1) (hd : d ≠ 0) (he : e ≠ 0) (he' : ¬ 5 ∣ e) :
    ∃ m n u v : ℕ, 1 < m ∧ 1 < n ∧ 1 < u ∧ 1 < v ∧
      Sturmian.SpellingReduction.multiplicity m n = d ∧
      Sturmian.SpellingReduction.multiplicity u v = e ∧
      X * Module.finrank ℚ (cyclotomicField (m.lcm n)) =
        Y * Module.finrank ℚ (cyclotomicField (u.lcm v)) ∧
      (∀ B : ℝ, GoldenTwoRims m n B ∧ ¬ GoldenTwoRims u v B) ∧
      ∃ z : Fin k → ℝ, StrictAnti z ∧ ∀ i, z i ∈ Set.Ioo a 1 ∧
        principal (m.lcm n) (z i) = principal (u.lcm v) (z i) ∧
        IsAlgebraic ℚ (z i) ∧ Irrational (z i) := by
  obtain ⟨m, n, u, v, hm, hn, hu, hv, hmnd, huve, h, hg, hz⟩ :=
    SeparationSynthesis.contrast_with (P := fun n m ↦ X * n.totient = Y * m.totient)
      (fun _ _ R hn hm ↦ refines_ratio hn hm hX hY R) d e k ha hd he he'
  have hmn := Nat.lcm_ne_zero (zero_lt_one.trans hm).ne' (zero_lt_one.trans hn).ne'
  have huv := Nat.lcm_ne_zero (zero_lt_one.trans hu).ne' (zero_lt_one.trans hv).ne'
  exact ⟨m, n, u, v, hm, hn, hu, hv, hmnd, huve, by
    simpa only [finrank_cyclotomicField_of_ne_zero hmn, finrank_cyclotomicField_of_ne_zero huv]
      using h, hg, hz⟩

end TDCSG.Continuation.DegreeBalance

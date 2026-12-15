/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.MixedChord

/-!
# Minimum radius for a fixed mixed-word menu

Vary the base while fixing the phase slope, chord vector and every permitted
signed spelling. Finite closed covers and bounded seeds give attainment, and
the derivation rules out a transcendental minimum.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.Sturmian.MixedChord

open Set Metric Filter Family Physics.SpinMask Walls.MixedSpelling
open scoped Topology

variable {m n : ℕ} {a x r : ℝ} {W : Finset Word} {c h : ℂ}

private theorem Covers.norm_le (H : Covers m n r W a c h) (hp : 0 < a) (ho : a < 1)
    (hh : h ≠ 0) : ‖c‖ ≤ r + 1 := by
  obtain ⟨w, hw, he, hv⟩ := H.1 0 ⟨le_rfl, by linarith⟩
  simp only [zero_smul, add_zero] at hv
  have hne : w ≠ [] := by
    rintro rfl
    have ha := he 0
    rw [point, zero_add] at ha
    exact (smul_ne_zero hp.ne' hh) ha.symm
  clear hw he
  induction w with
  | nil => exact (hne rfl).elim
  | cons block w ih =>
    obtain ⟨b, k⟩ := block
    by_cases hw : w = []
    · subst w
      exact (norm_le_dist_center c b).trans (add_le_add hv.2 le_rfl)
    · exact ih hv.1 hw

/-- A feasible finite menu has an attained algebraic minimum when the base varies.
That one minimizing base works at every mechanical phase. -/
theorem Record.minimum (H : Record m n r W a x c h) (hN : m.lcm n ≠ 0)
    (ha : Irrational a) (hp : 0 < a) (ho : a < 1) (hh : h ≠ 0) :
    ∃ R : ℝ, IsAlgebraic ℚ R ∧ ∃ c₀ : ℂ, (∀ y, Record m n R W a y c₀ h) ∧
      ∀ s y c', Record m n s W a y c' h → R ≤ s := by
  let S : Set (ℝ × ℂ) := {p | Covers m n p.1 W a p.2 h}
  let K : Set (ℝ × ℂ) := Icc 0 r ×ˢ closedBall (0 : ℂ) (r + 1)
  have hS : IsClosed S := isClosed_covers W a h
  have hb (s : ℝ) (z : ℂ) (H' : Covers m n s W a z h) (hs : s ≤ r) : (s, z) ∈ K := by
    have hr := zero_lt_one.trans (one_lt_of_infinite ((H'.record hp ho x).infinite_orbit hN ha hh))
    exact ⟨⟨hr.le, hs⟩, mem_closedBall_zero_iff.mpr
      ((H'.norm_le hp ho hh).trans (add_le_add hs le_rfl))⟩
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hne : (K ∩ S).Nonempty := ⟨(r, c), hb r c (H.covers ha hp ho hh) le_rfl,
    H.covers ha hp ho hh⟩
  obtain ⟨⟨R, c₀⟩, hmem, hmin⟩ :=
    (hK.inter_right hS).exists_isMinOn hne continuous_fst.continuousOn
  have hc : Covers m n R W a c₀ h := hmem.2
  have hleast (s : ℝ) (z : ℂ) (H' : Covers m n s W a z h) : R ≤ s := by
    by_cases hs : s ≤ r
    · exact (isMinOn_iff.mp hmin) (s, z) ⟨hb s z H' hs, H'⟩
    · exact hmem.1.1.2.trans (le_of_not_ge hs)
  have halg : IsAlgebraic ℚ R := by
    by_contra ht
    obtain ⟨D, hD⟩ := exists_real_derivation ht
    have hR := zero_lt_one.trans (one_lt_of_infinite ((hc.record hp ho x).infinite_orbit hN ha hh))
    have hdescent := hc.eventually_descent hN hp ho hR D hD
    obtain ⟨t, ht, hnew⟩ := (eventually_mem_nhdsWithin.and hdescent).exists
    exact (sub_lt_self _ (half_pos (show 0 < t from ht))).not_ge (hleast _ _ hnew)
  exact ⟨R, halg, c₀, hc.record hp ho, fun s _ z H' ↦ hleast s z (H'.covers ha hp ho hh)⟩

end TDCSG.CriticalRadius.Sturmian.MixedChord

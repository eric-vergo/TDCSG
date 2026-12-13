/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.IsolatedOrbits
import Mathlib.Algebra.AlgebraicCard
import TDCSG.Family.RepeatCenter
import TDCSG.Family.TileWord

/-!
# Radii with finitely isolated points in infinite orbits

Above the critical radius, every open interval of radii contains a radius at which some
point is finitely isolated and has an infinite orbit. These radii form a countable set of
algebraic numbers whose infimum is the critical radius when the group is infinite at some
radius. At orders five, eight, ten, and twelve the infimum is attained.
-/

@[expose] public section

open Set
open TDCSG.CriticalRadius
open scoped Real

namespace TDCSG.Family

/-- The radii at which a finitely isolated point belongs to an infinite orbit. -/
def infiniteIsolationRadii (n : ℕ) : Set ℝ :=
  {r | ∃ p : ℂ, FinitelyIsolated n r p ∧ (orbit n n r r p).Infinite}

/-- A radius with a finitely isolated point in an infinite orbit is at least the critical
radius. -/
theorem criticalRadius_le_of_mem_infiniteIsolationRadii {n : ℕ} {r : ℝ}
    (hr : r ∈ infiniteIsolationRadii n) : criticalRadius n ≤ r := by
  obtain ⟨_, _, hinf⟩ := hr
  exact criticalRadius_le (infinite_GG_of_infinite_orbit hinf)

/-- A radius with a finitely isolated point in an infinite orbit is algebraic. -/
theorem isAlgebraic_of_mem_infiniteIsolationRadii {n : ℕ} {r : ℝ}
    (hr : r ∈ infiniteIsolationRadii n) : IsAlgebraic ℚ r := by
  obtain ⟨p, hp, hinf⟩ := hr
  have hmem : r ∈ infiniteRadii n := infinite_GG_of_infinite_orbit hinf
  exact isAlgebraic_of_finitelyIsolated (order_ne_zero_of_nonempty ⟨r, hmem⟩)
    (zero_lt_one.trans_le (one_le_of_mem_infiniteRadii hmem)) hp

/-- The radii admitting a finitely isolated point in an infinite orbit form a countable set. -/
theorem countable_infiniteIsolationRadii (n : ℕ) : (infiniteIsolationRadii n).Countable :=
  (Algebraic.countable ℚ ℝ).mono fun _ hr ↦ isAlgebraic_of_mem_infiniteIsolationRadii hr

/-- Every open interval strictly above an attained critical radius contains a radius with a
finitely isolated point in an infinite orbit. -/
theorem exists_mem_Ioo_finitelyIsolated_infinite_orbit_of_criticalRadius_lt
    {n : ℕ} (hne : (infiniteRadii n).Nonempty) {a b : ℝ}
    (ha : criticalRadius n < a) (hab : a < b) :
    ∃ s ∈ Ioo a b, ∃ q : ℂ, FinitelyIsolated n s q ∧ (orbit n n s s q).Infinite := by
  let r := criticalRadius n
  let gap := (a - r) / 2
  have hrpos : 0 < r := zero_lt_one.trans (one_lt_criticalRadius hne)
  have hr : Infinite (GG n n r r) := criticalRadius_mem_infiniteRadii hne
  have ha₀ : 0 < a := hrpos.trans ha
  have hb₀ : 0 < b := ha₀.trans hab
  have hgap : 0 < gap := half_pos (sub_pos.mpr ha)
  have hsmall : 0 < min gap (min (b - a) (min (a / 4) (gap ^ 2 / (8 * b)))) :=
    lt_min hgap (lt_min (sub_pos.mpr hab)
      (lt_min (div_pos ha₀ (by norm_num)) (div_pos (sq_pos_of_pos hgap)
        (mul_pos (by norm_num) hb₀))))
  obtain ⟨ε, hε, hεbounds⟩ := exists_between hsmall
  simp only [lt_min_iff] at hεbounds
  obtain ⟨hεgap, hεb, hεa, hεprod⟩ := hεbounds
  have hεgap' : ε < (a - r) / 2 := hεgap
  have hstart : r + ε < a := by linarith
  obtain ⟨p, v, w, hv, hvε, hw, htranslation, htile⟩ :=
    exists_translation_word_with_tile hr hε
  obtain ⟨t, hat, htv, q, hq, hwq⟩ := exists_finitelyIsolated_with_margin
    (order_ne_zero_of_nonempty hne) (add_nonneg hrpos.le hε.le) hstart hv hw htranslation
  have htb : t < b := by linarith
  have hprod : 8 * ε * b < gap ^ 2 := by
    calc
      _ = ε * (8 * b) := by ring
      _ < _ := (lt_div_iff₀ (mul_pos (by norm_num) hb₀)).mp hεprod
  have hmargin : gap ^ 2 ≤ (a - (r + ε)) ^ 2 :=
    pow_le_pow_left₀ hgap.le (show gap ≤ a - (r + ε) by dsimp only [gap]; linarith) 2
  have hbound : 8 * ε * t ≤ (a - (r + ε)) ^ 2 :=
    (mul_le_mul_of_nonneg_left htb.le (by positivity : 0 ≤ 8 * ε)).trans
      (hprod.le.trans hmargin)
  have hsmaller : √(t ^ 2 - (a - (r + ε)) ^ 2) ≤ t - 4 * ε :=
    Real.sqrt_le_iff.mpr
      ⟨by linarith only [hat, hεa], by nlinarith only [hbound, sq_nonneg (4 * ε)]⟩
  have hrad : √(t ^ 2 - (a - (r + ε)) ^ 2) + 4 * ε ≤ t := by linarith
  exact ⟨t, ⟨hat, htb⟩, q, hq, (htile hwq).mono (orbit_mono n n hrad hrad q)⟩

/-- The critical radius is the infimum of the radii admitting a finitely isolated point in an
infinite orbit, provided some radius gives an infinite group. -/
theorem criticalRadius_eq_sInf_infiniteIsolationRadii {n : ℕ} (hne : (infiniteRadii n).Nonempty) :
    criticalRadius n = sInf (infiniteIsolationRadii n) := by
  have hnear (b : ℝ) (hb : criticalRadius n < b) :
      ∃ s ∈ infiniteIsolationRadii n, s < b := by
    obtain ⟨s, hs, q, hq, hinf⟩ :=
      exists_mem_Ioo_finitelyIsolated_infinite_orbit_of_criticalRadius_lt hne
        (a := (criticalRadius n + b) / 2) (b := b) (by linarith) (by linarith)
    exact ⟨s, ⟨q, hq, hinf⟩, hs.2⟩
  have hnonempty : (infiniteIsolationRadii n).Nonempty := by
    obtain ⟨s, hs, _⟩ := hnear (criticalRadius n + 1) (lt_add_one _)
    exact ⟨s, hs⟩
  exact (csInf_eq_of_forall_ge_of_forall_gt_exists_lt hnonempty
    (fun _ ↦ criticalRadius_le_of_mem_infiniteIsolationRadii) hnear).symm

/-- At each quartic rotation order the critical radius belongs to the set of radii admitting
a finitely isolated point in an infinite orbit. -/
theorem criticalRadius_mem_infiniteIsolationRadii_of_mem_quartic_orders {n : ℕ}
    (hn : n ∈ ({5, 8, 10, 12} : Finset ℕ)) : criticalRadius n ∈ infiniteIsolationRadii n := by
  exact exists_finitelyIsolated_infinite_orbit_criticalRadius_of_mem_quartic_orders hn

/-- At each quartic rotation order the infimum is attained at the critical radius. -/
theorem isLeast_infiniteIsolationRadii_criticalRadius_of_mem_quartic_orders {n : ℕ}
    (hn : n ∈ ({5, 8, 10, 12} : Finset ℕ)) :
    IsLeast (infiniteIsolationRadii n) (criticalRadius n) := by
  exact ⟨criticalRadius_mem_infiniteIsolationRadii_of_mem_quartic_orders hn,
    fun _ ↦ criticalRadius_le_of_mem_infiniteIsolationRadii⟩

end TDCSG.Family

end

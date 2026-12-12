/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FirstReturn
public import TDCSG.CriticalRadius.SevenUpper

/-!
# First-return windows at a pair of contacts

A contracted window and its reflection give a gate near two contacts on the circle centered
at zero. Descaling a gate hit increases its distance from the first contact. The original
window supplies a lower bound for its distance from the second contact. The remaining
hypotheses are finiteness outside the gate, finiteness at the cutoff, and lifts of the
first returns in infinite components of the full region with the required height bound.
At the order-seven candidate, the hypotheses cannot hold jointly by the strict upper
bound in `SevenClosePair`.
-/

@[expose] public section

open Metric Set
open scoped ComplexConjugate

namespace TDCSG.CriticalRadius.ThreeReflections

/-- The gate formed by a contracted window and its reflection. -/
noncomputable def firstReturnWindow (n : ℕ) (T : ℂ → ℂ) (V : Set ℂ) : Set ℂ :=
  T '' V ∪ B n '' (T '' V)

/-- A gate map chooses a preimage in one of the two window copies at each gate point. -/
def IsWindowRescale (n : ℕ) (T : ℂ → ℂ) (V : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ x ∈ firstReturnWindow n T V, f x ∈ V ∧ (x = T (f x) ∨ x = B n (T (f x)))

/-- Every two-copy window has a preimage map, including when its copies overlap. -/
theorem exists_windowRescale (n : ℕ) (T : ℂ → ℂ) (V : Set ℂ) :
    ∃ f, IsWindowRescale n T V f := by
  classical
  have hex {x : ℂ} (hx : x ∈ firstReturnWindow n T V) :
      ∃ z ∈ V, x = T z ∨ x = B n (T z) := by
    rcases hx with ⟨z, hz, rfl⟩ | ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    · exact ⟨z, hz, .inl rfl⟩
    · exact ⟨z, hz, .inr rfl⟩
  refine ⟨fun x ↦ if hx : x ∈ firstReturnWindow n T V then (hex hx).choose else 0, ?_⟩
  intro x hx
  simp only [dite_eq_left hx]
  exact (hex hx).choose_spec

/-- The height is the distance to the nearer of the two reflected contacts. -/
noncomputable def contactHeight (n : ℕ) (a z : ℂ) : ℝ := min (dist z a) (dist z (B n a))

/-- For the window gate, lifting first returns in infinite components of the full region
suffices for a lower bound. The height expansion can be any factor in `(1, 1 / e]`. -/
theorem le_criticalRadius_of_pruned_firstReturnWindow {n : ℕ} (hn : n ≠ 0)
    (hne : (infiniteRadii n).Nonempty) {r e μ κ : ℝ} {a : ℂ} (ha : ‖a‖ = r / 2)
    (he : 0 < e) (hκ : 1 < κ) (hκe : κ ≤ 1 / e) (hμ : 0 < μ)
    {T : ℂ → ℂ} (hT : ∀ z, dist (T z) a = e * dist z a)
    {V : Set ℂ} (hV : V ⊆ region n r) (htrim : ∀ z ∈ V, μ ≤ dist z (B n a))
    {f : ℂ → ℂ} (hf : IsWindowRescale n T V f) :
    let P := region n r
    let W := firstReturnWindow n T V
    let d := contactHeight n a
    (∀ x ∈ P \ W, {y | ReachOn (P \ W) (FourStep n) x y}.Finite) →
    (∀ x ∈ heightAbove P d μ, {y | ReachOn (heightAbove P d μ) (FourStep n) x y}.Finite) →
    (∀ ⦃x y⦄, FirstReturnOn P W (FourStep n) x y → {z | ReachOn P (FourStep n) x z}.Infinite →
      ReachOn (heightAbove P d (min μ (κ * min (d x) (d y)))) (FourStep n) (f x) (f y)) →
    r ≤ criticalRadius n := by
  intro P W d houtside hcutoff hreturn
  refine le_criticalRadius_of_firstReturn_dist hn hne ha ((norm_B n a).trans ha) ?_
  change FirstReturnDescent (FourStep n) P d
  refine FirstReturnDescent.of_pruned (fourStep_symmetric n) hμ hκ ?_ houtside hcutoff ?_ hreturn
  · intro y
    refine ((finite_singleton (B n (T y))).insert (T y)).subset ?_
    intro x hx
    have hfx : f x = y := hx.2
    simpa only [hfx, mem_insert_iff, mem_singleton_iff] using (hf x hx.1).2
  · intro x hx
    obtain ⟨hfx, hchart⟩ := hf x hx.2
    have hdist : d x ≤ e * dist (f x) a := by
      rcases hchart with hchart | hchart
      · calc
          d x ≤ dist x a := min_le_left ..
          _ = dist (T (f x)) a := congrArg (fun z ↦ dist z a) hchart
          _ = e * dist (f x) a := hT _
      · calc
          d x ≤ dist x (B n a) := min_le_right ..
          _ = dist (B n (T (f x))) (B n a) := congrArg (fun z ↦ dist z (B n a)) hchart
          _ = dist (T (f x)) a := dist_B ..
          _ = e * dist (f x) a := hT _
    refine ⟨hV hfx, le_min ((min_le_right ..).trans ?_) ((min_le_left ..).trans (htrim _ hfx))⟩
    calc
      κ * d x ≤ 1 / e * d x := mul_le_mul_of_nonneg_right hκe (le_min dist_nonneg dist_nonneg)
      _ ≤ 1 / e * (e * dist (f x) a) := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = dist (f x) a := by rw [← mul_assoc, one_div_mul_cancel he.ne', one_mul]

/-- First-return descent for a contracted window and its reflection bounds the critical radius
from below. -/
theorem le_criticalRadius_of_firstReturnWindow {n : ℕ} (hn : n ≠ 0)
    (hne : (infiniteRadii n).Nonempty) {r e μ : ℝ} {a : ℂ} (ha : ‖a‖ = r / 2)
    (he : 0 < e) (he₁ : e < 1) (hμ : 0 < μ)
    {T : ℂ → ℂ} (hT : ∀ z, dist (T z) a = e * dist z a)
    {V : Set ℂ} (hV : V ⊆ region n r) (htrim : ∀ z ∈ V, μ ≤ dist z (B n a))
    {f : ℂ → ℂ} (hf : IsWindowRescale n T V f) :
    let P := region n r
    let W := firstReturnWindow n T V
    let d := contactHeight n a
    (∀ x ∈ P \ W, {y | ReachOn (P \ W) (FourStep n) x y}.Finite) →
    (∀ x ∈ heightAbove P d μ, {y | ReachOn (heightAbove P d μ) (FourStep n) x y}.Finite) →
    (∀ ⦃x y⦄, FirstReturnOn P W (FourStep n) x y →
      ReachOn (heightAbove P d (min μ (min (d x) (d y) / e))) (FourStep n) (f x) (f y)) →
    r ≤ criticalRadius n := by
  intro P W d houtside hcutoff hreturn
  have hexp : 1 < 1 / e := (lt_div_iff₀ he).2 (by simpa only [one_mul] using he₁)
  refine le_criticalRadius_of_pruned_firstReturnWindow hn hne ha he hexp le_rfl hμ hT hV htrim hf
    houtside hcutoff ?_
  intro x y hxy _
  simpa only [mul_comm (1 / e), mul_one_div] using hreturn hxy

end TDCSG.CriticalRadius.ThreeReflections

namespace TDCSG.Seven

open CriticalRadius.ThreeReflections

/-- The contraction towards the first order-seven contact, composed with reflection. -/
noncomputable def inductionChart (z : ℂ) : ℂ :=
  inductionContact -
    (contraction : ℂ) * CriticalRadius.FoldedWalk.zeta 7 ^ 4 * conj (z - inductionContact)

/-- A lift of the first returns in infinite components carries gate hits reachable from the
first contact to the lifted component of that contact when the rescale fixes it. -/
theorem reachOn_inductionContact_of_firstReturn {W T : Set ℂ} {f : ℂ → ℂ} {y : ℂ}
    (hxy : ReachOn (region 7 candidate) (FourStep 7) inductionContact y)
    (hx : inductionContact ∈ W) (hy : y ∈ W) (hfix : f inductionContact = inductionContact)
    (hreturn : ∀ ⦃u v⦄, FirstReturnOn (region 7 candidate) W (FourStep 7) u v →
      {z | ReachOn (region 7 candidate) (FourStep 7) u z}.Infinite →
        ReachOn T (FourStep 7) (f u) (f v)) : ReachOn T (FourStep 7) inductionContact (f y) := by
  simpa only [hfix] using hxy.map_of_firstReturn (fourStep_symmetric 7)
    ⟨inductionContact_mem_region, hx⟩ hy infinite_reachOn_inductionContact hreturn

/-- At order seven, it suffices to lift first returns in infinite components of the candidate
region. The height expansion can be any factor in `(1, 1 / contraction]`. -/
theorem criticalRadius_eq_candidate_of_pruned_firstReturnWindow {μ κ : ℝ} (hμ : 0 < μ)
    (hκ : 1 < κ) (hκcontraction : κ ≤ 1 / contraction)
    {V : Set ℂ} (hV : V ⊆ region 7 candidate)
    (htrim : ∀ z ∈ V, μ ≤ dist z (B 7 inductionContact))
    {f : ℂ → ℂ} (hf : IsWindowRescale 7 inductionChart V f) :
    let P := region 7 candidate
    let W := firstReturnWindow 7 inductionChart V
    let d := contactHeight 7 inductionContact
    (∀ x ∈ P \ W, {y | ReachOn (P \ W) (FourStep 7) x y}.Finite) →
    (∀ x ∈ heightAbove P d μ, {y | ReachOn (heightAbove P d μ) (FourStep 7) x y}.Finite) →
    (∀ ⦃x y⦄, FirstReturnOn P W (FourStep 7) x y → {z | ReachOn P (FourStep 7) x z}.Infinite →
      ReachOn (heightAbove P d (min μ (κ * min (d x) (d y)))) (FourStep 7) (f x) (f y)) →
    criticalRadius 7 = candidate := by
  intro P W d houtside hcutoff hreturn
  have hT (z : ℂ) : dist (inductionChart z) inductionContact =
      contraction * dist z inductionContact := by
    let ζ := CriticalRadius.FoldedWalk.zeta 7
    have hdiff : inductionChart z - inductionContact =
        -((contraction : ℂ) * ζ ^ 4 * conj (z - inductionContact)) := by
      unfold inductionChart ζ
      ring
    have hζ : ‖ζ‖ = 1 := Letter.norm_factor 7 .aInv
    simp only [dist_eq_norm, hdiff, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg contraction_pos.le, norm_pow, hζ, one_pow, mul_one, Complex.norm_conj]
  exact criticalRadius_le_candidate.antisymm
    (le_criticalRadius_of_pruned_firstReturnWindow (by decide) ⟨candidate, infinite_GG_candidate⟩
      norm_inductionContact contraction_pos hκ hκcontraction hμ hT hV htrim hf
      houtside hcutoff hreturn)

/-- At order seven, the outside finiteness, cutoff finiteness, and first-return lift conditions
for the two contact charts imply equality with the candidate radius. -/
theorem criticalRadius_eq_candidate_of_firstReturnWindow {μ : ℝ} (hμ : 0 < μ)
    {V : Set ℂ} (hV : V ⊆ region 7 candidate)
    (htrim : ∀ z ∈ V, μ ≤ dist z (B 7 inductionContact))
    {f : ℂ → ℂ} (hf : IsWindowRescale 7 inductionChart V f) :
    let P := region 7 candidate
    let W := firstReturnWindow 7 inductionChart V
    let d := contactHeight 7 inductionContact
    (∀ x ∈ P \ W, {y | ReachOn (P \ W) (FourStep 7) x y}.Finite) →
    (∀ x ∈ heightAbove P d μ, {y | ReachOn (heightAbove P d μ) (FourStep 7) x y}.Finite) →
    (∀ ⦃x y⦄, FirstReturnOn P W (FourStep 7) x y →
      ReachOn (heightAbove P d (min μ (min (d x) (d y) / contraction))) (FourStep 7) (f x) (f y)) →
    criticalRadius 7 = candidate := by
  intro P W d houtside hcutoff hreturn
  have hexp : 1 < 1 / contraction :=
    (lt_div_iff₀ contraction_pos).2 (by simpa only [one_mul] using contraction_lt_one)
  refine criticalRadius_eq_candidate_of_pruned_firstReturnWindow hμ hexp le_rfl hV htrim hf
    houtside hcutoff ?_
  intro x y hxy _
  simpa only [mul_comm (1 / contraction), mul_one_div] using hreturn hxy

end TDCSG.Seven

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.CriticalRadius.ActiveTripleSeven
import TDCSG.CriticalRadius.ActiveTripleItinerary

/-!
# Downstream checks for supporting triples

Run `lake env lean scripts/critical-radius/ActiveTriple.lean`.
-/

open Complex Metric Set TDCSG TDCSG.CriticalRadius TDCSG.Supercritical
open TDCSG.CriticalRadius.ProjectionHeight TDCSG.CriticalRadius.ReducedPair
open TDCSG.CriticalRadius.ActiveTriple

namespace ActiveTripleChecks

private theorem mixed : Admissible 7 14 := by unfold Admissible; decide

-- The blocks can be forced apart in advance.
example : ∃ (p : ℂ) (a : ActiveFrameRay 7 14 p (firstRadius 7 14)) (x : Triple),
    Along a (fun k ↦ k ^ 2) x ∧ Supports x (firstRadius 7 14) ∧
    ∀ j, dist (x j) p = firstRadius 7 14 := by
  obtain ⟨p, ⟨a⟩⟩ := exists_activeFrameRay_firstRadius mixed
  obtain ⟨x, hx⟩ := exists_along mixed a (fun k ↦ k ^ 2)
  exact ⟨p, a, x, hx, hx.tight mixed⟩

example {p : ℂ} (a : ActiveFrameRay 7 14 p (firstRadius 7 14))
    {x : Triple} {s : ℕ → ℕ} (hx : Along a s x)
    (S : Bool → Set Triple) (hc : IsCompact (S true))
    (hd : Discounts (cyclotomicField 14) S) (hs : Fits (S true) (firstRadius 7 14))
    (f : ℂ ≃ᵢ ℂ) (hm : f ∘ x ∈ S true) :
    (dist (x 2) (x 0) : ℂ) ^ 2 ∈ cyclotomicField 14 ∧ IsAlgebraic ℚ (firstRadius 7 14) := by
  obtain ⟨_, hd', ha⟩ := hx.field mixed hd hc hs f hm
  exact ⟨hd' 2 0, ha⟩

-- The large multiples of seven cannot reuse a model covering unbounded sevenfold frames.
example {M : Set Triple} (hr : Registered 7 7 M) :
    ¬ Fits M (firstRadius 182 189) := no_fit_of_seven (by decide) (by decide) hr

-- A proper prefix may return to a site. Infinite agreement still determines it.
example {p q : ℂ} (a : ActiveFrameRay 7 14 p (firstRadius 7 14))
    (b : ActiveFrameRay 7 14 q (firstRadius 7 14)) (s t : ℕ)
    (he : ∀ j, a.center (s + j) = b.center (t + j)) : site a s = site b t := by
  by_contra hn
  obtain ⟨k, hk⟩ := distinguish mixed (dist_pos.mpr hn)
  obtain ⟨j, _, hj⟩ := hk a b s t le_rfl
  exact hj (he j)

-- Two antipodes, padded by repetition, attain the squared displacement bound.
private def ends : Triple := ![-1, 1, 1]

private theorem antipodes : Supports ends 1 := by
  intro q
  by_contra! h
  have h₀ : dist (-1 : ℂ) q < 1 := h 0
  have h₁ : dist (1 : ℂ) q < 1 := h 1
  have hd : dist (-1 : ℂ) 1 = 2 := by
    rw [dist_comm, dist_eq_norm, sub_neg_eq_add, one_add_one_eq_two, Complex.norm_two]
  linarith [dist_triangle_right (-1 : ℂ) 1 q]

example : Supports ends 1 ∧ (∀ j, dist (ends j) 0 = 1) ∧
    (∀ j, dist (ends j) I ≤ Real.sqrt 2) ∧ 1 ^ 2 + dist (0 : ℂ) I ^ 2 = Real.sqrt 2 ^ 2 := by
  refine ⟨antipodes, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [ends]
  · intro j
    apply (Real.le_sqrt dist_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr
    fin_cases j <;> norm_num [ends, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  · norm_num [Real.sq_sqrt]

#print axioms supporting_triple
#print axioms Supports.center_bound
#print axioms tree
#print axioms window
#print axioms registered_bound
#print axioms match_bound
#print axioms unique_seed
#print axioms site_bound
#print axioms distinguish
#print axioms exists_along
#print axioms Along.tight
#print axioms Supports.extreme
#print axioms Along.vectors
#print axioms Along.field
#print axioms no_fit_of_seven
#print axioms no_seven_limit

end ActiveTripleChecks

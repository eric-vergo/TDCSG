/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.TorsionSignedColour

/-!
# Signed moments at the first possible gap

A cyclic average suffices both for the ordinary moment and for one
marked factor. The coefficient of a marked factor records how often
that edge carries the colour with six occurrences.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.TorsionSigned

open Fintype TorsionGraph Tetrahedron.Colour
open Tetrahedron (Colour projection)

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  (d : E → V × V) (H : Type*) [Fintype H] (w : Colour → ℚ)

/-- The product of the three signed weights. -/
def triple := w row * w column * w difference

/-- Total weight of one detector. -/
def total := w row + w column + w difference

/-- Squared weight norm. -/
def energy := w row ^ 2 + w column ^ 2 + w difference ^ 2

private theorem product (t : E → Colour) (k : Colour)
    (h : ∀ l, count t l = if l = k then 6 else 5) :
    ∏ e, w (t e) = triple w ^ 5 * w k := by
  have he (l : Colour) : (∏ e with t e = l, w (t e)) = w l ^ count t l := by
    unfold count
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun e hp => congrArg w (Finset.mem_filter.mp hp).2
  rw [← Finset.prod_fiberwise Finset.univ t (fun e => w (t e))]
  simp_rw [he, h]
  have hu : (Finset.univ : Finset Colour) = {row, column, difference} := rfl
  cases k <;> simp [hu, triple] <;> ring

private theorem triple_turn : triple (w ∘ turn) = triple w := by
  change w column * w difference * w row = _
  unfold triple
  ring

private theorem cyclic_total (k : Colour) :
    w k + w (turn k) + w (turn (turn k)) = total w := by
  cases k <;> simp [turn, total] <;> ring

private theorem cyclic_energy (hz : total w = 0) (k l : Colour) :
    w k * w l + w (turn k) * w (turn l) + w (turn (turn k)) * w (turn (turn l)) =
      (if l = k then 2 else -1) * energy w / 2 := by
  have h : w difference = -(w row + w column) := by unfold total at hz; linarith
  cases k <;> cases l <;> simp [turn, energy, h] <;> ring

variable [DecidableEq E]

private theorem cycle (f g : (E → Colour) → ℚ)
    (h : ∀ t, coeff d H t ≠ 0 → f t + f (turn ∘ t) + f (turn ∘ turn ∘ t) = g t) :
    3 * (∑ t, f t * coeff d H t) = ∑ t, g t * coeff d H t := by
  have hc (u : (E → Colour) → ℚ) :
      (∑ t : E → Colour, u (turn ∘ t) * coeff d H t) = ∑ t, u t * coeff d H t := by
    apply Fintype.sum_equiv (Equiv.piCongrRight fun _ => turn)
    intro t
    change _ = u (turn ∘ t) * coeff d H (turn ∘ t)
    rw [coeff_turn]
  have he : (∑ t, (f t + f (turn ∘ t) + f (turn ∘ turn ∘ t)) * coeff d H t) =
      ∑ t, g t * coeff d H t := by
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : coeff d H t = 0
    · simp [ht]
    rw [h t ht]
  simp only [add_mul, Finset.sum_add_distrib] at he
  rw [hc (fun t => f (turn ∘ t)), hc f] at he
  rw [← he]
  ring

/-- Expansion in coloured gaps. -/
theorem expansion :
    gap d H w = ∑ t, (∏ e, w (t e)) * coeff d H t := by
  rw [gap, read_blend, read_blend, ← Finset.sum_sub_distrib]
  simp only [coeff, mul_sub]

theorem all_ones : gap d H 1 = ∑ t, coeff d H t := by simp [expansion]

/-- Mark one edge by a second copy of its weight, with its colour already fixed. -/
def marked (j : E) : ℚ := ∑ t, ((∏ e, w (t e)) * w (t j)) * coeff d H t

/-- Signed excess of colourings where the marked edge carries the
sixfold colour, weighted by their individual table gaps. -/
def excess (j : E) : ℚ :=
  ∑ t, (if count t (t j) = 6 then 2 else -1) * coeff d H t

variable [Nonempty H]

omit [DecidableEq E] in
/-- Every sixteen-factor gap has the same weight polynomial. -/
theorem factor (he : card E = 16) :
    gap d H w = gap d H 1 * triple w ^ 5 * total w / 3 := by
  classical
  have hc := cycle d H (fun t => ∏ e, w (t e)) (fun _ => triple w ^ 5 * total w) (by
    intro t ht
    obtain ⟨k, hk⟩ := shape d H t he ht
    change (∏ e, w (t e)) + (∏ e, (w ∘ turn) (t e)) +
      (∏ e, ((w ∘ turn) ∘ turn) (t e)) = _
    rw [product w t k hk, product (w ∘ turn) t k hk,
      product ((w ∘ turn) ∘ turn) t k hk, triple_turn (w ∘ turn), triple_turn w,
      ← mul_add, ← mul_add, ← cyclic_total w k]
    rfl)
  rw [← expansion, ← Finset.mul_sum, ← all_ones] at hc
  linarith

/-- At zero total weight, dependence on the edge factors through a
single coefficient independent of all three weights. -/
theorem marked_factor (he : card E = 16) (hz : total w = 0) (j : E) :
    marked d H w j = excess d H j * triple w ^ 5 * energy w / 6 := by
  have hc := cycle d H (fun t => (∏ e, w (t e)) * w (t j))
    (fun t => (triple w ^ 5 * energy w / 2) * (if count t (t j) = 6 then 2 else -1)) (by
      intro t ht
      obtain ⟨k, hk⟩ := shape d H t he ht
      change (∏ e, w (t e)) * w (t j) + (∏ e, (w ∘ turn) (t e)) * w (turn (t j)) +
        (∏ e, ((w ∘ turn) ∘ turn) (t e)) * w (turn (turn (t j))) = _
      rw [product w t k hk, product (w ∘ turn) t k hk,
        product ((w ∘ turn) ∘ turn) t k hk, triple_turn (w ∘ turn), triple_turn w, hk]
      simp only [Function.comp_apply, mul_assoc, ← mul_add, cyclic_energy w hz]
      by_cases hj : t j = k <;> norm_num [hj]; ring)
  change 3 * marked d H w j = _ at hc
  simp only [mul_assoc, ← Finset.mul_sum] at hc
  unfold excess
  linarith

omit [DecidableEq E] in
private theorem sum_bias (t : E → Colour) (he : card E = 16) (ht : coeff d H t ≠ 0) :
    (∑ j, if count t (t j) = 6 then (2 : ℚ) else -1) = 2 := by
  obtain ⟨k, hk⟩ := shape d H t he ht
  have h (j) : (if count t (t j) = 6 then (2 : ℚ) else -1) =
      3 * (if t j = k then 1 else 0) - 1 := by
    rw [hk]
    by_cases hj : t j = k <;> norm_num [hj]
  have h₆ : (Finset.univ.filter fun j => t j = k).card = 6 := by
    simpa [count] using hk k
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, h₆]
  norm_num [he]

/-- The excesses add to twice the all-ones gap. -/
theorem sum_excess (he : card E = 16) :
    ∑ j, excess d H j = 2 * gap d H 1 := by
  unfold excess
  rw [Finset.sum_comm, all_ones, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.sum_mul]
  by_cases ht : coeff d H t = 0
  · simp [ht]
  rw [sum_bias d H t he ht]

end TDCSG.Physics.TorsionSigned

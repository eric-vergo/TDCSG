/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.MixtureRecovery
import Mathlib.Tactic.LinearCombination

/-!
# Dependence of the first zero-total graph gaps on the weights
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.SingleRepeat

open Fintype TorsionGraph TorsionSigned FixedEdge MixtureRecovery
open Tetrahedron (Colour)
open Tetrahedron.Colour

/-- The weight invariant read by a single column repetition at zero total. -/
def invariant (w : Colour → ℚ) : ℚ := triple w ^ 5 * energy w

/-- The numerical contribution of the two possible colour-count profiles. -/
def profile (r c d : ℕ) : ℚ := if r = 7 ∨ c = 7 ∨ d = 7 then 1 else -(1 / 2)

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  (g : E → V × V) (H : Type*) [Fintype H] [Nonempty H]

open Classical in
/-- The coefficient of the residual invariant, before division by three. -/
def graphCoefficient : ℚ :=
  if card E = 17 then
    ∑ t : E → Colour, profile (count t row) (count t column) (count t difference) * coeff g H t
  else 0

private theorem product_counts (w : Colour → ℚ) (t : E → Colour) :
    (∏ e, w (t e)) =
      w row ^ count t row * w column ^ count t column * w difference ^ count t difference := by
  classical
  have he (k : Colour) : (∏ e with t e = k, w (t e)) = w k ^ count t k := by
    unfold count
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun e hp => congrArg w (Finset.mem_filter.mp hp).2
  rw [← Finset.prod_fiberwise Finset.univ t (fun e => w (t e))]
  simp_rw [he]
  have hu : (Finset.univ : Finset Colour) = {row, column, difference} := rfl
  simp [hu]
  ring

private theorem profile_eq (w : Colour → ℚ) (hz : total w = 0)
    {r c d : ℕ} (hr : 5 ≤ r) (hc : 5 ≤ c) (hd : 5 ≤ d) (h : r + c + d = 17) :
    w row ^ r * w column ^ c * w difference ^ d +
      w column ^ r * w difference ^ c * w row ^ d +
      w difference ^ r * w row ^ c * w column ^ d =
        profile r c d * invariant w := by
  have hcases : (r = 7 ∧ c = 5 ∧ d = 5) ∨ (r = 5 ∧ c = 7 ∧ d = 5) ∨
      (r = 5 ∧ c = 5 ∧ d = 7) ∨ (r = 6 ∧ c = 6 ∧ d = 5) ∨
      (r = 6 ∧ c = 5 ∧ d = 6) ∨ (r = 5 ∧ c = 6 ∧ d = 6) := by omega
  have hp := energy_add_pairs w
  rw [hz, zero_pow (by decide)] at hp
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    norm_num [profile, invariant, energy, triple]
    first
    | ring1
    | unfold energy pairs at hp
      linear_combination (w row * w column * w difference) ^ 5 * hp / 2

/-- Every normalized graph gap with at most seventeen entries factors
through the same invariant at zero total. -/
theorem gap_factor (w : Colour → ℚ) (hz : total w = 0) (hg : card E ≤ 17) :
    3 * gap g H w = graphCoefficient g H * invariant w := by
  classical
  by_cases he : card E = 17
  · let f (t : E → Colour) := ∏ e, w (t e)
    have cycle (u : (E → Colour) → ℚ) :
        (∑ t : E → Colour, u (turn ∘ t) * coeff g H t) = ∑ t, u t * coeff g H t := by
      apply Fintype.sum_equiv (Equiv.piCongrRight fun _ => turn)
      intro t
      change _ = u (turn ∘ t) * coeff g H (turn ∘ t)
      rw [coeff_turn]
    rw [expansion, graphCoefficient, ite_eq_left he]
    change 3 * (∑ t, f t * coeff g H t) = _
    calc
      _ = ∑ t, (f t + f (turn ∘ t) + f (turn ∘ turn ∘ t)) * coeff g H t := by
        simp only [add_mul, Finset.sum_add_distrib]
        rw [cycle (fun t => f (turn ∘ t)), cycle f]
        ring
      _ = _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : coeff g H t = 0
        · simp [ht]
        have h := profile_eq w hz (five g H t ht row) (five g H t ht column)
          (five g H t ht difference) ((count_total t).trans he)
        change ((∏ e, w (t e)) + (∏ e, (w ∘ turn) (t e)) +
          (∏ e, ((w ∘ turn) ∘ turn) (t e))) * coeff g H t = _
        rw [product_counts, product_counts, product_counts]
        simp only [Function.comp_apply, show turn row = column from rfl,
          show turn column = difference from rfl, show turn difference = row from rfl]
        rw [h]
        ring
  · have hzero : gap g H w = 0 := by
      by_contra hn
      exact he (le_antisymm hg (seventeen g H w hz hn))
    simp [graphCoefficient, he, hzero]

/-- Agreement on a single column repetition is equivalent to agreement
on all normalized graph gaps through degree seventeen at zero total. -/
theorem all_gaps_iff (w z : Colour → ℚ) (hw : total w = 0) (hz : total z = 0) :
    (∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E],
      card E ≤ 17 → ∀ g : E → V × V, gap g H w = gap g H z) ↔ invariant w = invariant z := by
  constructor
  · intro h
    have he := h _ _ (show card (Option (DoublingTensor.Edge 2)) ≤ 17 by
      rw [card_option, (DoublingTensor.sizes 2).2]) (double wiring columnEdge)
    rw [FixedEdge.double_eq, FixedEdge.double_eq, original_column,
      ite_eq_left rfl, ite_eq_left rfl] at he
    unfold invariant
    linarith
  · intro h V E _ _ _ he g
    have h₁ := gap_factor g H w hw he
    have h₂ := gap_factor g H z hz he
    rw [h] at h₁
    linarith

/-- If a pair ties through degree seventeen and has distinct unordered
weights, the fixed joint repetition separates the pair. -/
theorem joint_gap_ne (w z : Colour → ℚ) (hw : total w = 0) (hz : total z = 0)
    (hp : triple w ≠ 0) (hk : invariant w = invariant z) (hne : ¬SameWeights w z) :
    gap jointWiring H w ≠ gap jointWiring H z := by
  intro hj
  apply hne
  apply (readings_iff w z H hp).mp
  unfold readings
  rw [FixedEdge.gap_eq, FixedEdge.gap_eq, hw, hz, FixedEdge.double_eq, FixedEdge.double_eq,
    original_column, ite_eq_left rfl, ite_eq_left rfl, mul_zero, mul_zero, hj]
  unfold invariant at hk
  rw [mul_assoc, mul_assoc, hk]

omit [Nonempty H] in
/-- Changing the names of the weights preserves the gap at every degree. -/
theorem gap_perm (w : Colour → ℚ) (σ : Equiv.Perm Colour) :
    gap g H (w ∘ σ) = gap g H w := by
  classical
  rw [expansion, expansion]
  apply Fintype.sum_equiv (Equiv.piCongrRight fun _ => σ)
  intro t
  change (∏ e, w (σ (t e))) * coeff g H t =
    (∏ e, w (σ (t e))) * coeff g H (σ ∘ t)
  rw [coeff_perm]

/-- The exact graph cost of separating two given zero-total weight triples
by comparing their calibrated gaps. -/
theorem separates_weights_iff (w z : Colour → ℚ) (hw : total w = 0) (hz : total z = 0)
    (hp : triple w ≠ 0) (n : ℕ) :
    (∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E),
      card E ≤ n ∧ ∃ g : E → V × V, gap g H w ≠ gap g H z) ↔
      (17 ≤ n ∧ invariant w ≠ invariant z) ∨ (18 ≤ n ∧ ¬SameWeights w z) := by
  classical
  constructor
  · rintro ⟨V, E, _, _, _, he, g, h⟩
    by_cases hn : 18 ≤ n
    · refine Or.inr ⟨hn, ?_⟩
      rintro ⟨σ, rfl⟩
      exact h (gap_perm g H z σ)
    · refine Or.inl ⟨?_, ?_⟩
      · by_contra! hh
        have hzero (u : Colour → ℚ) (hu : total u = 0) : gap g H u = 0 := by
          by_contra hne
          exact hh.not_ge ((seventeen g H u hu hne).trans he)
        exact h ((hzero w hw).trans (hzero z hz).symm)
      · intro hk
        exact h ((all_gaps_iff H w z hw hz).mpr hk V E (by omega) g)
  · intro h
    by_cases hk : invariant w = invariant z
    · have h' := h.resolve_left fun hn => hn.2 hk
      refine ⟨_, _, inferInstance, inferInstance, inferInstance, ?_, jointWiring,
        joint_gap_ne H w z hw hz hp hk h'.2⟩
      simpa [card_option, (DoublingTensor.sizes 2).2] using h'.1
    · have hn : 17 ≤ n := h.elim And.left fun h' => (by omega)
      refine ⟨_, _, inferInstance, inferInstance, inferInstance, ?_, double wiring columnEdge, ?_⟩
      · simpa [card_option, (DoublingTensor.sizes 2).2] using hn
      · intro he
        apply hk
        rw [FixedEdge.double_eq, FixedEdge.double_eq, original_column,
          ite_eq_left rfl, ite_eq_left rfl] at he
        unfold invariant
        linarith

open scoped AnonymousGraph
open AnonymousGraph (ordinary distinct partition identify scale scale_ne_zero gap_ordinary)

omit [DecidableEq V] in
/-- Passing to injective assignments preserves equality of the calibrated
gaps between mixtures with the same invariant. -/
theorem distinct_gap_eq (w z : Colour → ℚ) (hw : total w = 0) (hz : total z = 0)
    (hk : invariant w = invariant z) (hE : card E ≤ 17) :
    distinct g (fun _ => blend w (Tetrahedron.projection (ZMod 7 × ZMod 7) H)) -
      distinct g (fun _ => blend w (Tetrahedron.projection (ZMod 49) H)) =
    distinct g (fun _ => blend z (Tetrahedron.projection (ZMod 7 × ZMod 7) H)) -
      distinct g (fun _ => blend z (Tetrahedron.projection (ZMod 49) H)) := by
  classical
  let Q (u : Colour → ℚ) (_ : E) := blend u (Tetrahedron.projection (ZMod 7 × ZMod 7) H)
  let P (u : Colour → ℚ) (_ : E) := blend u (Tetrahedron.projection (ZMod 49) H)
  change distinct g (Q w) - distinct g (P w) = distinct g (Q z) - distinct g (P z)
  induction hcard : card V using Nat.strong_induction_on generalizing V with
  | ind m ih =>
    have ho : ordinary g (Q w) - ordinary g (P w) =
        ordinary g (Q z) - ordinary g (P z) := by
      apply mul_left_cancel₀ (scale_ne_zero (V := V) (E := E) H)
      rw [← gap_ordinary g H w, ← gap_ordinary g H z]
      have hh := gap_factor g H w hw hE
      have hh' := gap_factor g H z hz hE
      rw [hk] at hh
      linarith
    simp only [partition] at ho
    have hs : (∑ r ∈ Finset.univ.erase (⊥ : Setoid V), distinct (identify g r) (Q w)) -
        (∑ r ∈ Finset.univ.erase (⊥ : Setoid V), distinct (identify g r) (P w)) =
        (∑ r ∈ Finset.univ.erase (⊥ : Setoid V), distinct (identify g r) (Q z)) -
        (∑ r ∈ Finset.univ.erase (⊥ : Setoid V), distinct (identify g r) (P z)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      have hlt : card (Quotient r) < card V := by
        apply card_lt_of_surjective_not_injective (Quotient.mk r) Quotient.mk_surjective
        intro h
        exact (Finset.mem_erase.mp hr).1
          ((Setoid.ker_mk_eq r).symm.trans (Setoid.ker_eq_bot_iff.mpr h))
      exact ih _ (hlt.trans_eq hcard) (identify g r) rfl
    linarith

end TDCSG.Physics.SingleRepeat

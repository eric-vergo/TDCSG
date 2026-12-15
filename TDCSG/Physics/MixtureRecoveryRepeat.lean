/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.FixedEdge
public import TDCSG.Physics.AnonymousGraphNine
import Mathlib.Tactic.FieldSimp

/-!
# Repetitions of the doubling graph

Different colours on copies of the same edge identify two cells.
With one replica this forces a collision, and the nine-vertex gap is
unchanged when collisions are excluded. Thus every contributing
colouring comes from a colouring of the original graph.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.MixtureRecovery

open Fintype DoublingTensor TorsionGraph TorsionSigned FixedEdge
open Tetrahedron (Colour State label projection pair_bijective)
open Tetrahedron.Colour

private theorem wiring_ne (j : Edge 2) : (wiring j).1 ≠ (wiring j).2 := by
  exact loopless (doubling 2) j

private theorem contraction_unit {E : Type*} [Fintype E] (d : E → Vertex 2 × Vertex 2)
    (t : E → Colour) (A : Type*) [AddCommGroup A] [Fintype A] [DecidableEq A] :
    TorsionGraph.contraction (colour d t) (projection A Unit) =
      (card A : ℚ) ^ card E * ((card A : ℚ) ^ (2 * card (Vertex 2)))⁻¹ *
        ∑ q : Vertex 2 → State A Unit, if Compatible (colour d t) q then 1 else 0 := by
  classical
  have ha : (card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hprod (q : Vertex 2 → State A Unit) :
      (∏ e, projection A Unit (t e) (q (d e).1) (q (d e).2)) =
        (if Compatible (colour d t) q then 1 else 0) * ((card A : ℚ)⁻¹) ^ card E := by
    change _ = (if ∀ e, label (t e) (q (d e).1) = label (t e) (q (d e).2)
      then 1 else 0) * ((card A : ℚ)⁻¹) ^ card E
    simp only [projection, Matrix.of_apply, Finset.prod_ite_zero, Finset.mem_univ,
      forall_const, Finset.prod_const, Finset.card_univ, card_prod, card_unit, mul_one]
    split <;> simp
  unfold TorsionGraph.contraction
  change _ * (∑ q : Vertex 2 → State A Unit, ∏ e, projection A Unit (t e)
    (q (d e).1) (q (d e).2)) = _
  simp_rw [hprod, ← Finset.sum_mul]
  have hc : card (State A Unit) = card A * card A := by simp [State]
  rw [hc, Nat.cast_mul, ← pow_two, zpow_sub₀ (pow_ne_zero _ ha), zpow_natCast, zpow_natCast,
    show ((card A : ℚ) ^ 2) ^ card (Vertex 2) =
        (card A : ℚ) ^ (2 * card (Vertex 2)) by rw [pow_mul], inv_pow]
  have h : ((card A : ℚ) ^ 2) ^ card E * ((card A : ℚ) ^ card E)⁻¹ =
      (card A : ℚ) ^ card E := by
    rw [pow_two, mul_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), mul_one]
  calc
    _ = (((card A : ℚ) ^ 2) ^ card E * ((card A : ℚ) ^ card E)⁻¹) *
        ((card A : ℚ) ^ (2 * card (Vertex 2)))⁻¹ *
          ∑ q : Vertex 2 → State A Unit, if Compatible (colour d t) q then 1 else 0 := by ring
    _ = _ := by rw [h]

variable {E : Type*} [Fintype E] (f : E → Edge 2)

private theorem coeff_lift (hf : Function.Surjective f) (t : Edge 2 → Colour) :
    coeff (wiring ∘ f) Unit (t ∘ f) =
      (49 : ℚ) ^ (card E - 16) * coeff wiring Unit t := by
  have hq {A : Type} [AddCommGroup A] (q : Vertex 2 → State A Unit) :
      Compatible (colour (wiring ∘ f) (t ∘ f)) q ↔ Compatible (colour wiring t) q := by
    constructor
    · intro h j
      obtain ⟨i, rfl⟩ := hf j
      exact h i
    exact fun h i => h (f i)
  have he : 16 ≤ card E := by simpa only [(sizes 2).2] using Fintype.card_le_of_surjective f hf
  have hc : card E = (card E - 16) + 16 := by omega
  unfold coeff
  rw [contraction_unit, contraction_unit, contraction_unit, contraction_unit]
  have hs (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] :
      (∑ q : Vertex 2 → State A Unit,
        if Compatible (colour (wiring ∘ f) (t ∘ f)) q then (1 : ℚ) else 0) =
      ∑ q : Vertex 2 → State A Unit, if Compatible (colour wiring t) q then 1 else 0 := by
    refine Finset.sum_congr rfl fun q _ => if_congr (hq q) rfl rfl
  rw [hs (ZMod 7 × ZMod 7), hs (ZMod 49)]
  simp only [card_prod, ZMod.card, show 7 * 7 = (49 : ℕ) by decide, Nat.cast_ofNat,
    (sizes 2).2]
  nth_rw 1 2 [hc]
  rw [pow_add]
  ring

private theorem distinct_eq_zero (t : E → Colour) (i j : E) (hf : f i = f j) (ht : t i ≠ t j)
    (A : Type*) [AddCommGroup A] [Fintype A] [DecidableEq A] :
    AnonymousGraph.distinct (wiring ∘ f) (fun k => projection A Unit (t k)) = 0 := by
  classical
  unfold AnonymousGraph.distinct
  refine Finset.sum_eq_zero fun q _ => ?_
  let x := q (wiring (f i)).1
  let y := q (wiring (f i)).2
  by_cases hi : label (t i) x = label (t i) y
  · have hj : label (t j) x ≠ label (t j) y := by
      intro hj
      have h := (pair_bijective A Unit (t i) (t j) ht).injective
        (Prod.ext hi (Prod.ext hj (Subsingleton.elim _ _)))
      exact wiring_ne (f i) (q.injective h)
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simpa [projection, Function.comp_apply, ← hf, x, y] using hj
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simpa [projection, Function.comp_apply, x, y] using hi

private theorem coeff_eq_zero (t : E → Colour) (i j : E) (hf : f i = f j) (ht : t i ≠ t j) :
    coeff (wiring ∘ f) Unit t = 0 := by
  rw [AnonymousGraph.coeff_distinct _ _ _ (sizes 2).1, distinct_eq_zero f t i j hf ht,
    distinct_eq_zero f t i j hf ht, sub_self, mul_zero]

/-- Every repetition scheme is determined by the six surviving colourings.
The edge map is onto, so each original edge is present at least once. -/
theorem repeat_gap (hf : Function.Surjective f) (H : Type*) [Fintype H] [Nonempty H]
    (w : Colour → ℚ) :
    gap (wiring ∘ f) H w =
      42 * (49 : ℚ) ^ (card E - 16) *
        ∑ i : Fin 6, ∏ e, w (perm i (original (f e))) := by
  classical
  rw [gap_unit, expansion]
  let liftColour (t : Edge 2 → Colour) := t ∘ f
  have hi : Function.Injective liftColour := by
    intro t u h
    funext e
    obtain ⟨j, rfl⟩ := hf e
    exact congrFun h j
  have hs :
      (∑ t : Edge 2 → Colour, (∏ e, w (t (f e))) * coeff (wiring ∘ f) Unit (liftColour t)) =
        ∑ t : E → Colour, (∏ e, w (t e)) * coeff (wiring ∘ f) Unit t := by
    apply Fintype.sum_of_injective liftColour hi
    · intro t ht
      apply mul_eq_zero_of_right
      by_contra hn
      obtain ⟨inv, hinv⟩ := hf.hasRightInverse
      apply ht
      refine ⟨t ∘ inv, funext fun e => ?_⟩
      by_contra h
      exact hn (coeff_eq_zero f t (inv (f e)) e (hinv _) h)
    exact fun _ => rfl
  rw [← hs]
  simp_rw [liftColour, coeff_lift f hf, ← mul_assoc, mul_comm (∏ _ : E, _), mul_assoc,
    ← Finset.mul_sum, sum_coeff, Function.comp_apply]
  ring

end TDCSG.Physics.MixtureRecovery

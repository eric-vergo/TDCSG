/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.TorsionSignedMoment
public import TDCSG.Physics.TorsionSignedMerge

/-!
# Repeating one matrix entry

The square of a blended entry contains the detector with squared weights
and a correction on pairs sharing a cell. The correction cancels between
the two groups on every sixteen-edge wiring.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.TorsionSigned

open Fintype TorsionGraph Tetrahedron.Colour
open Tetrahedron (Colour State projection label)

variable {V E : Type*} (d : E → V × V) (j : E) (H A : Type*)
  [Fintype H] [AddCommGroup A] [Fintype A] [DecidableEq A] (w : Colour → ℚ)

/-- Take the same ordered pair of indices once more. -/
def double (e : Option E) : V × V := d (e.getD j)

/-- Two distinct matching labels force equality of the cell coordinates. -/
theorem entry_square (x y : State A H) :
    (blend w (projection A H) x y) ^ 2 =
      (card (A × H) : ℚ)⁻¹ * blend (fun k => w k ^ 2) (projection A H) x y +
      (total w ^ 2 - energy w) * ((card (A × H) : ℚ)⁻¹) ^ 2 *
        (if cell x = cell y then 1 else 0) := by
  obtain ⟨r, c, i⟩ := x
  obtain ⟨s, t, l⟩ := y
  have hu : (Finset.univ : Finset Colour) = {row, column, difference} := rfl
  simp only [blend, Matrix.of_apply, hu, Finset.sum_insert, Finset.sum_singleton,
    Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
    projection, label, cell, Prod.mk.injEq, total, energy]
  by_cases hr : r = s
  · subst s
    by_cases hc : c = t
    · subst t
      simp only [and_self, ↓reduceIte]
      ring
    simp [hc]
    ring
  by_cases hc : c = t
  · subst t
    simp [hr]
    ring
  by_cases hd : -r + c = -s + t <;> simp [hr, hc, hd]; ring

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private def replacement :=
  (card (State A H) : ℚ) ^ ((card E : ℤ) - card V) * ∑ q : V → State A H,
    blend (fun k => w k ^ 2) (projection A H) (q (d j).1) (q (d j).2) * rest A H w d j q

private def weight (e : E) (k : Colour) : ℚ := if e = j then w k ^ 2 else w k

private theorem weight_product (t : E → Colour) :
    (∏ e, weight j w e (t e)) = (∏ e, w (t e)) * w (t j) := by
  rw [← Finset.mul_prod_erase _ (fun e => weight j w e (t e)) (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun e => w (t e)) (Finset.mem_univ j)]
  have ho : (∏ e ∈ Finset.univ.erase j, weight j w e (t e)) =
      ∏ e ∈ Finset.univ.erase j, w (t e) :=
    Finset.prod_congr rfl fun e he => by simp [weight, (Finset.mem_erase.mp he).1]
  rw [ho]
  simp only [weight, ↓reduceIte]
  ring

private theorem replacement_eq :
    replacement d j H A w =
      ∑ t : E → Colour, ((∏ e, w (t e)) * w (t j)) * contraction (colour d t) (projection A H) := by
  let f (q : V → State A H) (e : E) :=
    blend (weight j w e) (projection A H) (q (d e).1) (q (d e).2)
  have he (q : V → State A H) :
      blend (fun k => w k ^ 2) (projection A H) (q (d j).1) (q (d j).2) * rest A H w d j q =
        ∏ e, f q e := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    congr 1
    · simp [f, blend, weight]
    · exact Finset.prod_congr rfl fun e h => by
        simp [f, blend, weight, (Finset.mem_erase.mp h).1]
  unfold replacement
  simp_rw [he]
  simp only [f, blend, Matrix.of_apply, Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.mul_sum, mul_left_comm, weight_product]
  rfl

variable [Nonempty H]

private theorem double_eq :
    read (double d j) (blend w (projection A H)) =
      (card A : ℚ) * replacement d j H A w +
      (card (State A H) : ℚ) ^ ((card (Option E) : ℤ) - card V) *
      ((total w ^ 2 - energy w) * ((card (A × H) : ℚ)⁻¹) ^ 2) * diagonal A H w d j := by
  let f (q : V → State A H) (e : E) :=
    blend w (projection A H) (q (d e).1) (q (d e).2)
  have he (q : V → State A H) :
      (∏ e, blend w (projection A H) (q (double d j e).1) (q (double d j e).2)) =
        f q j ^ 2 * rest A H w d j q := by
    rw [Fintype.prod_option]
    change f q j * (∏ e, f q e) = f q j ^ 2 * (∏ e ∈ Finset.univ.erase j, f q e)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), pow_two, mul_assoc]
  have hs : (card (State A H) : ℚ) ^ ((card (Option E) : ℤ) - card V) *
      (card (A × H) : ℚ)⁻¹ = (card A : ℚ) * (card (State A H) : ℚ) ^ ((card E : ℤ) - card V) := by
    have hn : (card (State A H) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hm : (card (A × H) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [card_option, Nat.cast_add, Nat.cast_one, add_sub_right_comm, zpow_add₀ hn, zpow_one,
      mul_assoc, show (card (State A H) : ℚ) * (card (A × H) : ℚ)⁻¹ = card A by
        rw [show (card (State A H) : ℚ) = card A * (card (A × H) : ℚ) by
          simp [State], mul_assoc, mul_inv_cancel₀ hm, mul_one], mul_comm]
  unfold TorsionGraph.read
  simp_rw [he]
  simp only [f, entry_square, add_mul, mul_assoc, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  unfold replacement diagonal
  rw [← mul_assoc, hs]
  ring

/-- Squaring a shared matrix entry multiplies the marked gap by the
group order. The replicas cancel in this ratio. -/
theorem double_gap (he : card E = 16) :
    gap (double d j) H w = 49 * marked d H w j := by
  rw [gap, double_eq, double_eq, diagonal_eq H w d j he]
  have hs : card (State (ZMod 7 × ZMod 7) H) = card (State (ZMod 49) H) := by
    simp [State, ZMod.card]
  have hm : card ((ZMod 7 × ZMod 7) × H) = card (ZMod 49 × H) := by simp [ZMod.card]
  rw [hs, hm, add_sub_add_right_eq_sub, replacement_eq, replacement_eq]
  have hc : (card (ZMod 7 × ZMod 7) : ℚ) = 49 := by norm_num [ZMod.card]
  rw [hc, show (card (ZMod 49) : ℚ) = 49 by norm_num [ZMod.card],
    ← mul_sub, ← Finset.sum_sub_distrib]
  simp only [marked, coeff, mul_sub]

end TDCSG.Physics.TorsionSigned

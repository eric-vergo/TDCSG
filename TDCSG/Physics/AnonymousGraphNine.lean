/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.AnonymousGraphPartition

/-!
# Nine vertices suffice without collisions

At order forty-nine every proper identification on nine vertices loses
the gap. Thus every nine-vertex witness works unchanged under injectivity.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.AnonymousGraph

open Fintype TorsionGraph TorsionSigned
open Tetrahedron (Colour State projection)

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  (d : E → V × V) (H : Type*) [Fintype H] (t : E → Colour) (w : Colour → ℚ)

/-- Common graph normalization on the two order-forty-nine tables. -/
def scale (V E H : Type*) [Fintype V] [Fintype E] [Fintype H] : ℚ :=
  (card (State (ZMod 49) H) : ℚ) ^ ((card E : ℤ) - card V)

theorem state_card :
    card (State (ZMod 7 × ZMod 7) H) = card (State (ZMod 49) H) := by
  norm_num [State, ZMod.card, ← mul_assoc]

theorem coeff_ordinary :
    coeff d H t = scale V E H *
      (ordinary d (fun k => projection (ZMod 7 × ZMod 7) H (t k)) -
       ordinary d (fun k => projection (ZMod 49) H (t k))) := by
  rw [coeff, contraction, contraction, state_card, mul_sub]
  rfl

theorem gap_ordinary :
    gap d H w = scale V E H *
      (ordinary d (fun _ => blend w (projection (ZMod 7 × ZMod 7) H)) -
       ordinary d (fun _ => blend w (projection (ZMod 49) H))) := by
  rw [gap, TorsionGraph.read, TorsionGraph.read, state_card, mul_sub]
  rfl

variable [Nonempty H]

omit [DecidableEq V] in
theorem scale_ne_zero : scale V E H ≠ 0 := by
  unfold scale
  exact zpow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)

/-- The vertex lower bound is independent of the number of factors. -/
theorem nine (h : coeff d H t ≠ 0) : 9 ≤ card V := by
  obtain ⟨r, hr, _, hv⟩ := TorsionGraph.cost (colour d t) H (p := 7)
    (by decide) (Ne.symm (sub_ne_zero.mp h))
  have hsmall : ∀ i : Fin 5, Nat.choose i.val (i.val / 2) < 7 := by decide
  by_contra! h
  exact (hsmall ⟨r, by omega⟩).not_ge hr

/-- Every nine-vertex coloured gap is preserved with its original scale. -/
theorem coeff_distinct (hv : card V = 9) :
    coeff d H t = scale V E H *
      (distinct d (fun k => projection (ZMod 7 × ZMod 7) H (t k)) -
       distinct d (fun k => projection (ZMod 49) H (t k))) := by
  rw [coeff_ordinary]
  congr 1
  apply gap_eq_distinct
  intro W _ _ hw g
  have h : coeff g H t = 0 := by
    by_contra h
    exact (nine g H t h).not_gt (hw.trans_eq hv)
  rw [coeff_ordinary, mul_eq_zero, or_iff_right (scale_ne_zero H), sub_eq_zero] at h
  exact h

/-- The same exact identity for all signed mixtures on nine vertices. -/
theorem gap_distinct (hv : card V = 9) :
    gap d H w = scale V E H *
      (distinct d (fun _ => blend w (projection (ZMod 7 × ZMod 7) H)) -
       distinct d (fun _ => blend w (projection (ZMod 49) H))) := by
  rw [gap_ordinary]
  congr 1
  apply gap_eq_distinct
  intro W _ _ hw g
  have h : gap g H w = 0 := by
    classical
    rw [expansion]
    exact Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (by
      by_contra hu
      exact (nine g H u hu).not_gt (hw.trans_eq hv))
  rw [gap_ordinary, mul_eq_zero, or_iff_right (scale_ne_zero H), sub_eq_zero] at h
  exact h

end TDCSG.Physics.AnonymousGraph

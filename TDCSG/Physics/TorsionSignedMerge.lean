/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.TorsionSignedColour

/-!
# Identifying two table cells in a graph sum

Exchange the second cell with an independently summed cell. Its two
coordinates are fixed by the equality test and its replica stays free.
The redirected graph keeps every vertex, including the new isolate.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.TorsionSigned

open Fintype TorsionGraph
open Tetrahedron (Colour State projection label)

variable {V E A H : Type*} [Fintype V] [DecidableEq V]

/-- Cell coordinates, omitting the replica. -/
def cell (x : State A H) := (x.1, x.2.1)

private def reset (q : V → State A H) (v : V) (z : A × A) (i : V) : State A H :=
  if i = v then (z.1, z.2, (q v).2.2) else q i

private def exchange (v : V) :
    Equiv.Perm ((V → State A H) × (A × A)) :=
  let f := fun x : (V → State A H) × (A × A) => (reset x.1 v x.2, cell (x.1 v))
  have hf : Function.Involutive f := by
    intro x
    ext i <;> simp [f, reset, cell] <;> split <;> simp_all
  ⟨f, f, hf, hf⟩

variable [Fintype A] [DecidableEq A] [Fintype H]

private theorem reset_sum (u v : V) (h : u ≠ v) (F : (V → State A H) → ℚ) :
    (card (A × A) : ℚ) * (∑ q : V → State A H,
      if cell (q u) = cell (q v) then F q else 0) =
      ∑ q : V → State A H, F (reset q v (cell (q u))) := by
  let G (x : (V → State A H) × (A × A)) :=
    if cell (x.1 u) = cell (x.1 v) then F x.1 else 0
  have he := Equiv.sum_comp (exchange (A := A) (H := H) v) G
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  have h₁ (q : V → State A H) (z : A × A) :
      G (exchange v (q, z)) = if cell (q u) = z then F (reset q v z) else 0 := by
    change (if cell (reset q v z u) = cell (reset q v z v) then F (reset q v z) else 0) = _
    rw [show reset q v z u = q u by simp [reset, h],
      show cell (reset q v z v) = z by simp [reset, cell]]
  simp_rw [h₁, Fintype.sum_ite_eq] at he
  simpa [G, Finset.mul_sum] using he.symm

private def redirect (u v i : V) := if i = v then u else i

omit [Fintype V] [Fintype A] [DecidableEq A] [Fintype H] in
private theorem redirect_cell (q : V → State A H) (u v i : V) :
    cell (reset q v (cell (q u)) i) = cell (q (redirect u v i)) := by
  by_cases hi : i = v <;> simp [reset, cell, redirect, hi]

variable [AddGroup A] (w : Colour → ℚ)

private theorem blend_cell {x y x' y' : State A H} (hx : cell x = cell x')
    (hy : cell y = cell y') :
    blend w (projection A H) x y = blend w (projection A H) x' y' := by
  have hl {a b : State A H} (h : cell a = cell b) (k : Colour) : label k a = label k b := by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    cases k <;> simp [label, h₁, h₂]
  simp [blend, projection, hl hx, hl hy]

variable [Fintype E] [DecidableEq E] (d : E → V × V) (j : E) (A H)

/-- Product of the other factors, with edge `j` omitted. -/
def rest (q : V → State A H) :=
  ∏ e ∈ Finset.univ.erase j, blend w (projection A H) (q (d e).1) (q (d e).2)

/-- The correction term before applying the common scalar factors. -/
def diagonal :=
  ∑ q : V → State A H, if cell (q (d j).1) = cell (q (d j).2)
    then rest A H w d j q else 0

private abbrev Other := ↥((Finset.univ : Finset E).erase j)

private def redirected (e : Other j) : V × V :=
  let f := redirect (d j).1 (d j).2
  (f (d e.val).1, f (d e.val).2)

omit [Fintype V] in
private theorem rest_redirect (q : V → State A H) :
    rest A H w d j (reset q (d j).2 (cell (q (d j).1))) =
      ∏ e : Other j, blend w (projection A H)
        (q (redirected d j e).1) (q (redirected d j e).2) := by
  unfold rest
  rw [Finset.prod_subtype _ (p := fun e => e ∈ Finset.univ.erase j) (fun _ => Iff.rfl)]
  exact Finset.prod_congr rfl fun _ _ =>
    blend_cell w (redirect_cell _ _ _ _) (redirect_cell _ _ _ _)

/-- For a proper edge the redirected sum has an extra independent cell
on the newly isolated vertex. Both replicas were free throughout. -/
private theorem diagonal_read :
    read (redirected d j) (blend w (projection A H)) =
      (card (State A H) : ℚ) ^ ((card (Other j) : ℤ) - card V) *
        ((if (d j).1 = (d j).2 then 1 else (card (A × A) : ℚ)) * diagonal A H w d j) := by
  unfold TorsionGraph.read
  congr 1
  simp_rw [← rest_redirect]
  by_cases h : (d j).1 = (d j).2
  · have hr (q : V → State A H) : reset q (d j).2 (cell (q (d j).2)) = q := by
      funext i
      by_cases hi : i = (d j).2 <;> simp [reset, hi, cell]
    simp [diagonal, h, hr]
  simp only [h, ↓reduceIte]
  exact (reset_sum _ _ h (rest A H w d j)).symm

variable [Nonempty H]

/-- A cell identification followed by fifteen factors ties for both tables,
including for a loop and for arbitrary signed weights. -/
theorem diagonal_eq (he : card E = 16) :
    diagonal (ZMod 7 × ZMod 7) H w d j = diagonal (ZMod 49) H w d j := by
  have hi : card (Other j) = 15 := by
    simp [Other, he]
  have heq : read (redirected d j) (blend w (projection (ZMod 7 × ZMod 7) H)) =
      read (redirected d j) (blend w (projection (ZMod 49) H)) := by
    by_contra h
    have := blend_sixteen _ _ _ (Ne.symm h)
    omega
  rw [diagonal_read, diagonal_read] at heq
  simp only [State, card_prod, ZMod.card, show 7 * 7 = (49 : ℕ) by decide] at heq
  have hh : (card H : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_right_inj' (zpow_ne_zero _ (by push_cast; positivity)),
    mul_right_inj' (by split <;> norm_num)] at heq
  exact heq

end TDCSG.Physics.TorsionSigned

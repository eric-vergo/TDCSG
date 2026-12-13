/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.Origami
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Prod

/-!
# Cells and links of square gluings

Edges are pairs of sides. The cycles of the link permutation identify the
vertices. Transitivity of the four-step corner permutation implies both a
single link and transitivity on squares, with Euler characteristic 1 - d.
-/

@[expose] public section

namespace TDCSG.Suspension.Origami

variable {d : ℕ} (O : Origami d)

/-- A side is indexed by square, axis of the outward normal and sign.
False denotes the x-axis in the second slot and a negative sign in the third. -/
abbrev Side (d : ℕ) := Fin d × Bool × Bool

/-- Permutation across the positive side normal to a specified axis. -/
def across (axis : Bool) : Equiv.Perm (Fin d) := if axis then O.v else O.h

/-- The side on the opposite bank of the seam. -/
def mate : Side d → Side d
  | (i, a, true) => (O.across a i, a, false)
  | (i, a, false) => ((O.across a).symm i, a, true)

theorem mate_pair (e : Side d) : O.mate (O.mate e) = e ∧ O.mate e ≠ e := by
  rcases e with ⟨i, a, _ | _⟩ <;> simp [mate]

/-- Edge classes under the actual side pairings. -/
def Edge := Quot (fun e f => O.mate e = f)

/-- Each edge has exactly one positive representative. -/
def edgeEquiv : O.Edge ≃ Fin d × Bool where
  toFun := Quot.lift (fun (i, a, b) => (if b then i else (O.across a).symm i, a)) (by
    rintro ⟨i, a, _ | _⟩ _ rfl <;> simp [mate])
  invFun := fun (i, a) => Quot.mk _ (i, a, true)
  left_inv := by
    intro e
    induction e using Quot.inductionOn with
    | _ x =>
      rcases x with ⟨i, a, _ | _⟩
      · exact (Quot.sound (r := fun e f => O.mate e = f) (a := (i, a, false)) rfl).symm
      · rfl
  right_inv := by rintro ⟨i, a⟩; rfl

theorem card_edge : Nat.card O.Edge = 2 * d := by
  rw [Nat.card_congr O.edgeEquiv, Nat.card_eq_fintype_card]
  simp [Nat.mul_comm]

/-- A corner is a square with its x and y coordinates, false standing for zero. -/
abbrev Corner (d : ℕ) := Fin d × Bool × Bool

/-- Successive sectors about a vertex. Starting at bottom left we cross the
bottom, left, top, right seams in this order. -/
def link : Equiv.Perm (Corner d) where
  toFun
    | (i, false, false) => (O.v.symm i, false, true)
    | (i, false, true) => (O.h.symm i, true, true)
    | (i, true, true) => (O.v i, true, false)
    | (i, true, false) => (O.h i, false, false)
  invFun
    | (i, false, true) => (O.v i, false, false)
    | (i, true, true) => (O.h i, false, true)
    | (i, true, false) => (O.v.symm i, true, true)
    | (i, false, false) => (O.h.symm i, true, false)
  left_inv := by rintro ⟨i, _ | _, _ | _⟩ <;> simp
  right_inv := by rintro ⟨i, _ | _, _ | _⟩ <;> simp

/-- Vertices are corners identified by incident seams. -/
def Vertex := Quot (fun c e => O.link c = e)

/-- The first return of the link traversal to bottom-left corners. -/
def turn (i : Fin d) : Fin d := O.h (O.v (O.h.symm (O.v.symm i)))

theorem link_four (i : Fin d) :
    O.link^[4] (i, false, false) = (O.turn i, false, false) := rfl

/-- Each bottom-left corner reaches a fixed one under the commutator. -/
def OneCycle : Prop := ∃ i, ∀ j, ∃ n : ℕ, O.turn^[n] j = i

theorem single_link (h : O.OneCycle) :
    ∃ c, ∀ e, ∃ n : ℕ, O.link^[n] e = c := by
  obtain ⟨i, hi⟩ := h
  have hb (j : Fin d) : ∃ n : ℕ, O.link^[n] (j, false, false) = (i, false, false) := by
    obtain ⟨n, hn⟩ := hi j
    refine ⟨4 * n, ?_⟩
    suffices ∀ k : ℕ, O.link^[4 * k] (j, false, false) = (O.turn^[k] j, false, false) by
      rw [this, hn]
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih, link_four,
        Function.iterate_succ_apply']
  refine ⟨(i, false, false), ?_⟩
  rintro ⟨j, _ | _, _ | _⟩
  · exact hb j
  · obtain ⟨n, hn⟩ := hb (O.h (O.v (O.h.symm j)))
    exact ⟨n + 3, hn⟩
  · obtain ⟨n, hn⟩ := hb (O.h j)
    exact ⟨n + 1, hn⟩
  · obtain ⟨n, hn⟩ := hb (O.h (O.v j))
    exact ⟨n + 2, hn⟩

theorem card_vertex (h : O.OneCycle) : Nat.card O.Vertex = 1 := by
  obtain ⟨c, hc⟩ := O.single_link h
  let q := Quot.mk (fun e f => O.link e = f)
  refine Nat.card_eq_one_iff_exists.mpr ⟨q c, ?_⟩
  intro v
  induction v using Quot.inductionOn with
  | _ x =>
    obtain ⟨n, rfl⟩ := hc x
    change q x = q (O.link^[n] x)
    clear hc
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (Quot.sound rfl)

/-- No nonempty proper subset of labels is invariant under both gluings. -/
def Transitive : Prop :=
  ∀ S : Set (Fin d), S.Nonempty → (∀ i, i ∈ S ↔ O.h i ∈ S) →
    (∀ i, i ∈ S ↔ O.v i ∈ S) → ∀ i, i ∈ S

theorem transitive (h : O.OneCycle) : O.Transitive := by
  obtain ⟨i, hi⟩ := h
  rintro S ⟨j, hj⟩ hh hv k
  have hstep (a : Fin d) : O.turn a ∈ S ↔ a ∈ S := by
    rw [turn, ← hh, ← hv, hh (O.h.symm _), Equiv.apply_symm_apply, hv (O.v.symm _),
      Equiv.apply_symm_apply]
  have hc (a : Fin d) : i ∈ S ↔ a ∈ S := by
    obtain ⟨n, rfl⟩ := hi a
    clear hi
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hstep, ih]
  exact (hc k).mp ((hc j).mpr hj)

/-- Euler characteristic of the square cell decomposition. -/
noncomputable def euler : ℤ :=
  (Nat.card O.Vertex : ℤ) - Nat.card O.Edge + Nat.card (Fin d)

theorem euler_eq (h : O.OneCycle) : O.euler = 1 - (d : ℤ) := by
  rw [euler, O.card_vertex h, card_edge, Nat.card_fin]
  omega

end TDCSG.Suspension.Origami
end

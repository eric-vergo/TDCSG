/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Range

/-!
# Labelled translation graphs on intervals

An edge type specifies two labels and a shift between their real coordinates. Each occurrence
of the type can be traversed in either direction. An edge is available on a set of vertices
if both its endpoints belong to that set.
-/

@[expose] public section

namespace TDCSG.CriticalRadius

/-- Endpoint functions for the vertex windows and the labelled translations between them. -/
structure IntervalSystem (ι κ : Type*) where
  /-- Lower endpoint of each window. -/
  lo : ι → ℝ
  /-- Upper endpoint of each window. -/
  hi : ι → ℝ
  /-- Source label of each edge type. -/
  src : κ → ι
  /-- Target label of each edge type. -/
  dst : κ → ι
  /-- Change in coordinate from the source to the target. -/
  shift : κ → ℝ

namespace IntervalSystem

open Relation Set

variable {ι κ : Type*} (G : IntervalSystem ι κ)

/-- Source vertex of an edge occurrence. -/
def left (p : κ × ℝ) : ι × ℝ := (G.src p.1, p.2)

/-- Target vertex of an edge occurrence. -/
def right (p : κ × ℝ) : ι × ℝ := (G.dst p.1, p.2 + G.shift p.1)

/-- Membership in the closed window obtained by moving both endpoints inward by `t`. -/
def Active (t : ℝ) (v : ι × ℝ) : Prop :=
  G.lo v.1 + t ≤ v.2 ∧ v.2 ≤ G.hi v.1 - t

/-- Edge occurrences with both endpoints in the specified set. -/
def edgesOn (S : Set (ι × ℝ)) : Set (κ × ℝ) :=
  {p | G.left p ∈ S ∧ G.right p ∈ S}

/-- Edge occurrences available at parameter `t`. -/
def edges (t : ℝ) : Set (κ × ℝ) := G.edgesOn {v | G.Active t v}

/-- A step using an occurrence from `E`, in either direction. -/
def Step (E : Set (κ × ℝ)) (u v : ι × ℝ) : Prop :=
  ∃ p ∈ E, (G.left p = u ∧ G.right p = v) ∨ (G.left p = v ∧ G.right p = u)

/-- Reachability by a finite walk using occurrences from `E`. -/
def Reach (E : Set (κ × ℝ)) : ι × ℝ → ι × ℝ → Prop := ReflTransGen (G.Step E)

/-- The vertices reachable from `u`. Every vertex with no edges forms a singleton component. -/
def comp (E : Set (κ × ℝ)) (u : ι × ℝ) : Set (ι × ℝ) := {v | G.Reach E u v}

/-- Translate the real coordinate of a labelled vertex or occurrence. -/
def move {α : Type*} (s : ℝ) (p : α × ℝ) : α × ℝ := (p.1, p.2 + s)

variable {G} {E F : Set (κ × ℝ)} {S : Set (ι × ℝ)} {u v w : ι × ℝ} {s : ℝ}

@[simp] theorem move_zero {α : Type*} (p : α × ℝ) : move 0 p = p := by
  simp [move]

theorem move_move {α : Type*} (s t : ℝ) (p : α × ℝ) :
    move t (move s p) = move (s + t) p := by
  simp [move, add_assoc]

@[simp] theorem move_neg_move {α : Type*} (s : ℝ) (p : α × ℝ) :
    move (-s) (move s p) = p := by
  rw [move_move, add_neg_cancel, move_zero]

theorem move_injective {α : Type*} (s : ℝ) : Function.Injective (move (α := α) s) := by
  intro a b h
  have hfst := congrArg Prod.fst h
  have hsnd := congrArg Prod.snd h
  exact Prod.ext hfst (add_right_cancel hsnd)

@[simp] theorem left_move (p : κ × ℝ) (s : ℝ) :
    G.left (move s p) = move s (G.left p) := rfl

@[simp] theorem right_move (p : κ × ℝ) (s : ℝ) :
    G.right (move s p) = move s (G.right p) := by
  simp [right, move, add_right_comm p.2]

theorem Step.symm (h : G.Step E u v) : G.Step E v u := by
  obtain ⟨p, hp, huv⟩ := h
  exact ⟨p, hp, huv.symm⟩

theorem Step.mono (h : G.Step E u v) (hEF : E ⊆ F) : G.Step F u v := by
  obtain ⟨p, hp, huv⟩ := h
  exact ⟨p, hEF hp, huv⟩

theorem Step.mem_of_edgesOn (h : G.Step (G.edgesOn S) u v) : u ∈ S ∧ v ∈ S := by
  obtain ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact hp
  · exact ⟨hp.2, hp.1⟩

/-- An occurrence witnessing a step is available on every set containing its endpoints. -/
theorem Step.to_edgesOn (h : G.Step E u v) (hu : u ∈ S) (hv : v ∈ S) :
    G.Step (G.edgesOn S) u v := by
  obtain ⟨p, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨p, ⟨hu, hv⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨p, ⟨hv, hu⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- A step translates whenever its witnessing occurrence is available after translation. -/
theorem Step.move (h : G.Step E u v) (hEF : ∀ p ∈ E, move s p ∈ F) :
    G.Step F (move s u) (move s v) := by
  obtain ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨move s p, hEF p hp, Or.inl ⟨G.left_move p s, G.right_move p s⟩⟩
  · exact ⟨move s p, hEF p hp, Or.inr ⟨G.left_move p s, G.right_move p s⟩⟩

theorem reach_of_step (h : G.Step E u v) : G.Reach E u v := ReflTransGen.single h

theorem Reach.symm (h : G.Reach E u v) : G.Reach E v u := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hstep ih => exact ReflTransGen.head hstep.symm ih

theorem Reach.trans (huv : G.Reach E u v) (hvw : G.Reach E v w) : G.Reach E u w :=
  ReflTransGen.trans huv hvw

theorem Reach.mono (h : G.Reach E u v) (hEF : E ⊆ F) : G.Reach F u v :=
  ReflTransGen.mono (fun _ _ hstep ↦ Step.mono hstep hEF) u v h

/-- A walk translates when all its allowed occurrences translate to allowed occurrences. -/
theorem Reach.move (h : G.Reach E u v) (hEF : ∀ p ∈ E, move s p ∈ F) :
    G.Reach F (move s u) (move s v) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hstep ih => exact ReflTransGen.tail ih (hstep.move hEF)

@[simp] theorem mem_comp_self : u ∈ G.comp E u := ReflTransGen.refl

theorem comp_eq_of_mem (h : v ∈ G.comp E u) : G.comp E v = G.comp E u :=
  Set.Subset.antisymm (fun _ hv ↦ Reach.trans h hv) (fun _ hu ↦ Reach.trans (Reach.symm h) hu)

/-- If every step from a set stays in the set, so does the component of each of its vertices. -/
theorem comp_subset_of_step (hu : u ∈ S) (hS : ∀ ⦃v w⦄, v ∈ S → G.Step E v w → w ∈ S) :
    G.comp E u ⊆ S := by
  intro v hv
  change G.Reach E u v at hv
  induction hv with
  | refl => exact hu
  | tail _ hstep ih => exact hS ih hstep

/-- If the translated component lies in `S`, its walks remain walks on `S`. -/
theorem Reach.move_edgesOn (h : G.Reach E u v)
    (hS : ∀ w ∈ G.comp E u, IntervalSystem.move s w ∈ S) :
    G.Reach (G.edgesOn S) (IntervalSystem.move s u) (IntervalSystem.move s v) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail v w huv hstep ih =>
    have hs : G.Step univ (IntervalSystem.move s v) (IntervalSystem.move s w) :=
      hstep.move fun _ _ ↦ mem_univ _
    exact ReflTransGen.tail ih (hs.to_edgesOn (hS v huv) (hS w (ReflTransGen.tail huv hstep)))

/-- Every vertex has finitely many neighbors when there are finitely many edge types. -/
theorem finite_neighbors [Finite κ] : {v | G.Step E u v}.Finite := by
  refine (finite_range (fun e ↦ (G.dst e, u.2 + G.shift e))).union
    (finite_range (fun e ↦ (G.src e, u.2 - G.shift e))) |>.subset ?_
  intro v hv
  obtain ⟨p, _, ⟨hl, hr⟩ | ⟨hl, hr⟩⟩ := hv
  · have hx : p.2 = u.2 := congrArg Prod.snd hl
    exact Or.inl ⟨p.1, by rw [← hr, right, hx]⟩
  · have hx : p.2 = u.2 - G.shift p.1 := eq_sub_of_add_eq (congrArg Prod.snd hr)
    exact Or.inr ⟨p.1, by rw [← hl, left, hx]⟩

end IntervalSystem

end TDCSG.CriticalRadius

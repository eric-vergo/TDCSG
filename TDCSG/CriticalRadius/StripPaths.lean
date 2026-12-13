/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Strip
import TDCSG.ForMathlib.RecurrentWalk

/-!
# Infinite walks in strips

In a strip graph with symmetric edges and loops, a vertex with unbounded active reach
starts a walk visiting active vertices at arbitrarily large heights.
-/

@[expose] public section

open Set

namespace TDCSG.CriticalRadius.StripGraph

variable {V : Type*} {E : Type} [NormedAddCommGroup E] {G : StripGraph V E}

private theorem Path.reflTransGen {P : V → Prop} {u v : V} (h : G.Path P u v) :
    Relation.ReflTransGen (fun a b ↦ P a ∧ G.Adj a b ∧ P b) u v := by
  induction h with
  | nil => exact .refl
  | cons hu huv htail ih => exact ih.head ⟨hu, huv, htail.source⟩

/-- Unbounded active reach in a strip graph with symmetric edges and loops gives an active walk
with infinitely many vertices. -/
theorem ReachesUnbounded.exists_infinite_walk {p : E} {r : ℝ} {u : V}
    (h : G.ReachesUnbounded p r u) (hrefl : ∀ a, G.Adj a a)
    (hsymm : ∀ ⦃a b⦄, G.Adj a b → G.Adj b a) :
    ∃ v : ℕ → V, (range v).Infinite ∧ (∀ i, G.Active p r (v i)) ∧
      ∀ i, G.Adj (v i) (v (i + 1)) := by
  choose target hheight hpath using h
  let adj (a b : V) := G.Active p r a ∧ G.Adj a b ∧ G.Active p r b
  let : Std.Symm adj := ⟨fun _ _ h ↦ ⟨h.2.2, hsymm h.2.1, h.1⟩⟩
  have hu := (hpath 0).source
  obtain ⟨v, _, hstep, hvisits⟩ := Relation.exists_recurrent_walk
    (E := adj) (x := u) (S := range target) ⟨hu, hrefl u, hu⟩ (countable_range target)
    (by rintro _ ⟨L, rfl⟩; exact (hpath L).reflTransGen)
  have hsubset : range target ⊆ range v := by
    intro a ha
    obtain ⟨i, _, hi⟩ := hvisits 0 a ha
    exact ⟨i, hi⟩
  have hinfinite : (range target).Infinite := by
    intro hf
    obtain ⟨L, hL⟩ := (hf.image G.height).bddAbove
    have hub : G.height (target (L + 1)) ≤ L := hL ⟨_, mem_range_self _, rfl⟩
    have hlb := hheight (L + 1)
    omega
  exact ⟨v, hinfinite.mono hsubset, fun i ↦ (hstep i).1, fun i ↦ (hstep i).2.1⟩

end TDCSG.CriticalRadius.StripGraph

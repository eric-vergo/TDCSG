/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PentagridWalk
public import TDCSG.Walls.PentagridWindow

/-!
# Reducing grid walks to the two middle levels

Outside the middle levels a generic grid walk must immediately return to a
middle level. A detour for each such excursion suffices for a global walk with
the same radius allowance as a single detour.
-/

@[expose] public section

namespace TDCSG.Five.Label

theorem GridNeighbor.mono {u : ℂ} {B C : ℝ} {a b : Label} (h : GridNeighbor u B a b)
    (hB : B ≤ C) : GridNeighbor u C a b :=
  ⟨⟨h.1.1, h.1.2.trans hB⟩, ⟨h.2.1.1, h.2.1.2.trans hB⟩, h.2.2⟩

theorem GridNeighbor.deep_right {u : ℂ} {B : ℝ} {a b : Label} (h : GridNeighbor u B a b)
    (hu : GenericShift u) (ha : ¬Deep a) : Deep b := by
  obtain ⟨⟨⟨x, hx⟩, -⟩, ⟨⟨y, hy⟩, -⟩, i, hi⟩ := h
  obtain ⟨hl, hr⟩ := hu.gridClosed_weight hx
  obtain ⟨hl', hr'⟩ := hu.gridClosed_weight hy
  unfold Deep at ha ⊢
  rcases hi with hi | hi
  · have he := congrArg weight hi
    rw [map_add, weight_basis] at he
    omega
  · have he := congrArg weight hi
    rw [map_add, weight_basis] at he
    omega

/-- Replace excursions independently, enlarging the radius just once. -/
theorem reduce_gridWalk {u : ℂ} (hu : GenericShift u) {B C : ℝ} (hB : B ≤ C)
    (detour : ∀ {a b c : Label}, Deep a → ¬Deep b → Deep c →
      GridNeighbor u B a b → GridNeighbor u B b c →
      Relation.ReflTransGen (DeepNeighbor u C) a c)
    {a b : Label} (ha : Deep a) (hb : Deep b)
    (h : Relation.ReflTransGen (GridNeighbor u B) a b) :
    Relation.ReflTransGen (DeepNeighbor u C) a b := by
  let P := Relation.ReflTransGen (DeepNeighbor u C) a
  have aux : (Deep b ∧ P b) ∨ (¬Deep b ∧ ∃ d, Deep d ∧ P d ∧ GridNeighbor u B d b) := by
    clear hb
    induction h with
    | refl => exact Or.inl ⟨ha, .refl⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨hb, hp⟩ | ⟨hb, d, hd, hp, hdb⟩
      · by_cases hc : Deep c
        · exact Or.inl ⟨hc, hp.tail ⟨hbc.mono hB, hb, hc⟩⟩
        · exact Or.inr ⟨hc, b, hb, hp, hbc⟩
      · have hc := hbc.deep_right hu hb
        exact Or.inl ⟨hc, hp.trans (detour hd hb hc hdb hbc)⟩
  exact (aux.resolve_right (fun h ↦ h.1 hb)).2

end TDCSG.Five.Label

end

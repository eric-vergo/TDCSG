/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.Marking

/-!
# A three-point tile with a distinguished point

The ambient permutations act on four points. Within the tile, a change of the distinguished
point gives a different placement even if the support is unchanged. Two copies of this
prototile with distinct indices give six possible placements above each geometric support.
-/

@[expose] public section

namespace TDCSG.Tiling.Marking.ThreePoint

open DiscreteTiling
open scoped Pointwise

/-- The fourth point lies outside the prototile. -/
def carrier : Set (Fin 4) := {0, 1, 2}

/-- Permutations preserving the three-point support. -/
abbrev K := MulAction.stabilizer (Equiv.Perm (Fin 4)) carrier

/-- Permutations that also fix the distinguished point. -/
abbrev H := MulAction.stabilizer K (0 : Fin 4)

/-- Two indices for the same marked prototile. -/
def tiles : Protoset (Equiv.Perm (Fin 4)) (Fin 4) Bool := ⟨fun _ ↦ ⟨carrier, H⟩⟩

private def swap₀₁ : K := ⟨Equiv.swap 0 1, by
  rw [MulAction.mem_stabilizer_iff, carrier, Set.smul_set_insert, Set.smul_set_insert,
    Set.smul_set_singleton]
  change ({1, 0, 2} : Set (Fin 4)) = {0, 1, 2}
  exact Set.insert_comm _ _ _⟩

private def swap₁₂ : K := ⟨Equiv.swap 1 2, by
  rw [MulAction.mem_stabilizer_iff, carrier, Set.smul_set_insert, Set.smul_set_insert,
    Set.smul_set_singleton]
  change ({0, 2, 1} : Set (Fin 4)) = {0, 1, 2}
  exact congrArg (insert 0) (Set.pair_comm _ _)⟩

/-- Conjugating the swap of 1 and 2 by the swap of 0 and 1 moves the distinguished point. -/
theorem not_normal : ¬ H.Normal := by
  intro h
  have hb : swap₁₂ ∈ H := MulAction.mem_stabilizer_iff.mpr rfl
  have hbad : swap₀₁ * swap₁₂ * swap₀₁⁻¹ ∈ H := h.conj_mem swap₁₂ hb swap₀₁
  have hneq : (2 : Fin 4) = 0 := MulAction.mem_stabilizer_iff.mp hbad
  exact absurd hneq (by decide)

/-- The distinguished point can be placed at each of the three points of the tile. -/
theorem index : H.index = 3 := by
  have horb : MulAction.orbit K (0 : Fin 4) = carrier := by
    ext x
    rw [MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, rfl⟩
      have hm : (g : Equiv.Perm (Fin 4)) • 0 ∈ (g : Equiv.Perm (Fin 4)) • carrier :=
        Set.smul_mem_smul_set (by simp [carrier])
      rwa [MulAction.mem_stabilizer_iff.mp g.property] at hm
    · simp only [carrier, Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl | rfl)
      · exact ⟨1, rfl⟩
      · exact ⟨swap₀₁, rfl⟩
      · exact ⟨swap₁₂ * swap₀₁, rfl⟩
  rw [H, MulAction.index_stabilizer, horb, carrier, Set.ncard_insert_of_notMem (by decide),
    Set.ncard_pair (by decide)]

/-- At each fixed index, the same geometric tile admits three markings. -/
theorem card_at_index (i : Bool) (g : Equiv.Perm (Fin 4)) :
    Nat.card {u : PlacedTile tiles // u.index = i ∧ (u : Set (Fin 4)) = g • carrier} = 3 :=
  (card_fibre (ps := tiles) ⟨i, g⟩).trans index

/-- Forgetting both the marking and the index gives a fibre of size six. -/
theorem card_support (g : Equiv.Perm (Fin 4)) :
    Nat.card {u : PlacedTile tiles // (u : Set (Fin 4)) = g • carrier} = 6 := by
  refine (card_const Bool g ⟨carrier, H⟩).trans ?_
  change Nat.card Bool * H.index = 6
  rw [index, Nat.card_eq_fintype_card]
  decide

end TDCSG.Tiling.Marking.ThreePoint

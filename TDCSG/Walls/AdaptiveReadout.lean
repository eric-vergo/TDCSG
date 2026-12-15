/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.AdaptiveReadoutBasic
public import TDCSG.Walls.AdaptiveReadoutData

/-!
# Adaptive parity readout for one fivefold orbit

The six inputs are translates of the same chart. Two sequential occupation
queries within internal radius nine recover parity, and every fixed pair
of queries anywhere in the plane has a collision across parity classes.
-/

public section

namespace TDCSG.Walls.AdaptiveReadout

private theorem table_decodes (i : Fin 6) :
    (if answerTable 0 i then answerTable 1 i else !(answerTable 2 i)) = decide (Even i.val) :=
  (show ∀ j : Fin 6,
    (if answerTable 0 j then answerTable 1 j else !(answerTable 2 j)) = decide (Even j.val) by
      decide +kernel) i

open Classical in
/-- Query A first, then use B after a hit or the negation of C after a miss. -/
theorem adaptive_decodes (i : Fin 6) :
    Even i.val ↔ if probe 0 ∈ observation i then probe 1 ∈ observation i
      else probe 2 ∉ observation i := by
  have h j : probe j ∈ observation i ↔ answerTable j i = true := by
    rw [← probeAnswer_eq_table, probeAnswer_iff]
  have he : Even i.val ↔
      (if answerTable 0 i then answerTable 1 i else !(answerTable 2 i)) = true := by
    rw [table_decodes, decide_eq_true_eq]
  rw [he]
  by_cases hA : probe 0 ∈ observation i
  · rw [ite_eq_left hA, ite_eq_left ((h 0).mp hA), h]
  · rw [ite_eq_right hA, ite_eq_right (mt (h 0).mpr hA), h]
    simp

/-- Every fixed pair of sites has identical answers on some two adjacent inputs. -/
theorem fixed_pair_collides (u : Fin 2 → ℂ) :
    ∃ i : Fin 5, ∀ l, u l ∈ observation i.castSucc ↔ u l ∈ observation i.succ := by
  have hcard : 2 * 2 < (changeEdges (fun i : Fin (5 + 1) ↦ Even i.val)).card := by
    rw [changeEdges_even, Finset.card_univ, Fintype.card_fin]
    decide
  obtain ⟨i, -, hi⟩ := exists_adjacent_agree_of_lt_changes necklaceRadius_le_radius
    strictMono_offset.monotone offset_span u (fun j ↦ Even j.val) hcard
  exact ⟨i, by simpa only [observation_eq_row] using hi⟩

/-- Even an arbitrary decoder cannot recover parity from any fixed pair of sites. -/
theorem no_fixed_pair_decoder (u : Fin 2 → ℂ) (decode : (Fin 2 → Prop) → Prop) :
    ¬ ∀ i : Fin 6, Even i.val ↔ decode (fun l ↦ u l ∈ observation i) := by
  intro hdecode
  have hchanges := card_changes_le necklaceRadius_le_radius strictMono_offset.monotone
    offset_span u (by simpa only [← observation_eq_row] using hdecode)
  rw [changeEdges_even, Finset.card_univ, Fintype.card_fin] at hchanges
  omega

/-- A strategy consisting of just one query cannot recover parity. -/
theorem no_single_probe_decoder (u : ℂ) (decode : Prop → Prop) :
    ¬ ∀ i : Fin 6, Even i.val ↔ decode (u ∈ observation i) :=
  no_fixed_pair_decoder (fun _ ↦ u) (fun answers ↦ decode (answers 0))

open Classical in
/-- The same three sites suffice if all the queries must be fixed in advance. -/
theorem exists_fixed_three_decoder :
    ∃ decode : (Fin 3 → Prop) → Prop, ∀ i : Fin 6, Even i.val ↔ decode (fun j ↦
      probe j ∈ observation i) :=
  ⟨fun answers ↦ if answers 0 then answers 1 else ¬ answers 2, adaptive_decodes⟩

end TDCSG.Walls.AdaptiveReadout

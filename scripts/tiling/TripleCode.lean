/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Tiling

/-! # Known erasure tests on nine qubits -/

open TDCSG.Tiling.Distance TDCSG.Tiling.TripleCode TDCSG.Physics.Code
open scoped ComplexConjugate

namespace TripleCodeTests

def block : Finset Site := {(0, 0), (0, 1), (0, 2)}
def transversal : Finset Site := {(0, 0), (1, 0), (2, 0)}
def four : Finset Site := {(0, 0), (0, 1), (1, 0), (1, 1)}

theorem family_card : family.card = 8 := by decide +kernel
theorem sharp : distance column = family.vcDim := distance_eq.trans vcDim.symm
theorem distance_one : distance (encode 1) = 1 := distance_encode
theorem distance_two : distance (encode 2) = 2 := distance_encode
theorem distance_five : distance (encode 5) = 3 := distance_encode

theorem all_rows : ∀ p : Fin 3 → Bool, ∃ i, column i (fun j ↦ p j.1) ≠ 0 :=
  fun p ↦ (support_iff _).mpr ⟨p, fun _ ↦ rfl⟩

theorem single_mark_zero (i : Bool) : column i (fun j ↦ decide (j = (0, 0))) = 0 := by
  by_contra h
  obtain ⟨p, hp⟩ := support _ _ h
  exact Bool.false_ne_true ((hp (0, 1)).trans (hp (0, 0)).symm)

theorem pairs (s : Finset Site) (h : s.card ≤ 2) : Recoverable column s :=
  recoverable_of_card_lt s (by omega)

theorem four_recoverable : Recoverable column four := (recoverable_iff _).mpr (by decide)

theorem decode_coherence :
    let h := correctable four (by decide) (by decide)
    h.decode false (Patch.Correctable.erase (branch column four false)
      (branch column four true)) false true = 1 := by
  simpa [column, ket] using decode four (by decide) (by decide) false true false true

theorem transversal_fails : ¬ Recoverable column transversal :=
  (recoverable_iff _).not.mpr (by decide)
theorem block_fails : ¬ Recoverable column block := (recoverable_iff _).not.mpr (by decide)

theorem block_equal (e f : block → Bool) :
    unitGram column block e f false false = unitGram column block e f true true :=
  (lost_equal_iff block).mpr (by decide) e f

theorem block_cross : (∑ e, unitGram column block e
    (TDCSG.Tiling.TripleCode.flip 0 (fun x ↦ x.val.1) e) false true) = 1 :=
  logicalX block 0 (by decide) false true

theorem transversal_cross (e f : transversal → Bool) :
    unitGram column transversal e f false true = 0 :=
  (lost_cross_iff transversal).mpr (by decide) e f

theorem transversal_distinct : ¬ ∀ e f, unitGram column transversal e f false false =
    unitGram column transversal e f true true :=
  (lost_equal_iff transversal).not.mpr (by decide)

theorem four_compl_fails : ¬ Recoverable column fourᶜ :=
  (recoverable_compl_iff _).not.mpr (by decide)

theorem erased_recovers : Recoverable column (block ∪ transversal)ᶜ :=
  (recoverable_compl_iff _).mpr (by decide)

def good : Finset (Finset Site) := Finset.univ.filter fun s : Finset Site ↦
  (∃ k, ∀ l, (k, l) ∉ s) ∧ ∀ k, ∃ l, (k, l) ∉ s

/-- Count every known erasure with an exact decoder, including the empty loss. -/
theorem count : ∃ G : Finset (Finset Site), G.card = 127 ∧
    (∀ s, s ∈ G ↔ Recoverable column s) ∧ ∀ s ∈ G, s.card ≤ 4 := by
  refine ⟨good, by decide +kernel, fun s ↦ ?_, ?_⟩
  · simp [good, recoverable_iff]
  · exact (by decide +kernel : ∀ s ∈ good, s.card ≤ 4)

#print axioms isCode
#print axioms support_iff
#print axioms word_two
#print axioms shor_coeff
#print axioms decode
#print axioms logicalX
#print axioms logicalZ
#print axioms lost_equal_iff
#print axioms lost_cross_iff
#print axioms recoverable_encode_iff
#print axioms recoverable_compl_iff
#print axioms distance_encode
#print axioms distance_eq
#print axioms vcDim
#print axioms distance_le_three
#print axioms count

end TripleCodeTests

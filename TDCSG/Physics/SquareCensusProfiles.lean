/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareCensusRecurrence
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Extremal frequencies in eight and nine slots

Normalize at zero and sort the remaining five residues. The recurrence
only needs to be checked on weakly increasing quintuples. This symmetry
of the counts does not enlarge the planar group.
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift Finset

namespace TDCSG.Physics.ActionReadout.Square.Census

variable {k : ℕ} {B : Erasure} {x : Slots k} {ψ : Frequency B}

/-- Zero at the distinguished site, followed by the other residues in increasing order. -/
def profile (r : Fin 5 → Fin 4) : List ℕ :=
  0 :: List.ofFn (fun i ↦ (r (Tuple.sort r i)).val)

/-- An extension has the parity of the block length. Its two ranks are
computed on the same sorted list. -/
theorem profile_counts {r : Fin 5 → Fin 4} (h : phase (normalized r) = extended B x ψ) :
    (profile r).sum % 2 = k % 2 ∧
    (sector B x ψ).card = rank k 0 (profile r) ∧
    (freeSector B x ψ).card = rank k 3 (profile r) := by
  let f (i : Fin 5) : Site := (Tuple.sort r i).succ
  let l := 0 :: List.ofFn f
  have hl : l.Nodup := by
    rw [List.nodup_cons, List.nodup_ofFn]
    refine ⟨?_, (Fin.succ_injective 5).comp (Tuple.sort r).injective⟩
    intro he
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp he
    exact Fin.succ_ne_zero _ hi
  have hu : l.toFinset = univ := by
    apply eq_univ_of_forall
    intro i
    cases i using Fin.cases with
    | zero => simp [l]
    | succ j =>
      have hs : f ((Tuple.sort r).symm j) = j.succ := by simp [f]
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _
        (List.mem_ofFn.mpr ⟨_, hs⟩))
  have hm : profile r = l.map (normalized r) := by
    simp [profile, l, f, normalized]
  rw [hm, ← List.sum_toFinset _ hl, hu]
  exact ⟨parity h, card_sector h l hl hu, card_freeSector h l hl hu⟩

theorem sorted_test (P : List ℕ → Prop) (r : Fin 5 → Fin 4)
    (h : ∀ a b c d e : Fin 4, a ≤ b → b ≤ c → c ≤ d → d ≤ e →
      P [0, a.val, b.val, c.val, d.val, e.val]) : P (profile r) := by
  have hm := Tuple.monotone_sort r
  exact h _ _ _ _ _ (hm (by decide : (0 : Fin 5) ≤ 1)) (hm (by decide : (1 : Fin 5) ≤ 2))
    (hm (by decide : (2 : Fin 5) ≤ 3)) (hm (by decide : (3 : Fin 5) ≤ 4))

/-- The two normalized shapes of a single distinguished site with residue one. -/
def SingletonProfile (l : List ℕ) : Prop :=
  l = [0, 0, 0, 0, 0, 1] ∨ l = [0, 3, 3, 3, 3, 3]

instance (l : List ℕ) : Decidable (SingletonProfile l) := by unfold SingletonProfile; infer_instance

private def nineCheck (l : List ℕ) : Prop := l.sum % 2 = 1 →
    if SingletonProfile l then
      rank 9 0 l = 6976 ∧ rank 9 3 l = 6300
    else 8640 ≤ rank 9 3 l

private theorem nine_check (r : Fin 5 → Fin 4) : nineCheck (profile r) := by
  apply sorted_test nineCheck r
  unfold nineCheck
  decide +kernel

/-- Equality occurs precisely for the singleton shapes. All other
compatible characters have at least 8640 free strings. -/
theorem nine_counts {x : Slots 9} {r : Fin 5 → Fin 4}
    (h : phase (normalized r) = extended B x ψ) :
    if SingletonProfile (profile r) then
      (sector B x ψ).card = 6976 ∧ (freeSector B x ψ).card = 6300
    else 8640 ≤ (freeSector B x ψ).card := by
  obtain ⟨hp, hs, hf⟩ := profile_counts h
  rw [hs, hf]
  exact nine_check r hp

private def eightCheck (l : List ℕ) : Prop := l.sum % 2 = 0 →
    if l = [0, 0, 0, 2, 2, 2] then rank 8 0 l = 0
    else if l = [0, 0, 0, 0, 0, 0] then
      rank 8 0 l = 1056 ∧ rank 8 3 l = 0
    else 1120 ≤ rank 8 3 l

private theorem eight_check (r : Fin 5 → Fin 4) : eightCheck (profile r) := by
  apply sorted_test eightCheck r
  unfold eightCheck
  decide +kernel

/-- At eight slots there is a missing shape and a different shape
with only nonfree strings. Every other compatible sector has a free orbit. -/
theorem eight_counts {x : Slots 8} {r : Fin 5 → Fin 4}
    (h : phase (normalized r) = extended B x ψ) :
    if profile r = [0, 0, 0, 2, 2, 2] then (sector B x ψ).card = 0
    else if profile r = [0, 0, 0, 0, 0, 0] then
      (sector B x ψ).card = 1056 ∧ (freeSector B x ψ).card = 0
    else 1120 ≤ (freeSector B x ψ).card := by
  obtain ⟨hp, hs, hf⟩ := profile_counts h
  rw [hs, hf]
  exact eight_check r hp

end TDCSG.Physics.ActionReadout.Square.Census

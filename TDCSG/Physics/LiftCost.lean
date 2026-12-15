/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.LiftCostOverlap

/-!
# Cost spectrum of the 3840 spin actions on the shared square

The multiplicities count distinct physical lifts over the registered sites.
Either cost counts shortest words, with one unit per signed block or per
individual forward or backward turn.
-/

@[expose] public section

open TDCSG.Physics.SpinMask

namespace TDCSG.Physics.SharedClock.LiftCost

/-- The physical even masks relative to any reference word are in bijection
with the 32 signed targets for its positional triple. -/
noncomputable def encode (w : Word) : {S : Finset Site // Even S.card} ≃ Code :=
  Equiv.ofBijective (fun S ↦ shift (code w) (mask S.val)) (by
    constructor
    · rintro ⟨S, hs⟩ ⟨T, ht⟩ h
      have hr := run_injective w
      obtain ⟨u, _, _, hu⟩ := (optimal false (run w 0) (run w 1) (run w 2)
        ⟨hr.ne (by decide), hr.ne (by decide), hr.ne (by decide)⟩ (shift (code w) (mask S))).1
      have hS : RelativeSpin u w S := relative_iff.mpr ⟨hs, hu⟩
      have hT : RelativeSpin u w T := relative_iff.mpr ⟨ht, hu.1, hu.2.1, hu.2.2.1,
        hu.2.2.2.trans h⟩
      exact Subtype.ext ((relativeSpin_existsUnique hS.run_eq).unique ⟨hs, hS⟩ ⟨ht, hT⟩)
    · intro m
      obtain ⟨S, hs, h⟩ := exists_mask w m
      exact ⟨⟨S, hs⟩, h⟩)

/-- Any reference word gives the same cost distribution on its even relative masks. -/
theorem relative_multiplicity (t : Bool) (w : Word) (n : ℕ) :
    multiplicity t (run w 0) (run w 1) (run w 2) n =
      Nat.card {S : {S : Finset Site // Even S.card} //
        Optimal n (fun u ↦ Admissible t u ∧ RelativeSpin u w S.val)} := by
  have h := run_injective w
  rw [multiplicity_eq _ _ _ _ ⟨h.ne (by decide), h.ne (by decide), h.ne (by decide)⟩]
  symm
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (encode w) fun S ↦ ?_
  simp only [relative_iff, S.property, true_and]
  rfl

/-- Counts over all distinct triples at each length from zero to fourteen. -/
def spectrum (t : Bool) : List ℕ := (List.range 15).map fun n ↦
  (triples.map fun (x, y, z) ↦ multiplicity t x y z n).sum

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
-- Sum the exact lengths of all 120 rows into the fifteen block-count bins.
theorem blocks_spectrum : spectrum false =
    [1, 10, 37, 76, 164, 344, 688, 1096, 956, 328, 112, 24, 4, 0, 0] := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
-- Also certify the histogram when the only exponents allowed are ±1.
theorem turns_spectrum : spectrum true =
    [1, 4, 11, 30, 74, 148, 318, 622, 1000, 1044, 438, 116, 29, 4, 1] := by decide +kernel

end TDCSG.Physics.SharedClock.LiftCost

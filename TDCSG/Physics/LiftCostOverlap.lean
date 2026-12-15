/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.LiftCostFamilies

/-!
# Why a shortest fibre can contain 24 lifts

In every such case two shortest words give distinct affine parity tests on
the sign code. The tests use the first bay and two adjacent main sites.
Their common part contains eight lifts.
-/

@[expose] public section

open TDCSG.Physics.SpinMask

namespace TDCSG.Physics.SharedClock.LiftCost

/-- Ordered triples with exactly 24 lifts at the positional minimum. -/
def crossing : Fin 6 → Site × Site × Site :=
  ![(5, 3, 4), (2, 4, 0), (3, 5, 1), (2, 5, 0), (4, 3, 5), (4, 2, 5)]

/-- Two geodesics at each crossing. -/
def side (j : Fin 6) (b : Bool) : Word :=
  readWord (if b then ![
    [3, 4, 3, 4, 3, 4], [1, 4, 1, 4, 1, 4], [2, 4, 1, 4, 1, 4, 2],
    [3, 4, 1, 4, 1, 4, 2], [2, 4, 1, 4, 1, 4, 3], [3, 4, 1, 4, 1, 4, 3]] j
  else ![
    [4, 1, 4, 1, 4, 1], [4, 3, 4, 3, 4, 3], [1, 4, 3, 4, 3, 4, 1],
    [2, 4, 3, 4, 3, 4, 1], [1, 4, 3, 4, 3, 4, 2], [2, 4, 3, 4, 3, 4, 2]] j)

/-- Each three-site parity equation uses this adjacent pair and site 4. -/
def adjacent (j : Fin 6) (b : Bool) : Site × Site :=
  if b then ![(1, 2), (1, 2), (3, 0), (3, 0), (0, 1), (0, 1)] j
  else ![(2, 3), (0, 1), (2, 3), (2, 3), (3, 0), (3, 0)] j

def parity (p : Site × Site) (m : Code) : Bool :=
  m.val.testBit p.1.val ^^ m.val.testBit p.2.val ^^ m.val.testBit 4

/-- The affine parity class through a specified geodesic. -/
def accepts (j : Fin 6) (b : Bool) (m : Code) : Bool :=
  parity (adjacent j b) m == parity (adjacent j b) (code (side j b))

theorem crossing_iff (x y z : Site) (h : x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    multiplicity false x y z (cost x y z) = 24 ↔ ∃ j, crossing j = (x, y, z) := by
  revert x y z h
  decide +kernel

theorem side_shortest (j : Fin 6) (b : Bool) :
    Shortest (crossing j).1 (crossing j).2.1 (crossing j).2.2 (side j b) := by
  unfold Shortest
  revert j b
  decide +kernel

private theorem compatible_test (w : Word) (c : V) :
    Compatible w c ↔ (edges w).all (fun e ↦ c e.1 + c e.2 == ∑ i, c i) = true := by
  simp [Compatible]

private theorem side_color (j : Fin 6) (b : Bool) (S : Finset Site) (he : Even S.card) :
    (∀ c : V, Compatible (side j b) c → ∑ i ∈ S, c i = 0) ↔
      accepts j b (shift (code (side j b)) (mask S)) = true := by
  simp only [compatible_test]
  rw [Nat.even_iff] at he
  revert j b S he
  decide +kernel

/-- All edits of this particular geodesic give precisely its affine hyperplane. -/
theorem side_iff (j : Fin 6) (b : Bool) (m : Code) :
    (∃ u, Edited u (side j b) ∧ code u = m) ↔ accepts j b m = true := by
  rw [edited_code_iff]
  constructor
  · rintro ⟨S, he, rfl, hc⟩
    exact (side_color j b S he).mp hc
  obtain ⟨S, he, rfl⟩ := exists_mask (side j b) m
  exact fun h ↦ ⟨_, he, rfl, (side_color j b S he).mpr h⟩

/-- The two hyperplanes each contain sixteen lifts and intersect in eight. -/
theorem overlap (j : Fin 6) :
    (List.finRange 32).countP (accepts j false) = 16 ∧
    (List.finRange 32).countP (accepts j true) = 16 ∧
    (List.finRange 32).countP (fun m ↦ accepts j false m && accepts j true m) = 8 := by
  revert j
  decide +kernel

/-- The union is exhaustive. An arbitrary shortest lift can be reproduced by
full turns in one of the two geodesics. -/
theorem crossing_optimal (j : Fin 6) (m : Code) :
    Optimal (cost (crossing j).1 (crossing j).2.1 (crossing j).2.2)
        (Target (crossing j).1 (crossing j).2.1 (crossing j).2.2 m) ↔
      ∃ b, ∃ u, Edited u (side j b) ∧ code u = m := by
  have h : (crossing j).1 ≠ (crossing j).2.1 ∧ (crossing j).1 ≠ (crossing j).2.2 ∧
      (crossing j).2.1 ≠ (crossing j).2.2 := by revert j; decide +kernel
  simp only [blocks_iff _ _ _ h, side_iff]
  clear h
  revert j m
  decide +kernel

end TDCSG.Physics.SharedClock.LiftCost

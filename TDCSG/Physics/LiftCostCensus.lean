/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.LiftCostOptimal

/-!
# Lift costs over all 120 positional permutations

The first three sites select a permutation and the five sign bits select a
lift. Exact counts use both coordinates of the physical spin fibres.
-/

@[expose] public section

open TDCSG.Physics.SpinMask

namespace TDCSG.Physics.SharedClock.LiftCost

/-- The optimal cost of any signed target is unique. -/
theorem optimal_iff (t : Bool) (x y z : Site) (h : x ≠ y ∧ x ≠ z ∧ y ≠ z)
    (m : Code) (n : ℕ) :
    Optimal n (fun w ↦ Admissible t w ∧ Target x y z m w) ↔ distance t x y z m = n := by
  have hd := optimal t x y z h m
  constructor
  · rintro ⟨⟨w, rfl, hw⟩, hl⟩
    obtain ⟨u, hu, ha⟩ := hd.1
    exact le_antisymm (hd.2 _ hw) ((hl _ ha).trans_eq hu)
  rintro rfl
  exact hd

theorem blocks_iff (x y z : Site) (h : x ≠ y ∧ x ≠ z ∧ y ≠ z) (m : Code) (n : ℕ) :
    Optimal n (Target x y z m) ↔ distance false x y z m = n := by
  simpa [Admissible, Allowed] using optimal_iff false x y z h m n

/-- Number of lifts whose exact cost is `n`. -/
def multiplicity (t : Bool) (x y z : Site) (n : ℕ) : ℕ :=
  (List.finRange 32).countP (fun m ↦ distance t x y z m == n)

theorem multiplicity_eq (t : Bool) (x y z : Site) (h : x ≠ y ∧ x ≠ z ∧ y ≠ z) (n : ℕ) :
    multiplicity t x y z n =
      Nat.card {m : Code // Optimal n (fun w ↦ Admissible t w ∧ Target x y z m w)} := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun m ↦ optimal_iff t x y z h m n)),
    Nat.card_eq_fintype_card, Fintype.card_subtype, multiplicity, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange 32).filter _),
    List.toFinset_filter, List.toFinset_finRange]
  simp

/-- A positional test. For length seven ask if a right half-turn lowers distance. -/
def rich (x y z : Site) : Bool :=
  8 ≤ cost x y z || (cost x y z == 7 && cost (step 4 x) (step 4 y) (step 4 z) == 6)

/-- Number of distinct positional moves lowering distance. -/
def choices (x y z : Site) : ℕ := (List.finRange 5).countP fun j ↦
  cost (step j x) (step j y) (step j z) + 1 == cost x y z

/-- All lifts have the positional optimum exactly in the cases selected by `rich`. -/
theorem all_optimal_iff (x y z : Site) (h : x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    (∀ m, Optimal (cost x y z) (Target x y z m)) ↔ rich x y z = true := by
  simp only [blocks_iff _ _ _ h]
  revert x y z h
  decide +kernel

/-- At seven, distinguish 32, 24 and 16 shortest lifts by the positional neighbors alone.
Every remaining lift costs exactly eight blocks. -/
theorem seven (x y z : Site) (h : cost x y z = 7) :
    multiplicity false x y z 7 =
      (if rich x y z then 32 else if choices x y z = 2 then 24 else 16) ∧
    multiplicity false x y z 7 + multiplicity false x y z 8 = 32 ∧
    ∀ m, distance false x y z m = 7 ∨ distance false x y z m = 8 := by
  revert x y z h
  decide +kernel

/-- The sharpest separation of costs occurs over the identity and the left half-turn. -/
theorem farthest (x y z : Site) (h : x ≠ y ∧ x ≠ z ∧ y ≠ z) (m : Code) :
    (distance false x y z m = 12 ↔
      (x = 0 ∧ y = 1 ∧ z = 2 ∧ (m = 16 ∨ m = 31)) ∨
      (x = 2 ∧ y = 3 ∧ z = 0 ∧ (m = 22 ∨ m = 25))) ∧
    (distance true x y z m = 14 ↔ x = 0 ∧ y = 1 ∧ z = 2 ∧ m = 16) := by
  revert x y z h m
  decide +kernel

/-- Negating exactly the two bays while fixing all positions has maximal
cost in each metric. -/
theorem bays :
    Optimal 12 (fun w ↦ RelativeSpin w [] {4, 5}) ∧
    Optimal 14 (fun w ↦ Admissible true w ∧ RelativeSpin w [] {4, 5}) := by
  have he : Even ({4, 5} : Finset Site).card := by decide
  have h₀ := (relative_optimal false [] {4, 5}).mpr he
  have h₁ := (relative_optimal true [] {4, 5}).mpr he
  have h (t : Bool) : distance t (run [] 0) (run [] 1) (run [] 2)
      (shift (code []) (mask {4, 5})) = if t then 14 else 12 := by cases t <;> decide +kernel
  rw [h] at h₀ h₁
  exact ⟨by simpa [Admissible, Allowed] using h₀, h₁⟩

/-- Ordered triples without repetition, the index set of positional actions. -/
def triples : List (Site × Site × Site) :=
  (List.finRange 6).flatMap fun x ↦ (List.finRange 6).flatMap fun y ↦
    (List.finRange 6).filterMap fun z ↦ if x ≠ y ∧ x ≠ z ∧ y ≠ z then some (x, y, z) else none

theorem triples_spec : triples.Nodup ∧ triples.length = 120 ∧
    ∀ x y z, (x, y, z) ∈ triples ↔ x ≠ y ∧ x ≠ z ∧ y ≠ z := by decide +kernel

/-- Counts of positional permutations by positional distance and size of the shortest fibre. -/
def countRows (n k : ℕ) : ℕ :=
  triples.countP fun (x, y, z) ↦ cost x y z == n && multiplicity false x y z n == k

/-- The split over the 24 permutations at seven, and the total number of
permutations with every lift at the positional minimum. -/
theorem census :
    countRows 7 16 = 14 ∧ countRows 7 24 = 4 ∧ countRows 7 32 = 6 ∧
    (triples.countP fun (x, y, z) ↦ rich x y z) = 24 := by decide +kernel

/-- Cost distribution of the particular shared swap, in individual turns. -/
theorem swap_turns :
    multiplicity true 1 0 3 10 = 24 ∧ multiplicity true 1 0 3 12 = 8 := by decide +kernel

end TDCSG.Physics.SharedClock.LiftCost

/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.LiftSpan

open TDCSG.Physics.SpinMask TDCSG.Physics.LiftSpan TDCSG.Physics.LiftSpan.Square

#print axioms edited_iff
#print axioms coloring_iff
#print axioms spans_iff
#print axioms eval_position
#print axioms shortest_iff
#print axioms seven
#print axioms six
#print axioms route_eq
#print axioms route_iff
#print axioms sizes
#print axioms cover_iff
#print axioms optimal
#print axioms no_single
#print axioms control_spans
#print axioms eight
#print axioms eight_iff
#print axioms letter_iff

-- Only the middle route admits this pair. It is missed at the shortest turn cost.
example (j : Fin 3) :
    (∃ u, Edited 4 4 u (route j) ∧ register.relativeSign u (route 0) {0, 2}) ↔ j = 1 := by
  rw [route_iff]
  revert j
  decide +kernel

example : ¬ ∃ u, Letters u ∧ run u = cycle ∧ u.length = 8 ∧
    register.relativeSign u (route 0) {0, 2} := by
  rw [letter_iff]
  decide +kernel

example : ∃ u, Letters u ∧ run u = cycle ∧ u.length = 8 ∧
    register.relativeSign u (route 0) {1, 4, 5, 6} := by
  rw [letter_iff]
  exact .inr (.inl rfl)

-- The positional test covers arbitrary signed exponents on the actual disk sites.
example (w : Word) (h : ∀ i, (eval 4 4 2 w).1 (site i) = site (cycle i)) :
    7 ≤ w.length ∧ (w.length = 7 → ¬ Spans register w) := by
  have hp : run w = cycle := funext fun i ↦
    site_injective ((eval_position w i).symm.trans (h i))
  exact ⟨seven w hp, no_single w hp⟩

-- Independent breadth-first experiment on the seven-labelled permutation action.
-- A spin sign is recorded on the step closing each positive single-disk cycle.
namespace CheckSpan

/-- The specified fibres have unrestricted signs. All seven positions remain fixed as targets. -/
def Free (D : Finset Site) : Prop :=
  ∀ S : Finset Site, ∃ T, (∃ u, Edited 4 4 u (route 0) ∧ register.relativeSign u (route 0) T) ∧
    ∀ i ∉ D, (i ∈ T ↔ i ∈ S)

example : Free {0, 3} ∧ ¬ Free {2, 3} := by
  simp only [Free, route_iff]
  decide +kernel

abbrev Row := List ℕ

def mask (p : Row) (check : ℕ → Bool) : ℕ :=
  p.zipIdx.foldl (fun n (x, i) ↦ if check x then n + 2 ^ i else n) 0

structure Move where
  image : Row
  active : ℕ → Bool
  wrap : ℕ → Bool

def moves (support : Row) : List Move :=
  [1, 2, 3].map fun k ↦
    ⟨(List.range 7).map fun i ↦ if i ∈ support then support[(support.idxOf i + k) % 4]! else i,
      (· ∈ support), fun i ↦ decide (i ∈ support ∧ 4 ≤ support.idxOf i + k)⟩

structure Family where
  base : ℕ
  cols : List ℕ

def Family.images (f : Family) : List ℕ :=
  f.cols.foldl (fun xs v ↦
    if xs.contains (f.base ^^^ v) then xs else xs ++ xs.map (· ^^^ v)) [f.base]

def census : IO Unit := do
  let start := List.range 7
  let gens := moves [0, 1, 2, 3] ++ moves [0, 4, 5, 6]
  let mut seen := (∅ : Std.HashSet Row).insert start
  let mut front := (∅ : Std.HashMap Row (List Family)).insert start [⟨0, []⟩]
  IO.println "Blocks, new permutations, one spanning word, union only"
  for d in [1:15] do
    let mut next : Std.HashMap Row (List Family) := ∅
    for (x, fs) in front do
      for g in gens do
        let y := x.map fun i ↦ g.image[i]!
        if seen.contains y then continue
        let u := mask x g.active
        let v := mask x g.wrap
        let more := fs.map (fun f ↦ (⟨v ^^^ f.base, u :: f.cols⟩ : Family))
        next := next.insert y (more ++ next.getD y [])
    if next.isEmpty then break
    let mut single := 0
    let mut joint := 0
    for (x, fs) in next do
      seen := seen.insert x
      let families := fs.map Family.images
      let total := (Std.HashSet.ofList families.flatten).size
      if families.any (·.length == 64) then single := single + 1
      else if total == 64 then joint := joint + 1
      if x == [5, 1, 2, 3, 4, 6, 0] then
        unless d = 7 ∧ total = 64 ∧ families.map List.length = [32, 32, 32] do
          throw <| IO.userError "Three-cycle coverage mismatch"
      if x == [3, 4, 5, 6, 1, 0, 2] then
        unless d = 6 ∧ families.map List.length = [64] do
          throw <| IO.userError "Control coverage mismatch"
    IO.println (d, next.size, single, joint)
    front := next
  unless seen.size = 5040 do throw <| IO.userError "Incomplete search"

#eval census

end CheckSpan

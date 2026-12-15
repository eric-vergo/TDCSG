/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls.ActiveTrap

/-! Selective idling is necessary. Inspect the simultaneous component and the 62-letter word. -/

open TDCSG TDCSG.Continuation TDCSG.Five TDCSG.Walls.PinGerm TDCSG.Walls.ActiveTrap

namespace TDCSG.Walls.ActiveTrap

private def Selective (r : ℝ) (w : List Letter) (x : Fin 3 → ℂ) : Prop :=
  ∃ u l v, w = u ++ l :: v ∧ ∃ i j,
    l.perm 5 r (applyWord 5 r u (x i)) ≠ applyWord 5 r u (x i) ∧
      r < dist (applyWord 5 r u (x j)) l.center

-- A turn that fails any test can be deleted if it fixes every site.
private theorem erase_idle {r : ℝ} (hr : 0 ≤ r) {w : List Letter} {x : Fin 3 → ℂ}
    (h : ¬ Selective r w x) :
    ∃ v : List Letter, ∀ i, wordCost 5 v (x i) ≤ r ∧
      applyWord 5 r v (x i) = applyWord 5 r w (x i) := by
  induction w generalizing x with
  | nil => exact ⟨[], fun _ ↦ ⟨hr, rfl⟩⟩
  | cons l w ih =>
    have ht : ¬ Selective r w (fun i ↦ l.perm 5 r (x i)) := by
      rintro ⟨u, k, v, rfl, i, j, hi, hj⟩
      exact h ⟨l :: u, k, v, rfl, i, j, hi, hj⟩
    obtain ⟨v, hv⟩ := ih ht
    by_cases ha : ∀ i, dist (x i) l.center ≤ r
    · refine ⟨l :: v, fun i ↦ ?_⟩
      obtain ⟨hc, he⟩ := hv i
      rw [wordCost_cons, ← Letter.perm_apply_of_mem (Metric.mem_closedBall.mpr (ha i))]
      exact ⟨max_le (ha i) hc, he⟩
    · push Not at ha
      obtain ⟨j, hj⟩ := ha
      refine ⟨v, fun i ↦ ?_⟩
      have he : l.perm 5 r (x i) = x i := by
        by_contra hi
        exact h ⟨[], l, w, rfl, i, j, hi, hj⟩
      rw [applyWord, he]
      simpa only [he] using hv i

/-- Every physical solution changes at least one point on a turn that leaves another
point strictly outside the active disk. Indices refer to the original ordered sources. -/
theorem selective_idle {r : ℝ} {w : List Letter} (hr : 0 ≤ r) (hr' : r < 5 / 2)
    (hw : ∀ i, Moves r w i) :
    ∃ u l v, w = u ++ l :: v ∧ ∃ i j,
      l.perm 5 r (applyWord 5 r u (site (source i))) ≠ applyWord 5 r u (site (source i)) ∧
        r < dist (applyWord 5 r u (site (source j))) l.center := by
  by_contra h
  obtain ⟨v, hv⟩ := erase_idle (x := fun i ↦ site (source i)) (w := w) hr h
  exact not_jointly_active hr' ⟨v, fun i ↦ ⟨(hv i).1, (hv i).2.trans (hw i)⟩⟩

end TDCSG.Walls.ActiveTrap

private abbrev Triple := List Cyc

private def initial : Triple := [0, 1, 2].map fun i ↦ targetPoint (source i)

private def pentagon (l : Letter) (x : Triple) : List Triple :=
  (List.range 5).map fun n ↦ (List.map (targetMove l))^[n] x

private def cycleCheck (l k : Letter) (xs : List Triple) : Bool :=
  (xs.zip (xs.rotate 1)).all fun (x, y) ↦
    x.all (targetActive l) && x.map (targetMove l) == y &&
      y.all (targetActive k) && y.map (targetMove k) == x

-- Check the five pentagons as a graph, including both directions and all blocked turns.
private def checkGraph : Bool := Id.run do
  let right := pentagon .b initial
  unless cycleCheck .b .bInv right do return false
  let mut triples := right
  for (x, i) in right.zipIdx do
    if i == 2 then
      unless x.any (targetFar .a) && x.any (targetFar .aInv) do return false
    else
      let left := pentagon .a x
      unless cycleCheck .a .aInv left do return false
      unless left.tail.all (fun y ↦ y.any (targetFar .b) && y.any (targetFar .bInv)) do
        return false
      triples := triples ++ left.tail
  return triples.eraseDups.length == 21 &&
    triples.all (fun x ↦ x.head?.any (fun p ↦ targetSeparated p (targetPoint (destination 0))))

private def idlePositions (i : Fin 3) : Option (List Nat) := do
  let mut q := targetPoint (source i)
  let mut skipped := []
  for (l, j) in commonWord.zipIdx do
    if targetActive l q then q := targetMove l q
    else
      guard (targetFar l q)
      skipped := (j + 1) :: skipped
  guard (q == targetPoint (destination i))
  return skipped.reverse

def main (args : List String) : IO Unit := do
  unless args == [] || args == ["--check"] do
    throw <| IO.userError "Usage: ActiveTrap.lean [--check]"
  unless checkGraph do throw <| IO.userError "Unexpected simultaneous component"
  let indices : List (Fin 3) := [0, 1, 2]
  let some idle := indices.mapM idlePositions | throw <| IO.userError "Piecewise replay failed"
  unless idle == [[3, 10, 38, 40], [5, 6, 8, 10, 34, 41], [7, 9, 36, 37, 39, 41]] do
    throw <| IO.userError "Unexpected idle positions"
  for i in indices do
    for j in indices do
      if i == j then continue
      unless targetTrace (pairWord j) (targetPoint (source i)) ==
          some (targetPoint (destination i)) do
        throw <| IO.userError "Active replay failed"
  IO.println "21 ordered triples on one right pentagon and four left pentagons."
  IO.println s!"Pair lengths {indices.map (fun j ↦ (pairWord j).length)}."
  IO.println s!"Common word length {commonWord.length}. Idle positions (one-based) {idle}."

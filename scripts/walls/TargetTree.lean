/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Walls.TargetTreeData

/-! Generate and replay the fivefold annulus tree. Use `--data` to print the certificate rows. -/

open TDCSG TDCSG.Five TDCSG.Five.GoldenTransfer TDCSG.CriticalRadius TDCSG.Walls.PinGerm
open TDCSG.Physics.HiddenLocation.Crop (origin lexLt)

private def symbol : Letter → Char
  | .a => 'a'
  | .aInv => 'A'
  | .b => 'b'
  | .bInv => 'B'

private def inverse : Letter → Letter
  | .a => .aInv
  | .aInv => .a
  | .b => .bInv
  | .bInv => .b

private def reversePath (word : List Letter) : List Letter := word.reverse.map inverse

private structure SearchResult where
  links : Array TargetLink
  states : Nat
  depth : Nat

private def search (crop : Array Cyc) : SearchResult := Id.run do
  -- Start one front at the origin and one at each target.
  let roots := #[origin] ++ crop.map targetPoint
  let mut layer := roots
  let mut seen : Std.HashMap Cyc (Nat × List Letter) := {}
  for q in roots, i in [:roots.size] do
    seen := seen.insert q (i, [])
  let mut components := Array.range roots.size
  let mut adj : Array (List (Nat × List Letter)) := Array.replicate roots.size []
  let mut edges := 0
  let mut depth := 0
  for i in [:6] do
    depth := i + 1
    let mut next := #[]
    for q in layer do
      let some (j, path) := seen[q]? | continue
      for l in [Letter.aInv, .a, .bInv, .b] do
        unless targetActive l q do continue
        let w := targetMove l q
        match seen[w]? with
        | none =>
          seen := seen.insert w (j, l :: path)
          next := next.push w
        | some (k, other) =>
          let a := components[j]!
          let b := components[k]!
          if a != b then
            -- Join the two breadth-first predecessor paths through this crossing.
            let word := path.reverse ++ l :: other.map inverse
            adj := adj.modify j ((k, word) :: ·)
            adj := adj.modify k ((j, reversePath word) :: ·)
            components := components.map (fun c ↦ if c == b then a else c)
            edges := edges + 1
    layer := next
    if edges == crop.size then break
  -- Orient the edges away from zero and encode parents in replay order.
  let mut queue := #[(0, 0)]
  let mut visited := (Array.replicate roots.size false).set! 0 true
  let mut links := #[]
  for i in [:roots.size] do
    let some (j, parent) := queue[i]? | break
    for (k, word) in adj[j]! do
      unless visited[k]! do
        visited := visited.set! k true
        let some q := crop[k - 1]? | continue
        links := links.push ⟨links.size - parent, q, String.ofList (word.map symbol)⟩
        queue := queue.push (k, links.size)
  return ⟨links, seen.size, depth⟩

private def row (link : TargetLink) : String :=
  let q := link.target
  s!"    ⟨{link.parent}, ⟨{q.c0}, {q.c1}, {q.c2}, {q.c3}⟩, {repr link.word}⟩"

def main (args : List String) : IO Unit := do
  let crop := (targetCrop 22).filter (fun q ↦ !inDisk 13 origin q)
  let result := search crop
  let links := result.links.toList
  unless (result.links.map TargetLink.target).qsort lexLt == crop do
    throw <| IO.userError "The generated targets differ from the annular crop"
  unless checkTargetLinks [origin] links do
    throw <| IO.userError "The generated target paths fail replay"
  match args with
  | ["--data"] => IO.println (String.intercalate ",\n" (links.map row))
  | ["--check"] | [] =>
    unless links == annulusTargetLinks do
      throw <| IO.userError "The generated tree differs from the stored certificate"
    unless links.all (fun link ↦ link.word.toList.all (fun c ↦ c ∈ ['a', 'A', 'b', 'B'])) do
      throw <| IO.userError "A target path uses an unknown signed letter"
    let lengths := result.links.map (fun link ↦ link.word.length)
    let total := lengths.foldl (· + ·) 0
    let longest := lengths.foldl max 0
    unless links.length == 312 && total == 1694 && longest == 12 do
      throw <| IO.userError "The certificate length counts differ"
    IO.println <| s!"{result.links.size} links, {total} letters, longest link {longest}, " ++
      s!"{result.states} states, depth {result.depth}"
  | _ => throw <| IO.userError "Usage: TargetTree.lean [--check | --data]"

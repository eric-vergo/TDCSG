/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls.TargetTree
import TDCSG.Walls.ActiveTrapReplay

/-! Signed words for prescribed translations on the fivefold annulus at the pin radius. -/

open TDCSG TDCSG.Five TDCSG.Five.Cyc TDCSG.Five.GoldenTransfer TDCSG.CriticalRadius
open TDCSG.Walls.PinGerm
open TDCSG.Physics.HiddenLocation.Crop (origin lexLt)

namespace TargetEdges

/-- The positive chart displacement in direction `k`. -/
def shift (k : Nat) : Cyc := (Cyc.mulZeta^[k]) ((2 : Int) • right)

private def starts (k : Nat) : Array Cyc :=
  let u := shift k
  (annulusTargets.toArray.filter fun q ↦ annulusTargets.contains (q + u)).qsort lexLt

-- Detect both incident rhombs, allowing the other two corners outside the annulus.
private def twoSides (k : Nat) (q : Cyc) : Bool := Id.run do
  let mut counts := #[0, 0]
  for j in [:5] do
    if j == k then continue
    for e in [1, -1] do
      let r := q + (e : Int) • shift j
      if target r && target (r + shift k) then
        let side := if ((j + 5 - k) % 5 ≤ 2) == (e == 1) then 0 else 1
        counts := counts.modify side (· + 1)
  return counts == #[1, 1]

private def alphabet : List (Letter × Char × Char) :=
  [(.aInv, 'A', 'a'), (.a, 'a', 'A'), (.bInv, 'B', 'b'), (.b, 'b', 'B')]

/-- Replay an active word on one prescribed target pair. -/
def serves (k : Nat) (word : String) (q : Cyc) : Bool :=
  targetTrace (targetSpell word) (targetPoint q) == some (targetPoint (q + shift k))

-- Direct bidirectional search on tuples of sites. The backward front stores return paths.
private def common (qs : List Cyc) (cut : Nat) : Option String := Id.run do
  let s := qs.map targetPoint
  let t := qs.map (fun q ↦ targetPoint (q + shift 3))
  let mut layer := #[#[s], #[t]]
  let mut seen : Array (Std.HashMap (List Cyc) String) := #[{}, {}]
  seen := seen.modify 0 (·.insert s "")
  seen := seen.modify 1 (·.insert t "")
  for i in [:cut] do
    let d := i % 2
    let mut next := #[]
    for u in layer[d]! do
      let w := seen[d]!.getD u ""
      for (l, c, inv) in alphabet do
        unless u.all (targetActive l) do continue
        let v := u.map (targetMove l)
        if seen[d]!.contains v then continue
        let path := if d == 0 then w.push c else String.singleton inv ++ w
        if let some other := (seen[1 - d]!)[v]? then
          return some (if d == 0 then path ++ other else other ++ path)
        seen := seen.modify d (·.insert v path)
        next := next.push v
    layer := layer.set! d next
  return none

-- Run all individual searches together. At each site, low and high halves of a mask
-- record which starts and which destinations respectively can reach it.
private def depths (pairs : Array (Cyc × Cyc)) : Array Nat := Id.run do
  let n := pairs.size
  let mut ids : Std.HashMap Cyc Nat := {}
  let mut sites := #[]
  let mut prev : Array Nat := #[]
  for (s, t) in pairs, i in [:n] do
    for (q, bit) in [(s, i), (t, n + i)] do
      let p := targetPoint q
      unless ids.contains p do
        ids := ids.insert p sites.size
        sites := sites.push p
        prev := prev.push 0
      prev := prev.modify (ids.getD p 0) (· ||| (1 <<< bit))
  let mut adj : Array (List Nat) := #[]
  let mut cumulative := #[0]
  for _ in [:32] do
    -- Compute the neighbours of the newly reached sites only.
    for j in [adj.size:sites.size] do
      let p := sites[j]?.getD origin
      let mut links := []
      for (l, _, _) in alphabet do
        unless targetActive l p do continue
        let v := targetMove l p
        unless ids.contains v do
          ids := ids.insert v sites.size
          sites := sites.push v
        links := ids.getD v 0 :: links
      adj := adj.push links
    let mut curr := prev ++ Array.replicate (sites.size - prev.size) 0
    for js in adj, m in prev do
      for j in js do curr := curr.modify j (· ||| m)
    let mut odd := 0
    let mut even := 0
    for m in curr, j in [:curr.size] do
      odd := odd ||| (m &&& (prev[j]?.getD 0 >>> n))
      even := even ||| (m &&& (m >>> n))
    cumulative := (cumulative.push odd).push even
    if even == (1 <<< n) - 1 then break
    prev := curr
  return (Array.range n).map fun i ↦ cumulative.findIdx (·.testBit i)

-- Least coefficient mass after adding a common integer to all five coefficients.
private def mass (q : Cyc) : Nat :=
  let row := [q.c0, q.c1, q.c2, q.c3, 0]
  let mid := (row.mergeSort (· ≤ ·))[2]?.getD 0
  row.foldl (fun z x ↦ z + (x - mid).natAbs) 0

private def mask (qs : Array Cyc) (test : Cyc → Bool) : Nat :=
  qs.foldr (fun q m ↦ 2 * m + (test q).toNat) 0

private def bits (m : Nat) := (List.range (m.log2 + 1)).filter m.testBit

private abbrev Codes := List (Nat × String)

-- One witness per inclusion-maximal nonempty set of starts.
private def insertCode (ds : Codes) (m : Nat) (w : String) : Codes :=
  if m == 0 || ds.any (fun p ↦ p.1 &&& m == m) then ds
  else (m, w) :: ds.filter (fun p ↦ p.1 &&& m != p.1)

private def restrict (ds : Codes) (u : Nat) : Codes :=
  ds.foldl (fun acc p ↦ insertCode acc (p.1 &&& u) p.2) []

private def unionMask (ds : Codes) := ds.foldl (fun acc p ↦ acc ||| p.1) 0

-- State (j, b) acts on an unmagnified address x by ζ^j (x + b).
private def dictionaries (k : Nat) (qs : Array Cyc) : Array Codes := Id.run do
  let dest := targetPoint (shift k)
  let ps := qs.map fun q ↦ let x := targetPoint q; x - x.mulZeta
  let mut layer : Std.HashMap (Nat × Cyc) Codes := {}
  layer := layer.insert (0, origin) [((1 <<< qs.size) - 1, "")]
  let mut memo : Std.HashMap Cyc Nat := {}
  let mut best : Codes := []
  let mut out := #[]
  for i in [:47] do
    let mut next : Std.HashMap (Nat × Cyc) Codes := {}
    for ((j, b), ds) in layer do
      for (c, pos, neg) in [(left, 'A', 'a'), (right, 'B', 'b')] do
        let r := (Cyc.mulZetaInv^[j]) c
        let t := r - (b - b.mulZeta)
        unless memo.contains t do
          memo := memo.insert t (mask ps (memCheckAt 14753 (-9114) t))
        let m := memo.getD t 0
        if m == 0 then continue
        for (l, y, a) in [((j + 1) % 5, b + r.mulZetaInv, pos), ((j + 4) % 5, b - r, neg)] do
          let rem := 47 - (i + 1)
          if min l (5 - l) > rem || mass (dest - y) > rem then continue
          for (s, w) in ds do
            if s &&& m == 0 then continue
            let cs := next.getD (l, y) []
            next := next.insert (l, y) (insertCode cs (s &&& m) (w.push a))
    for (s, w) in next.getD (0, dest) [] do best := insertCode best s w
    out := out.push best
    layer := next
  return out

private def support (ds : Codes) (i : Nat) : Nat :=
  ds.foldr (fun p acc ↦ 2 * acc + (p.1.testBit i).toNat) 0

-- Each row lists the columns serving one start. Smaller nonempty rows dominate larger ones.
private def rows (ds : Codes) : List Nat := Id.run do
  let mut rs := []
  for i in bits (unionMask ds) do
    let r := support ds i
    if rs.any (fun b ↦ b &&& r == b) then continue
    rs := r :: rs.filter (fun b ↦ b &&& r != r)
  return rs.mergeSort (fun x y ↦ decide ((bits x).length ≤ (bits y).length))

-- Both recursions start with fuel equal to the row count. Each branch drops the head.
private def pack : Nat → List Nat → List Nat
  | 0, _ | _ + 1, [] => []
  | n + 1, x :: xs =>
    let rest := xs.filter (fun z ↦ z &&& x == 0)
    let yes := x :: pack n rest
    if rest.length == xs.length then yes else
      let no := pack n xs
      if yes.length ≥ no.length then yes else no

private def cover : Nat → List Nat → List Nat
  | 0, _ | _ + 1, [] => []
  | n + 1, x :: xs =>
    let choices := (bits x).map fun i ↦ i :: cover n (xs.filter (fun z ↦ !z.testBit i))
    choices.foldl (fun acc c ↦ if c.length < acc.length then c else acc) (choices.headD [])

private def stats (ds : Codes) :=
  let rs := rows ds
  let peak := ds.foldl (fun z p ↦ max z (bits p.1).length) 0
  (ds.length, peak, rs.length, (cover rs.length rs).length, (pack rs.length rs).length)

/-- Three chart starts with pairwise compatible words at budget 46. -/
def triangle : List Cyc := [⟨7, 10, 2, -6⟩, ⟨7, 8, -2, -8⟩, ⟨3, 2, -6, -8⟩]

/-- One signed turn with the closed disk test and the exterior fixed. -/
def step (l : Letter) (x : Cyc) : Cyc :=
  if targetActive l x then targetMove l x else x

/-- A common piecewise word for the three starts. -/
def idleWord := "ABAbabABAbabaababABAbabABAbaabAbABAbaBAbbABAbabABABB"

/-- Piecewise replay in direction three. -/
def reaches (w : String) (q : Cyc) : Bool :=
  (targetSpell w).foldl (fun x l ↦ step l x) (targetPoint q) == targetPoint (q + shift 3)

set_option maxRecDepth 4096 in
/-- Exact replay of the 52-letter word, allowing different letters to idle. -/
theorem piecewise_witness :
    idleWord.length = 52 ∧ triangle.all (reaches idleWord) := by
  decide +kernel

/-- A common all-active word for the same three starts. -/
def activeWord :=
  "bABAABAbabaababABAbabABABBABAbabABAbabaababbabaBABababbabaBABabaBABababABAbabABABBABAABAB" ++
  "BABababABAbabABAbabaababABAbabABABabaBABBABababbabaababABAbabABAbabaababABAbabaababbabaBABabaB"

set_option maxRecDepth 8192 in
/-- Exact replay of the 183-letter word, requiring each closed test to pass. -/
theorem active_witness :
    activeWord.length = 183 ∧ triangle.all (serves 3 activeWord) := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- The 52 signed turns serve all three starts in the physical piecewise system. -/
theorem piecewise_physical {r : ℝ} (hr : R ≤ r) (hr' : r < 5 / 2) :
    (targetSpell idleWord).length = 52 ∧
    ∀ q ∈ triangle, applyWord 5 r (targetSpell idleWord) (physical (targetPoint q)) =
      physical (targetPoint (q + shift 3)) := by
  have h : triangle.all (fun q ↦
      Walls.ActiveTrap.targetReplay (targetSpell idleWord) (targetPoint q) ==
        some (targetPoint (q + shift 3))) := by decide +kernel
  refine ⟨by decide +kernel, fun q hq ↦ Walls.ActiveTrap.targetReplay_sound hr hr' ?_⟩
  exact beq_iff_eq.mp (List.all_eq_true.mp h q hq)

set_option maxRecDepth 8192 in
/-- The 183 signed turns are simultaneously active and give the same physical endpoints. -/
theorem active_physical {r : ℝ} (hr : R ≤ r) :
    (targetSpell activeWord).length = 183 ∧ ∀ q ∈ triangle,
    Continuation.wordCost 5 (targetSpell activeWord) (physical (targetPoint q)) ≤ r ∧
    applyWord 5 r (targetSpell activeWord) (physical (targetPoint q)) =
      physical (targetPoint (q + shift 3)) := by
  refine ⟨by decide +kernel, fun q hq ↦ Walls.ActiveTrap.activeTrace_sound hr ?_⟩
  exact beq_iff_eq.mp (List.all_eq_true.mp active_witness.2 q hq)

private def idlePositions (q : Cyc) : Array Nat := Id.run do
  let mut x := targetPoint q
  let mut idle := #[]
  for l in targetSpell idleWord, i in [:idleWord.length] do
    if targetActive l x then
      x := targetMove l x
    else
      -- Independently require a squared distance of at least 25/4 on each idle turn.
      let y := x - x.mulZeta - center l
      let t := y.mul y.conj
      unless t.c1 == 0 && t.c3 == t.c2 && nonnegCheck (4 * t.c0 - 25) (-4 * t.c2) do
        return #[]
      idle := idle.push (i + 1)
  return idle

private def distances (dest : Cyc) : Std.HashMap Cyc Nat := Id.run do
  let mut dist : Std.HashMap Cyc Nat := {}
  dist := dist.insert dest 0
  let mut layer := #[dest]
  for i in [:52] do
    let mut next := #[]
    for x in layer do
      for (l, _, _) in alphabet do
        let y := step l x
        if dist.contains y then continue
        dist := dist.insert y (i + 1)
        next := next.push y
    layer := next
  return dist

private def piecewise (ds : List (Std.HashMap Cyc Nat)) (cut : Nat) : Option String := Id.run do
  let start := triangle.map targetPoint
  let goal := triangle.map (fun q ↦ targetPoint (q + shift 3))
  let mut seen : Std.HashSet (List Cyc) := {start}
  let mut layer := #[(start, "")]
  for i in [:cut] do
    let mut next := #[]
    for (xs, w) in layer do
      for (l, c, _) in alphabet do
        let ys := xs.map (step l)
        if seen.contains ys then continue
        if ys == goal then return some (w.push c)
        if (ys.zip ds).any (fun (y, d) ↦ d.getD y (cut + 1) + i + 1 > cut) then continue
        seen := seen.insert ys
        next := next.push (ys, w.push c)
    layer := next
  return none

private def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw <| IO.userError msg

private def coordinates (q : Cyc) := (q.c0, q.c1, q.c2, q.c3)

private def checkOptima (ds : Codes) (qs : Array Cyc) (dump : Bool) : IO Unit := do
  let rs := rows ds
  let cs := cover rs.length rs
  let ps := pack rs.length rs
  let chosen := (ds.zipIdx.filter (fun p ↦ cs.contains p.2)).map Prod.fst
  check (unionMask chosen == unionMask ds && cs.length == chosen.length) "Invalid cover"
  check (ps.Pairwise (fun x y ↦ x &&& y = 0) && ps.all (rs.contains ·)) "Invalid packing"
  if dump then
    let packed := ps.map fun r ↦ qs.find? fun q ↦ support ds (qs.idxOf q) == r
    IO.println s!"  cover {chosen.map Prod.snd}, packing {packed.map (·.map coordinates)}"
    for ((m, w), i) in ds.zipIdx do IO.println s!"  {i} {m} {w}"

private def fromBits (xs : List Nat) : Nat := xs.foldl (fun z i ↦ z ||| (1 <<< i)) 0

-- The two components left after removing nine isolated rows at k = 0.
private def gapRows := [[18, 19], [26, 27, 28], [19, 21, 23], [23, 25, 26, 27],
  [21, 23, 25, 26], [16, 17], [13, 14, 17], [3, 5, 6], [6, 9, 10, 13], [9, 10, 13, 14, 16]]

private def checkGaps (k : Nat) (ds : Codes) : IO Unit := do
  if k == 0 then
    let expected := ([1, 2, 7, 11, 12, 15, 20, 22, 24].map (fun i ↦ [i])) ++ gapRows
    check ((rows ds).mergeSort == (expected.map fromBits).mergeSort) "Changed gap at k=0"
  if k == 3 then
    let expected := ((List.range 7).map (fun i ↦ [i])) ++ [[7, 8], [7, 9], [8, 9]]
    check ((rows ds).mergeSort == (expected.map fromBits).mergeSort) "Changed gap at k=3"

-- Number the six restricted columns as BC, the three unrelated words, AB and AC.
private def triangleOrder (ds : Codes) : Codes :=
  let rank (p : Nat × String) := match mask triangle.toArray (serves 3 p.2) with
    | 6 => 0
    | 0 => 1
    | 3 => 2
    | 5 => 3
    | _ => 4
  ds.mergeSort (fun a b ↦ rank a < rank b || (rank a == rank b && a.1 ≤ b.1))

private def checkTriangle (ds : Codes) (qs : Array Cyc) : IO Unit := do
  let rs := triangle.map (fun q ↦ support ds (qs.idxOf q))
  check (rs == [48, 17, 33] && (rows ds).mergeSort == [2, 4, 8, 17, 33, 48])
    "The three pair supports differ"

private def checkWords (dump : Bool) : IO Unit := do
  let cases := [(triangle.take 2, 45), (triangle.eraseIdx 1, 45), (triangle.drop 1, 46),
    (triangle, 183)]
  for (qs, n) in cases do
    let some w := common qs n | throw <| IO.userError "No common active word"
    check (w.length == n && qs.all (serves 3 w)) "Common active length or replay mismatch"
    if dump then IO.println s!"  active {qs.map coordinates} {n} {w}"
  let ds := triangle.map fun q ↦ distances (targetPoint (q + shift 3))
  check (piecewise ds 51).isNone "Shorter piecewise word"
  let some w := piecewise ds 52 | throw <| IO.userError "No piecewise word"
  check (w.length == 52 && triangle.all (reaches w)) "Piecewise replay failed"
  let idle := triangle.map idlePositions
  check (idle == [#[30, 38], #[30, 38], #[28, 29, 31, 39]]) "Changed idle positions"
  IO.println s!"Active AB, AC, BC, ABC = 45, 45, 46, 183. Piecewise ABC = 52. Idles {idle}"

private def expectedHist : Array (List (Nat × Nat)) := #[
  [(45, 65), (46, 28), (47, 14), (48, 4)],
  [(45, 22), (46, 17), (47, 32), (48, 19), (49, 15), (50, 1), (52, 1)],
  [(45, 14), (47, 72), (48, 10), (50, 11), (51, 2)],
  [(45, 23), (46, 15), (47, 33), (48, 21), (49, 14), (50, 1), (55, 1), (63, 1)],
  [(45, 63), (46, 28), (47, 9), (48, 6), (58, 1)]]

-- Maximal columns, largest column, minimal rows, cover and packing.
private abbrev Counts := Nat × Nat × Nat × Nat × Nat

private def full : Array (Array Counts) := #[
  #[(17, 17, 10, 8, 8), (29, 17, 19, 14, 13), (40, 17, 25, 18, 18)],
  #[(5, 12, 5, 5, 5), (10, 12, 9, 9, 9), (21, 12, 16, 16, 16)],
  #[(4, 7, 3, 3, 3), (4, 7, 3, 3, 3), (35, 13, 18, 18, 18)],
  #[(5, 11, 5, 5, 5), (10, 11, 10, 9, 8), (25, 11, 20, 19, 19)],
  #[(17, 16, 11, 7, 7), (28, 16, 19, 14, 14), (33, 16, 23, 16, 16)]]

private def fixed : Array Counts := #[
  (19, 17, 12, 8, 8), (5, 12, 5, 5, 5), (4, 7, 3, 3, 3), (6, 11, 6, 5, 4), (20, 16, 12, 7, 7)]

private def checkDirection (k : Nat) (qs : Array Cyc) (ds : Array Nat) (dump : Bool) :
    IO Unit := do
  check (qs.all (twoSides k)) s!"Rhomb completions failed at {k}"
  let hist := ds.toList.eraseDups.mergeSort.map fun d ↦ (d, (ds.filter (· == d)).size)
  check (hist == expectedHist[k]!) s!"Changed depths at {k}"
  IO.println s!"k={k} pairs={qs.size} distances={hist}"
  let tables := dictionaries k qs
  check ((tables.extract 0 44).all List.isEmpty) "Unexpected path through length 44"
  let old := unionMask tables[44]!
  for cut in [45:48] do
    let all := tables[cut - 1]!.mergeSort (fun a b ↦ decide (a.1 ≤ b.1))
    let u := unionMask all
    let expected := fromBits ((List.range ds.size).filter fun i ↦ ds[i]! ≤ cut)
    check (u == expected) "The individual and shared searches disagree"
    for (m, w) in all do
      check (w.length ≤ cut && w.toList.all (fun c ↦ c ∈ ['a', 'A', 'b', 'B']) &&
        mask qs (serves k w) == m) "An active column failed direct replay"
    if cut == 46 then checkGaps k all
    let first := restrict all old
    let first := if k == 3 && cut > 45 then triangleOrder first else first
    if k == 3 && cut > 45 then checkTriangle first qs
    let a := stats all
    let b := stats first
    check (a == (full[k]!)[cut - 45]! && b == (if cut == 45 then a else fixed[k]!))
      s!"Changed incidence counts at k={k}, budget {cut}"
    IO.println s!"  {cut} feasible={(bits u).length} full={repr a} fixed={repr b}"
    if dump then IO.println "  full"
    checkOptima all qs dump
    if dump then IO.println "  fixed"
    checkOptima first qs dump

end TargetEdges

open TargetEdges

def main (args : List String) : IO Unit := do
  check (args == [] || args == ["--check"] || args == ["--data"])
    "Usage: TargetEdges.lean [--check | --data]"
  let dump := args == ["--data"]
  let crop := (targetCrop 22).filter fun q ↦ !inDisk 13 origin q
  check (crop == annulusTargets.toArray.qsort lexLt) "The annulus differs from the target tree"
  IO.println "Counts give maximal columns, largest column, minimal rows, cover, packing."
  let groups := (Array.range 5).map starts
  let pairs := (Array.range 5).flatMap fun k ↦ groups[k]!.map (fun q ↦ (q, q + shift k))
  let ds := depths pairs
  check (pairs.size == 543 && ds.size == pairs.size) "Expected 543 distances"
  let mut i := 0
  for qs in groups, k in [:5] do
    checkDirection k qs (ds.extract i (i + qs.size)) dump
    i := i + qs.size
  checkWords dump

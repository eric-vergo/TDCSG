/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls.MarkerHoldout
import TDCSG.Physics.LossCirculationData

open TDCSG.Five TDCSG.Five.GoldenTransfer TDCSG.Five.EvenMarkers
open TDCSG.Physics.HiddenLocation.Crop (origin)
open TDCSG.Physics.LossCirculation.Data

namespace MarkerHoldoutReplay

/- Frozen manifest. The outer radius includes all full-register neighbours. -/
def depths := #[67, 93, 117, 151]
def radii := #[10, 13]
def caps (retention : Nat) := #[1, 6, retention]
def frozen := walk depths 18
def trainBank (s : Snapshot) := hardware s (rows s 8) 1
def extend (ps : Array Cyc) := ps.push offset |>.push (origin - offset)
def whole (s : Snapshot) := hardware s (rows s 8) 5
def trainCheck (s : Snapshot) :=
  s.depth == 67 && (rows s 8).size == 191 && (trainBank s).size == 69 &&
  (whole s).size == 1391 && offset == (⟨0,-2,-2,-2⟩ : Cyc)
def read (s : Snapshot) (ps : Array Cyc) (x : Cyc) := word .finite s ps x

/-- Each occupied port supplies exactly one bit in a pair of slots. -/
structure Key where
  bits : Nat
  size : Nat

def pack (w : ByteArray) : Key := Id.run do
  let mut bits := 0
  let mut size := 0
  for i in [:w.size] do
    let z := w[i]!.toNat
    if z > 0 then
      bits := bits ||| (1 <<< (2 * i + z - 1))
      size := size + 1
  return ⟨bits, size⟩

structure Entry where
  x : Cyc
  label : Bool
  key : Key

/-- Minimum charge by label and charge at the same old centre. -/
structure Charge where
  no : Nat
  yes : Nat
  old : Option Nat

def charge (training : Array Entry) (n : Nat) (x : Cyc) (b : Key) : Charge := Id.run do
  let mut c : Charge := ⟨n + 1, n + 1, none⟩
  for a in training do
    if a.key.bits &&& b.bits != a.key.bits then continue
    let d := b.size - a.key.size
    if a.x == x then c := { c with old := some d }
    if a.label then c := { c with yes := min c.yes d }
    else c := { c with no := min c.no d }
  return c

structure Bank where
  keys : Array ByteArray
  charges : Array Charge
  retention : Nat

def bank (s t : Snapshot) (ports centres : Array Cyc) : IO Bank := do
  let training := (rows s 8).map fun x ↦ Entry.mk x (target x) (pack (read s ports x))
  let keys := centres.map (read t ports)
  let cs := centres.mapIdx fun i y ↦ charge training ports.size y (pack keys[i]!)
  let old := cs.filterMap (·.old)
  unless old.size == 191 do throw (IO.userError "Old centre lost")
  return ⟨keys, cs, old.foldl max 0⟩

/-- Code order for both the transition matrix and the row export. -/
def codes := #["U", "C", "FP", "FN", "TN", "TP"]

def status (b : Bool) (c : Charge) (k : Nat) : Nat :=
  if min c.no c.yes > k then 0 else if max c.no c.yes ≤ k then 1
  else if c.yes ≤ k then (if b then 5 else 2) else (if b then 3 else 4)

def digits (w : ByteArray) := String.join (w.toList.map toString)

def census (keys : Array ByteArray) (ys : Array Bool) : Nat × Nat := Id.run do
  let mut table : Table := {}
  for w in keys, b in ys do
    let (neg, pos) := table.getD w (0, 0)
    table := table.insert w (neg + (!b).toNat, pos + b.toNat)
  return (table.size, table.fold (fun n _ (a, b) ↦ n + min a b) 0)

def report (a b : Bank) (labels : Array Bool) (k l : Nat) : IO Unit := do
  let mut counts := Array.replicate 36 0
  let mut old := Array.replicate 36 0
  for y in labels, c in a.charges, d in b.charges do
    let i := status y c k
    let j := status y d l
    let idx := i * 6 + j
    counts := counts.modify idx (· + 1)
    if c.old.isSome then old := old.modify idx (· + 1)
    if k == l && ((d.no ≤ l && c.no > k) || (d.yes ≤ l && c.yes > k)) then
      throw (IO.userError "Label gained at fixed cap")
  let axis (v : Array Nat) (transpose : Bool) := (Array.range 6).map fun i ↦
    (Array.range 6).foldl (fun n j ↦ n + v[if transpose then i+6*j else 6*i+j]!) 0
  IO.println (s!"  k={k}/{l} {axis counts false} → {axis counts true} " ++
    s!"old conflicts={(axis old false)[1]!}/{(axis old true)[1]!}")
  let mut changes := #[]
  for i in [:6] do
    for j in [:6] do
      if i != j && counts[6*i+j]! > 0 then
        changes := changes.push s!"{codes[i]!}→{codes[j]!}={counts[6*i+j]!}"
  unless changes.isEmpty do IO.println s!"    {String.intercalate " " changes.toList}"

def dump (a b : Bank) (loss : Array Row) (labels : Array Bool)
    (absent : Array Cyc) (changesOnly : Bool) : IO Unit := do
  if !changesOnly then
    for x in absent do IO.println s!"absent-target\t{address x}"
  let head := "centre\ttarget\told\tbase1\teven1\tbase6\teven6" ++
    s!"\tbaseRetain{a.retention}\tevenRetain{b.retention}\tbaseNo\tbaseYes\tevenNo\tevenYes"
  let registers := "\tbaseKey\tevenKey\twhole\tlostPlus\tlostMinus\tkeptPlus\tkeptMinus" ++
    "\tmarkPlus\tmarkMinus"
  IO.println (head ++ if changesOnly then "" else registers)
  for r in loss, y in labels, c in a.charges, d in b.charges, w in a.keys, v in b.keys do
    let mut changed := false
    let mut line := s!"{address r.centre}\t{y}\t{c.old.isSome}"
    for k in caps a.retention, l in caps b.retention do
      let i := status y c k
      let j := status y d l
      changed := changed || i != j
      line := line ++ s!"\t{codes[i]!}\t{codes[j]!}"
    line := line ++ s!"\t{c.no}\t{c.yes}\t{d.no}\t{d.yes}"
    if changesOnly && !changed then continue
    if !changesOnly then
      for z in [w, v, r.whole, r.lostPlus, r.lostMinus, r.keptPlus, r.keptMinus,
          r.markPlus, r.markMinus] do line := line ++ "\t" ++ digits z
    IO.println line

def audit (s t : Snapshot) (r : Nat) (mode : String) : IO Unit := do
  let xs := rows t r
  let labels := xs.map target
  let wanted := targetCrop r
  let absent := wanted.filter (!t.sites.contains ·)
  let p := trainBank s
  let a ← bank s t p xs
  let b ← bank s t (extend p) xs
  let loss := photograph t (whole s) xs
  if (labels.countP id) + absent.size != wanted.size || a.retention > b.retention ||
      b.retention > a.retention + 2 then throw (IO.userError "Target or retention mismatch")
  unless mode.isEmpty do return ← dump a b loss labels absent (mode == "--changes")
  let bare := census (loss.map (·.whole)) labels
  if bare.1 != (physical .none loss).size then throw (IO.userError "Bare census mismatch")
  IO.println (s!"depth={t.depth} radius={r} global={t.count} rows={xs.size} " ++
    s!"absent={absent.size}/{wanted.size} bare={bare} " ++
    s!"marked={census a.keys labels} → {census b.keys labels}")
  for k in caps a.retention, l in caps b.retention do report a b labels k l
  (← IO.getStdout).flush

def replay (args : List String) : IO Unit := do
  let tests := (depths.toList.drop 1).flatMap fun d ↦ radii.toList.map (d, ·)
  let (selected, mode) ← match args with
    | [] => pure (tests, "")
    | [flag, d, r] => do
      let some pair := tests.find? fun (i, j) ↦ d == toString i && r == toString j
        | throw (IO.userError "Crop outside frozen manifest")
      unless ["--rows", "--changes"].contains flag do throw (IO.userError "Unknown flag")
      pure ([pair], flag)
    | _ => throw (IO.userError "Use MarkerHoldout.lean [--rows|--changes depth radius]")
  let photos := frozen
  let some s := photos[0]? | throw (IO.userError "Missing training snapshot")
  let p := trainBank s
  unless trainCheck s && !(p.contains offset) && !(p.contains (origin - offset)) &&
      (extend p).all (whole s).contains do throw (IO.userError "Training manifest changed")
  if mode.isEmpty then IO.println s!"{codes} and (distinct, forced errors)"
  for (d, r) in selected do
    let some t := photos.find? (·.depth == d) | throw (IO.userError "Missing test snapshot")
    audit s t r mode

namespace Plate

private def navy := "#091c30"
private def ink := "#142c3c"
private def teal := "#087c78"
private def aqua := "#65dfd7"
private def gold := "#ffd283"
private def rose := "#f397ad"
private def ice := "#c2d8e9"

private def label (x y : Nat) (body color : String) (size : Nat := 18)
    (weight : Nat := 400) (anchor : String := "start") : String :=
  s!"<text x='{x}' y='{y}' fill='{color}' font-size='{size}' font-weight='{weight}' " ++
    s!"text-anchor='{anchor}'>{body}</text>\n"

private def dot (x y r : Float) (fill : String) (stroke : String := "none") : String :=
  s!"<circle cx='{x}' cy='{y}' r='{r}' fill='{fill}' stroke='{stroke}' stroke-width='1.5'/>\n"

/-- Only the drawing converts the exact chart addresses to floating point. -/
private def point (q : Cyc) : Float × Float := Id.run do
  let mut x := 350.0
  let mut y := 404.0
  for c in #[q.c0, q.c1, q.c2, q.c3], j in [:4] do
    let angle := 6.283185307179586 * j.toFloat / 5
    x := x + 18 * c.toFloat * Float.cos angle
    y := y - 18 * c.toFloat * Float.sin angle
  return (x, y)

private def conflict (c : Charge) (k : Nat) := decide (max c.no c.yes ≤ k)

private def draw (s t : Snapshot) (xs : Array Cyc) (a b : Bank) : IO String := do
  let mut points := #["", "", "", ""]
  let mut counts := #[0, 0, 0, 0]
  let mut gained := #[]
  for x in xs, c in a.charges, d in b.charges do
    let i := (conflict c a.retention).toNat + 2 * (conflict d b.retention).toNat
    let (u, v) := point x
    let shape := match i with
      | 0 => dot u v 1.9 "#587990"
      | 1 => dot u v 4.3 aqua navy
      | 2 => dot u v 5 gold navy ++ dot u v 10 "none" gold
      | _ => dot u v 4.3 rose navy
    points := points.modify i (· ++ shape)
    counts := counts.modify i (· + 1)
    if i == 2 then
      if (c.no, c.yes, d.no, d.yes) != (10, 11, 11, 11) || target x then
        throw (IO.userError "Unexpected new conflict")
      gained := gained.push x
  let y : Cyc := ⟨5, 8, 4, 0⟩
  let x : Cyc := ⟨3, 4, 0, -2⟩
  let p := extend (trainBank s)
  let source := read s p x
  let dest := read t p y
  let visible := (Array.range 71).filter fun i ↦ dest[i]! != 0
  unless gained == #[origin - y, y] && counts == #[989,42,2,36] &&
      a.retention == 10 && b.retention == 11 && (rows s 8).contains x && target x &&
      visible.size == 21 && (source.toList.count 1) == 10 &&
      (Array.range 71).all (fun i ↦ source[i]! ≤ dest[i]! && dest[i]! ≤ 1) &&
      source[69]! == 1 && source[70]! == 1 do
    throw (IO.userError "Proof diagram changed")
  for z in gained do
    let w := read t p z
    unless (Array.range 71).all (fun i ↦ source[i]! ≤ w[i]! && w[i]! ≤ 1) &&
        w.toList.count 1 == 21 do throw (IO.userError "Reflected charge changed")
  let mut board := ""
  for i in visible, j in [:visible.size] do
    let u := (879 + 21 * j + if j ≥ 19 then 34 else 0).toFloat
    let same := source[i]! == 1
    let tone := if j ≥ 19 then "#7b549b" else if same then teal else "#c16816"
    board := board ++ dot u 333 6.2 (if same then tone else "white") tone ++ dot u 379 6.2 tone
  return "<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 1400 776' width='1400' " ++
    "height='776' font-family='Helvetica,Arial,sans-serif' role='img' aria-labelledby='t d'>\n" ++
    "<title id='t'>How two new conflicts survive a drop from 78 to 38</title>\n" ++
    "<desc id='d'>Depth 93 and radius 13. Two opposite sites acquire an extra label. " ++
    "The source pays eleven on the base ports and zero on the extra pair.</desc>\n" ++
    "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6.3 Astra -->\n" ++
    "<rect width='1400' height='776' fill='white'/><rect width='700' height='776' " ++
    s!"fill='{navy}'/>\n" ++
    label 44 52 "FIVEFOLD TRANSFER    /    DEPTH 93" aqua 17 700 ++
    label 44 100 "Two new conflicts" "white" 35 700 ++
    label 44 138 "Of 1,069 centres, 78 had both labels before the extra ports." ice ++
    dot 350 404 234 "none" "#7293a9" ++ dot 350 404 180 "none" "#46657f" ++
    String.join [points[0]!, points[1]!, points[3]!, points[2]!] ++
    dot 55 678 4.5 aqua ++ label 70 684 "42 cleared" aqua 18 700 ++
    dot 245 678 4.5 rose ++ label 260 684 "36 persisted" rose 18 700 ++
    dot 476 678 5 gold ++ dot 476 678 10 "none" gold ++ label 495 684 "2 appeared" gold 18 700 ++
    label 44 734 "The circles have radii 10 and 13 in the magnified physical plane." ice 17 ++
    label 744 52 "PROOF DIAGRAM    /    A ONE-UNIT INCREASE" teal 17 700 ++
    label 744 100 "Where the extra label enters" ink 34 700 ++
    label 744 138 "Each highlighted negative gains a positive match at budget 11." ink ++
    label 744 188 "Training source     (3, 4, 0, −2)" teal 19 700 ++
    label 744 222 "Test centre             (5, 8, 4, 0)" ink 19 700 ++
    "<rect x='744' y='255' width='612' height='160' rx='10' fill='#f0f5f7'/>\n" ++
    label 1070 293 "19 occupied base ports" ink 17 700 "middle" ++
    label 1323 293 "±p" "#7b549b" 17 700 "middle" ++
    label 763 339 "Source" ink 17 700 ++ label 763 385 "Test" ink 17 700 ++ board ++
    label 744 448 "Open circles mark vacancies. Every occupied port here is unmarked." ink 17 ++
    label 744 488 "Eight base ports are shared. Eleven more are occupied at the test site." ink ++
    label 744 523 "Both new ports agree, so the added cost is zero." ink ++
    "<path d='M744 553H1356' stroke='#aac7ce'/>\n" ++
    label 744 594 "69 ports" ink 20 700 ++ label 930 594 "11 &gt; 10" "#a34f10" 21 700 ++
    label 1100 594 "Negative only" ink 20 ++
    label 744 637 "71 ports" ink 20 700 ++ label 930 637 "11 + 0 ≤ 11" teal 21 700 ++
    label 1100 637 "Both labels" ink 20 ++
    label 744 697 "At fixed budget, adding ports can only remove labels." teal 19 700 ++
    label 744 734 "Here retaining every training centre raises the budget by one." ink 18 ++
    "</svg>\n"

def render (check : Bool) : IO Unit := do
  let some s := frozen[0]? | throw (IO.userError "Missing training snapshot")
  let some t := frozen[1]? | throw (IO.userError "Missing depth 93")
  let xs := rows t 13
  let p := trainBank s
  let svg ← draw s t xs (← bank s t p xs) (← bank s t (extend p) xs)
  let path := "notes/figures/walls/marker-holdout.svg"
  if check then
    unless (← IO.FS.readFile path) == svg do throw (IO.userError "Plate mismatch")
  else IO.FS.writeFile path svg

end Plate

end MarkerHoldoutReplay

def main : List String → IO Unit
  | ["--plate"] => MarkerHoldoutReplay.Plate.render false
  | ["--check"] => MarkerHoldoutReplay.Plate.render true
  | args => MarkerHoldoutReplay.replay args

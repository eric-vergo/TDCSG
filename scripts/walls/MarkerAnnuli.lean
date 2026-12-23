/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Walls.MarkerAnnuli
import TDCSG.Physics.LossCirculationData

open TDCSG.Five TDCSG.Five.GoldenTransfer TDCSG.Five.EvenMarkers
open TDCSG.Physics.HiddenLocation.Crop (origin erased)
open TDCSG.Physics.LossCirculation.Data

namespace MarkerAnnuliReplay

/- Fixed before scoring. A row occurs in exactly one radius and arrival band.
Predict a base opposite-label hit within two charges of retention, fewer
conflicts and more unmatched rows in each diagonal comparison. -/
def depths := #[151, 181, 211, 241]
def radii := #[13, 16, 19, 22]
def collar := 5
def annulus (inner outer : Nat) (x : Cyc) : Bool :=
  inDisk outer origin x && !inDisk inner origin x

structure Hardware where
  training : Array Cyc
  base : Array Cyc
  extended : Array Cyc
  full : Array Cyc

def hardwareAt (s : Snapshot) : IO Hardware := do
  let xs := rows s 8
  let p := hardware s xs 1
  let q := p.push offset |>.push (origin - offset)
  let full := hardware s xs collar
  unless s.depth == 67 && xs.size == 191 && p.size == 69 && full.size == 1391 &&
      p.contains origin && !p.contains offset && !p.contains (origin - offset) &&
      q.all full.contains && offset == (⟨0, -2, -2, -2⟩ : Cyc) do
    throw (IO.userError "Frozen training manifest changed")
  return ⟨xs, p, q, full⟩

/-- A bit for each occupied port and colour. Inclusion checks the colour as well as occupancy. -/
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

def Key.cost (source dest : Key) : Option Nat :=
  if source.bits &&& dest.bits == source.bits then some (dest.size - source.size) else none

structure Entry where
  centre : Cyc
  label : Bool
  base : Key
  extended : Key
  extra : ByteArray

def entry (photo : Snapshot) (h : Hardware) (x : Cyc) : Entry :=
  let w := word .finite photo h.extended x
  ⟨x, target x, pack (w.extract 0 h.base.size), pack w, w.extract h.base.size w.size⟩

def retention (h : Hardware) (t : Snapshot) (training : Array Entry) : IO (Nat × Nat) := do
  let mut k := 0
  let mut l := 0
  for a in training do
    let b := entry t h a.centre
    let some d := a.base.cost b.base | throw (IO.userError "Base training key lost")
    let some e := a.extended.cost b.extended | throw (IO.userError "Extended training key lost")
    unless t.sites.contains a.centre && d ≤ e && e ≤ d + 2 do
      throw (IO.userError "Same-centre charge disagrees with two-port extension")
    k := max k d
    l := max l e
  return (k, l)

def codes := #["U", "C", "FP", "FN", "TN", "TP"]

structure Grade where
  no : Nat
  yes : Nat
  opposite : Array Nat := #[]
  deriving Inhabited

def Grade.status (g : Grade) (label : Bool) (k : Nat) : Nat :=
  if min g.no g.yes > k then 0
  else if max g.no g.yes ≤ k then 1
  else if g.yes ≤ k then (if label then 5 else 2)
  else (if label then 3 else 4)

def Grade.oppositeMin (g : Grade) (label : Bool) : Nat :=
  if label then g.no else g.yes

def Grade.add (g : Grade) (source dest : Bool) (d : Nat) : Grade :=
  let g := if source == dest then g else {g with opposite := g.opposite.push d}
  if source then {g with yes := min g.yes d} else {g with no := min g.no d}

structure Grades where
  base : Grade
  extended : Grade
  nextNeg : Bool
  nextPos : Bool

def grade (h : Hardware) (training : Array Entry) (b : Entry) (k : Nat) : IO Grades := do
  let mut g : Grade := ⟨h.base.size + 1, h.base.size + 1, #[]⟩
  let mut f : Grade := ⟨h.extended.size + 1, h.extended.size + 1, #[]⟩
  let mut nextNeg := false
  let mut nextPos := false
  for a in training do
    let d := a.base.cost b.base
    let e := a.extended.cost b.extended
    if let some i := d then
      g := g.add a.label b.label i
      if i == k + 1 && a.extra == b.extra then
        unless e == some (k + 1) do throw (IO.userError "Successor witness cost mismatch")
        if a.label then nextPos := true else nextNeg := true
    if let some j := e then
      unless d.any (fun i ↦ i ≤ j && j ≤ i + 2) do
        throw (IO.userError "Extension acquired a source or miscounted the new ports")
      f := f.add a.label b.label j
  return ⟨g, f, nextNeg, nextPos⟩

/-- Each compatible source contributes once. Each test centre contributes
once per charge, regardless of how many opposite sources have that charge. -/
structure Near where
  compatibleRows : Nat := 0
  compatiblePairs : Nat := 0
  below : Nat := 0
  above : Nat := 0
  nearRows : Array Nat := Array.replicate 5 0
  nearPairs : Array Nat := Array.replicate 5 0
  deriving Repr

def Near.add (n : Near) (g : Grade) (k : Nat) : Near := Id.run do
  let mut pairs := n.nearPairs
  let mut below := n.below
  let mut above := n.above
  let mut seen := Array.replicate 5 false
  for d in g.opposite do
    if d + 2 < k then below := below + 1
    else if k + 2 < d then above := above + 1
    else
      let i := d + 2 - k
      pairs := pairs.modify i (· + 1)
      seen := seen.set! i true
  let rs := n.nearRows.mapIdx fun i c ↦ c + seen[i]!.toNat
  return ⟨n.compatibleRows + (!g.opposite.isEmpty).toNat,
    n.compatiblePairs + g.opposite.size, below, above, rs, pairs⟩

def digits (w : ByteArray) := String.join (w.toList.map toString)

def census (ws : Array ByteArray) (ys : Array Bool) : Nat × Nat := Id.run do
  let mut table : Table := {}
  for w in ws, b in ys do
    let (no, yes) := table.getD w (0, 0)
    table := table.insert w (no + (!b).toNat, yes + b.toNat)
  return (table.size, table.fold (fun n _ (a, b) ↦ n + min a b) 0)

def distinct [BEq α] [Hashable α] (xs : Array α) : Nat :=
  (xs.foldl (fun (seen : Std.HashSet α) x ↦ seen.insert x) {}).size

def firstCollision (rs : Array Row) : Option (Row × Row) := Id.run do
  let mut seen : Std.HashMap ByteArray Row := {}
  for r in rs do
    if let some x := seen.get? r.whole then return some (x, r)
    seen := seen.insert r.whole r
  return none

def exportRows (photo : Snapshot) (h : Hardware) (rs : Array Row) (gs : Array Grades)
    (k l : Nat) (missing : Array Cyc) : IO Unit := do
  for x in missing do IO.println s!"absent-target\t{address x}"
  IO.println ("centre\ttarget\tbaseStatus\textendedStatus\tbaseNo\tbaseYes\textendedNo\t" ++
    "extendedYes\tbaseKey\textendedKey\twhole\tlostPlus\tlostMinus\tkeptPlus\t" ++
    "keptMinus\tmarkPlus\tmarkMinus")
  for r in rs, g in gs do
    let x := r.centre
    let y := target x
    let a := g.base
    let b := g.extended
    let registers := [word .finite photo h.base x, word .finite photo h.extended x,
      r.whole, r.lostPlus, r.lostMinus, r.keptPlus, r.keptMinus, r.markPlus, r.markMinus]
    let tail := String.intercalate "\t" (registers.map digits)
    IO.println (s!"{address x}\t{y}\t{codes[a.status y k]!}\t{codes[b.status y l]!}\t" ++
      s!"{a.no}\t{a.yes}\t{b.no}\t{b.yes}\t{tail}")

def audit (h : Hardware) (training : Array Entry) (s t : Snapshot) (inner outer : Nat)
    (k l : Nat) (emitRows : Bool) : IO Unit := do
  let xs := (rows t outer).filter fun x ↦ annulus inner outer x && !s.sites.contains x
  let labels := xs.map target
  let wanted := (targetCrop outer).filter (annulus inner outer)
  let already := wanted.countP s.sites.contains
  let missing := wanted.filter (!t.sites.contains ·)
  let positives := labels.countP id
  unless already + positives + missing.size == wanted.size do
    throw (IO.userError "Target denominator mismatch")
  let grades ← xs.mapM fun x ↦ grade h training (entry t h x) k
  let loss := photograph t h.full xs
  if emitRows then return ← exportRows t h loss grades k l missing
  let mut a : Near := {}
  let mut b := a
  let mut base := Array.replicate 6 0
  let mut fixed := Array.replicate 6 0
  let mut extended := Array.replicate 6 0
  let mut gained := 0
  let mut lost := 0
  let mut newConflict := 0
  let mut lostConflict := 0
  for g in grades, y in labels do
    let i := g.base.status y k
    let j := g.extended.status y l
    base := base.modify i (· + 1)
    fixed := fixed.modify (g.extended.status y k) (· + 1)
    extended := extended.modify j (· + 1)
    a := a.add g.base k
    b := b.add g.extended l
    let v := g.base.oppositeMin y
    let w := g.extended.oppositeMin y
    gained := gained + (v > k && w ≤ l).toNat
    lost := lost + (v ≤ k && w > l).toNat
    newConflict := newConflict + (i != 1 && j == 1).toNat
    lostConflict := lostConflict + (i == 1 && j != 1).toNat
    if l == k + 1 then
      unless (g.base.no ≤ k || (g.extended.no ≤ l) == g.nextNeg) &&
          (g.base.yes ≤ k || (g.extended.yes ≤ l) == g.nextPos) do
        throw (IO.userError "One-unit admission disagrees with the exact source test")
  let bare := census (loss.map (·.whole)) labels
  let marked := fun ports ↦ census (xs.map (word .finite t ports)) labels
  let out := outputs .none loss
  let g := graph .none (physical .none loss)
  let some bound := g.checkOrder g.peel | throw (IO.userError "Invalid peeling order")
  let joint := distinct (loss.map fun r ↦ (r.keptPlus, r.keptMinus))
  let fullPainted := distinct (xs.map (word .finite t h.full))
  let announced := (physical .both loss).size
  let splitBase := distinct (loss.map fun r ↦ (r.whole, word .finite t h.base r.centre))
  let splitExtended := distinct (loss.map fun r ↦ (r.whole, word .finite t h.extended r.centre))
  IO.println (s!"depth=({s.depth},{t.depth}] radius=({inner},{outer}] global={t.count} " ++
    s!"rows={xs.size} classOne={xs.countP classOne} targets={wanted.size} already={already} " ++
    s!"new={positives} missing={missing.size}")
  IO.println s!"  k={k}/{l} base={base} extended-fixed={fixed} extended={extended}"
  IO.println s!"  opposite69={repr a}"
  IO.println s!"  opposite71={repr b}"
  IO.println (s!"  opposite-gain/loss={gained}/{lost} " ++
    s!"conflict-gain/loss={newConflict}/{lostConflict}")
  IO.println s!"  bare={bare} marked={marked h.base} → {marked h.extended} survivor={repr out}"
  IO.println (s!"  joint-survivors={joint} announced={announced} full-painted={fullPainted} " ++
    s!"bare-plus-marked={splitBase}/{splitExtended}")
  IO.println s!"  largest cell={g.cells.largest.size} deletion bound={bound}"
  if let some (x, y) := firstCollision loss then
    let left := x.centre
    let right := y.centre
    let agree := fun ports ↦ word .finite t ports left == word .finite t ports right
    let jointlyEqual := x.keptPlus == y.keptPlus && x.keptMinus == y.keptMinus
    let occupied := x.whole.toList.count 1
    IO.println (s!"  collision {address left} {address right} occupied={occupied} " ++
      s!"label={target left}/{target right} both-kept={jointlyEqual} " ++
      s!"marked-agreement={agree h.base}/{agree h.extended}/{agree h.full}")
  (← IO.getStdout).flush

def inBands (bounds : Array Nat) : Array (Nat × Nat) :=
  (Array.range (bounds.size - 1)).map fun i ↦ (bounds[i]!, bounds[i + 1]!)

def snapshotAt (photos : Array Snapshot) (d : Nat) : IO Snapshot :=
  match photos.find? (·.depth == d) with
  | some p => pure p
  | none => throw (IO.userError s!"Missing snapshot {d}")

def replay (args : List String) : IO Unit := do
  let tests := (inBands depths).toList.flatMap fun (s, t) ↦
    (inBands radii).toList.map fun (i, j) ↦ (s, t, i, j)
  let (selection, emitRows) ← match args with
    | [] => pure (tests, false)
    | ["--rows", s, t, i, j] => do
      let some test := tests.find? fun (a, b, c, d) ↦
        [s, t, i, j] == [toString a, toString b, toString c, toString d]
        | throw (IO.userError "Band outside frozen comparison")
      pure ([test], true)
    | _ => throw (IO.userError "Use MarkerAnnuli.lean [--rows start finish inner outer]")
  let required := selection.toArray.flatMap fun (s, t, _, _) ↦ #[s, t]
  let photos := walk (#[67] ++ required) (radii.back! + collar)
  let train ← snapshotAt photos 67
  let h ← hardwareAt train
  let training := h.training.map (entry train h)
  unless emitRows do
    IO.println s!"Status order {codes}; near arrays at offsets [-2,-1,0,+1,+2]."
    IO.println ("Target denominator is the full annulus; row denominator is first arrivals. " ++
      s!"Frozen positives={(training.countP (·.label))}/{training.size}.")
  for (s, t, i, j) in selection do
    let start ← snapshotAt photos s
    let finish ← snapshotAt photos t
    let (k, l) ← retention h finish training
    audit h training start finish i j k l emitRows

/-- An exploratory depth extension for target coverage alone. -/
def targetFollowup : IO Unit := do
  let ds := #[151, 241, 301, 361]
  let photos := walk ds radii.back!
  for (i, j) in inBands radii do
    let wanted := (targetCrop j).filter (annulus i j)
    let counts := photos.map fun p ↦ wanted.countP p.sites.contains
    IO.println s!"Target coverage at {ds}, radius ({i},{j}] {counts}/{wanted.size}"

def trainingExport : IO Unit := do
  let s ← snapshotAt (walk #[67] 13) 67
  let h ← hardwareAt s
  IO.println "centre\ttarget\tbaseKey\textendedKey"
  for x in h.training do
    IO.println (s!"{address x}\t{target x}\t{digits (word .finite s h.base x)}\t" ++
      digits (word .finite s h.extended x))

def portExport : IO Unit := do
  let s ← snapshotAt (walk #[67] 13) 67
  let h ← hardwareAt s
  IO.println "fullIndex\toffset\tbaseIndex\textendedIndex\terasedPlus\terasedMinus"
  for x in h.full, i in [:h.full.size] do
    let idx (ps : Array Cyc) := (ps.findIdx? (· == x)).elim "" toString
    IO.println (s!"{i}\t{address x}\t{idx h.base}\t{idx h.extended}\t" ++
      s!"{erased false x}\t{erased true x}")

/- Follow-up on the older depth-93 crop with the original bare packing. -/

def frequencies (keyOf : Row → ByteArray) (rs : Array Row) : Std.HashMap ByteArray Nat :=
  rs.foldl (fun counts r ↦ counts.insert (keyOf r) (counts.getD (keyOf r) 0 + 1)) {}

def prune (rs : Array Row) (k : Nat) : Array Row × Array Nat := Id.run do
  let mut active := rs
  let mut sizes := #[rs.size]
  repeat
    let plus := frequencies (·.lostPlus) active
    let minus := frequencies (·.lostMinus) active
    let next := active.filter fun r ↦
      plus.getD r.lostPlus 0 ≥ k && minus.getD r.lostMinus 0 ≥ k
    sizes := sizes.push next.size
    if active.size == next.size then break
    active := next
  return (active, sizes)

def reverse (w : ByteArray) : ByteArray := ⟨w.data.reverse⟩

abbrev LogicalRow := Array Row
abbrev Flag := Bool × ByteArray

def lost (r : Row) (route : Bool) := if route then r.lostMinus else r.lostPlus

def kept (r : Row) (route reverseMinus : Bool) :=
  if route then
    if reverseMinus then reverse r.keptMinus else r.keptMinus
  else r.keptPlus

/-- The numerator of a compressed Kraus Gram entry for uniform supports.
The denominator is the geometric mean of the two support sizes, with
the route probabilities factored out. -/
def gram (reverseMinus : Bool) (a b : Flag) (rows cols : LogicalRow) : Nat :=
  rows.foldl (fun n r ↦ n + cols.countP fun s ↦
    lost r a.1 == a.2 && lost s b.1 == b.2 &&
      kept r a.1 reverseMinus == kept s b.1 reverseMinus) 0

def checkGram (code : Array LogicalRow) (flags : Array Flag) (reverseMinus : Bool) : IO Nat := do
  let mut violations := 0
  for a in flags do
    for b in flags do
      let scalar := gram reverseMinus a b code[0]! code[0]!
      for x in code, i in [:code.size] do
        for y in code, j in [:code.size] do
          let actual := gram reverseMinus a b x y
          let agrees := if i == j then actual * code[0]!.size == scalar * x.size else actual == 0
          if !agrees then violations := violations + 1
  return violations

def printCode (code : Array LogicalRow) : IO Unit := do
  for pair in code, i in [:code.size] do
    IO.println (s!"{i}\t" ++ String.intercalate "\t" (pair.toList.map (address ∘ Row.centre)))

/-- Reflection negates the chart coordinates and transposes the active cells.
Use the same raw lost labels and reverse only the minus survivor word. -/
def reflectedCode (rs active c00 c01 c11 : Array Row) : IO (Array LogicalRow) := do
  let table := rs.foldl (fun (tab : Std.HashMap Cyc Row) r ↦ tab.insert r.centre r) {}
  let mate (r : Row) := table.get? (origin - r.centre)
  let activeCentres : Std.HashSet Cyc := active.foldl (fun s r ↦ s.insert r.centre) {}
  for r in rs do
    let some partner := mate r | throw (IO.userError "Reflected row absent from full crop")
    unless reverse r.keptMinus == partner.keptPlus do
      throw (IO.userError "Survivor reversal is not row reflection")
    if activeCentres.contains r.centre then
      unless activeCentres.contains partner.centre && r.lostPlus == partner.lostMinus &&
          r.lostMinus == partner.lostPlus do
        throw (IO.userError "Reflection does not transpose the active cells")
  let #[u, v] := c11 | throw (IO.userError "Expected two rows with both nonzero losses")
  unless (mate u).any (fun r ↦ r.centre == v.centre) do
    throw (IO.userError "Reflection does not swap the two rows")
  let some a := c00.find? (fun r ↦ r.centre != origin)
    | throw (IO.userError "No two-point orbit in the all-zero cell")
  let some b := mate a | throw (IO.userError "Reflected all-zero row absent")
  let pairs ← c01.mapM fun r ↦ do
    let some partner := mate r | throw (IO.userError "Reflected off-diagonal row absent")
    return #[r, partner]
  let code := pairs.push #[a, b, u, v]
  let support : Std.HashSet Cyc := code.foldl
    (fun seen pair ↦ pair.foldl (fun s r ↦ s.insert r.centre) seen) {}
  unless code.size == 9 && support.size == 20 do
    throw (IO.userError "Reflected code supports overlap")
  IO.println s!"Reflected c11 swap {address u.centre} ↔ {address v.centre}."
  return code

def pairedControl : IO Unit := do
  let photos := walk #[67, 93] 18
  let training ← snapshotAt photos 67
  let photo ← snapshotAt photos 93
  let h ← hardwareAt training
  let rs := photograph photo h.full (rows photo 13)
  let out := outputs .none rs
  unless (physical .none rs).size == 1069 &&
      (out.plus, out.minus, out.overlap) == (1069, 1069, 0) do
    throw (IO.userError "Old bare registers changed")
  let g := graph .none rs
  let some upper := g.checkOrder g.peel | throw (IO.userError "Old crop has no checked order")
  unless upper == 10 do throw (IO.userError "The dimension-ten deletion bound changed")
  let (active, sizes) := prune rs 10
  let zero : ByteArray := ⟨Array.replicate 22 0⟩
  let one : ByteArray := ⟨"0000111101001011110000".toList.toArray.map fun c ↦
    if c == '1' then 1 else 0⟩
  let cell := fun l r ↦ active.filter (fun x ↦ x.lostPlus == l && x.lostMinus == r)
  let c00 := cell zero zero
  let c01 := cell zero one
  let c10 := cell one zero
  let c11 := cell one one
  let counts := #[c00.size, c01.size, c10.size, c11.size]
  unless sizes == #[1069, 223, 47, 27, 27] && counts == #[9, 8, 8, 2] do
    throw (IO.userError "The dimension-ten core changed")
  let code := ((c01.zip c10).map fun (x, y) ↦ #[x, y]) ++
    ((c00.zip c11).map fun (x, y) ↦ #[x, y])
  let distinct : Std.HashSet Cyc := code.foldl
    (fun seen pair ↦ pair.foldl (fun s x ↦ s.insert x.centre) seen) {}
  unless code.size == 10 && distinct.size == 20 do
    throw (IO.userError "Code supports overlap")
  let flags := #[(false, zero), (false, one), (true, zero), (true, one)]
  let bad ← checkGram code flags false
  let reflected ← checkGram code flags true
  unless bad == 0 do throw (IO.userError "Compressed Gram matrix is not scalar")
  IO.println s!"Pruning sizes {sizes}, cells {counts}, logical rows {code.size}."
  IO.println s!"Checked forward degree bound for the full crop {upper}."
  IO.println s!"Compressed Gram entry violations, original/reversed packing {bad}/{reflected}."
  IO.println "Original packing dimension-ten supports"
  printCode code
  unless reverse zero == zero && reverse one == one do
    throw (IO.userError "Active erased strings are not palindromes")
  let reflectedBasis ← reflectedCode rs active c00 c01 c11
  let badOrig ← checkGram reflectedBasis flags false
  let badRev ← checkGram reflectedBasis flags true
  unless badOrig == 0 && badRev == 0 do
    throw (IO.userError "Reflected dimension-nine Gram matrix is not scalar")
  IO.println ("Reflected dimension-nine Gram entry violations, original/reversed packing " ++
    s!"{badOrig}/{badRev}.")
  printCode reflectedBasis

end MarkerAnnuliReplay

def main : List String → IO Unit
  | ["--ports"] => MarkerAnnuliReplay.portExport
  | ["--training"] => MarkerAnnuliReplay.trainingExport
  | ["--targets"] => MarkerAnnuliReplay.targetFollowup
  | ["--prune"] => MarkerAnnuliReplay.pairedControl
  | args => MarkerAnnuliReplay.replay args

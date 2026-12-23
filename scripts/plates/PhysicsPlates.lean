/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import Std

/-!
# Disk experiments and paired diagrams

Run `lean --run scripts/plates/PhysicsPlates.lean` at the repository root.
The discrete experiments use integers. Only the drawing layer uses floating point.
-/

namespace Plates

def requireTest (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

/-- Coefficients of 1, ζ, ζ², ζ³ in the order-five field. -/
structure Z where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving Repr, Inhabited, BEq, Hashable

instance : Add Z := ⟨fun x y ↦ ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d⟩⟩
instance : Neg Z := ⟨fun x ↦ ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
instance : Sub Z := ⟨fun x y ↦ x + -y⟩
def zero : Z := ⟨0, 0, 0, 0⟩
def unit : Z := ⟨1, 0, 0, 0⟩
def chord : Z := ⟨0, 1, -1, 0⟩
def ccw (x : Z) : Z := ⟨-x.d, x.a-x.d, x.b-x.d, x.c-x.d⟩
def cw (x : Z) : Z := ⟨x.b-x.a, x.c-x.a, x.d-x.a, -x.a⟩
def ray (k i : Nat) : Z :=
  let v := (List.range k).foldl (fun z _ ↦ cw z + ccw z) (chord + chord)
  (List.range i).foldl (fun z _ ↦ -cw (cw z)) v

/-- A pair denotes the squared radius a + bφ. -/
abbrev Price := Int × Int
def patch : Price := (79, -46)
def critical : Price := (3, 1)

def sq (z : Z) : Price :=
  let u := z.a*z.b + z.b*z.c + z.c*z.d
  let v := z.a*z.c + z.b*z.d + z.a*z.d
  (z.a^2 + z.b^2 + z.c^2 + z.d^2 - u, u - v)

def fits (z : Z) (r : Price) : Bool :=
  let (a,b) := sq z
  let v := r.2 - b
  let u := 2*(r.1-a) + v
  if u ≥ 0 then v ≥ 0 || 5*v^2 ≤ u^2 else v ≥ 0 && u^2 ≤ 5*v^2

def center (l : Char) := if l.toLower == 'a' then -unit else unit
def move (z : Z) (l : Char) :=
  let c := center l
  c + (if l.isUpper then ccw else cw) (z - c)

def replay (w : String) (r : Price) (seed := zero) : IO Z := do
  let mut z := seed
  for l in w.toList do
    requireTest ("abAB".toList.contains l && fits (z - center l) r) s!"invalid word {w}"
    z := move z l
  return z

def cloud (r : Price) (depth : Nat) (seed := zero) : Array Z := Id.run do
  let mut seen : Std.HashSet Z := {seed}
  let mut pts := #[seed]
  let mut start := 0
  for _ in [:depth] do
    let stop := pts.size
    for j in [start:stop] do
      let z := pts[j]!
      for l in "abAB".toList do
        if fits (z - center l) r then
          let y := move z l
          if !seen.contains y then
            seen := seen.insert y
            pts := pts.push y
    start := stop
  return pts

structure Fan where
  name : String
  k : Nat
  c : Z
  rays : List Nat
  deriving Inhabited

def fans : List Fan := [
  ⟨"A", 1, zero, [0,2,4,6]⟩, ⟨"B", 1, zero, [0,2,4,8]⟩,
  ⟨"C", 1, zero, [0,3,6]⟩, ⟨"D", 2, ⟨7,4,2,7⟩, [2,6,9]⟩,
  ⟨"E", 3, ⟨2,-4,4,-2⟩, [2,4,8]⟩, ⟨"F", 4, ⟨9,7,0,14⟩, [3,5,9]⟩]

def Fan.pairs (f : Fan) := f.rays.zip (f.rays.rotateLeft 1)

def checkFans : IO Unit := do
  let md ← IO.FS.readFile "notes/proofs/physics-rhombs.md"
  let mut rows := (md.splitOn "\n").filter fun s ↦ fans.any (fun a ↦ s.startsWith s!"| {a.name} |")
  for f in fans do
    let group := rows.filter (·.startsWith s!"| {f.name} |")
    let head := group.head!
    let w := if head.contains "empty" then "" else (head.splitOn "`")[1]!
    requireTest ((← replay w patch) == f.c) s!"bad center {f.name}"
    rows := rows.erase head
  let words := rows.filter (·.contains "`")
  let tests := fans.flatMap fun f ↦ f.pairs.map (f, ·)
  requireTest (words.length == 20 && tests.length == 20) "expected 20 tile rows"
  for line in words, (f,i,j) in tests do
    let cells := line.splitOn "`"
    let p := f.c + ray f.k i
    requireTest (line.startsWith s!"| {f.name} | {i},{j} |" &&
      (← replay cells[1]! patch) == p && (← replay cells[3]! patch) == p + ray f.k j) line
  IO.println "Verified 6 centers, 20 radial words and 20 outer words."

def control : Fan := ⟨"X", 1, zero, [4,5,8,1]⟩

def gap (i j : Nat) := (10 + j - i) % 10

def matched (f : Fan) (h : Int) : Bool :=
  let sign := fun i : Nat ↦ if i % 2 == 0 then (1 : Int) else -1
  (f.pairs.zip (f.rays.rotateLeft 2)).all fun ((i,j),l) ↦
    let red := h + (h + sign j) == 5
    [h, h + sign i, h + sign i + sign j].all (fun x ↦ 1 ≤ x && x ≤ 4) &&
      (!red || (decide (gap i j ≤ 2) == decide (gap j l ≤ 2)))

def checkControl (pts : Array Z) : IO Unit := do
  for f in fans ++ [control] do
    for (i,j) in f.pairs do
      let u := f.c + ray f.k i
      requireTest (pts.contains u && pts.contains (u + ray f.k j)) s!"missing tile {f.name}"
    let heights := [1,2,3,4].filter (matched f)
    requireTest (heights.isEmpty == (f.name == "X")) s!"index check {f.name}"
    IO.println s!"{f.name} central indices {heights}"

/-- Pull each disk back through the preceding global isometry. -/
def tests (w : String) : Array Z := Id.run do
  let mut centers := #[]
  let mut undo := id
  for l in w.toList do
    centers := centers.push (undo (center l))
    let inv := if l.isUpper then l.toLower else l.toUpper
    undo := undo ∘ (move · inv)
  return centers

def phi := (1 + Float.sqrt 5) / 2
def rad (r : Price) := Float.sqrt (r.1.toFloat + phi * r.2.toFloat)
structure P where
  x : Float
  y : Float
  deriving Repr, Inhabited

def project (z : Z) : P :=
  let re := z.a.toFloat + ((phi-1) * z.b.toFloat - phi * (z.c + z.d).toFloat)/2
  let im := Float.sin 1.2566370614359172 * z.b.toFloat +
    Float.sin 0.6283185307179586 * (z.c - z.d).toFloat
  ⟨re, im⟩

/-- Cyclic windows, counted with their multiplicities. -/
def windows (s : String) (n : Nat) : List String :=
  (List.range s.length).map fun j ↦ String.ofList ((s.toList.rotateLeft j).take n)

def seeds := ["010110","011010"]

def checkCode : IO Unit := do
  for w in seeds do
    let triples := (windows w 3).mergeSort
    requireTest (triples == ["001","010","011","100","101","110"]) "cyclic triples"
    IO.println s!"{w} triples {triples}"
  for m in [1:13] do
    let [a,b] := seeds.map (fun s ↦ String.ofList (s.toList.flatMap (List.replicate m))) |
      throw (IO.userError "expected two records")
    let n := 2*m+1
    let leak := "0" ++ String.ofList (List.replicate m '1' ++ List.replicate m '0') ++ "1"
    let rows := windows a (6*m) ++ windows b (6*m)
    requireTest ((windows a n).mergeSort == (windows b n).mergeSort &&
      rows.eraseDups.length == 12*m && (windows a (n+1)).count leak == 1 &&
      (windows b (n+1)).count leak == 0) s!"burst m={m}"
  IO.println "m = 1…12: distinct periods, equal burst histograms and longer leakage verified."

/-- Parse the two packed octal streams directly from the order-seven proof. -/
def switches (src : String) : IO (Array Nat) := do
  let mut out := #[]
  for block in (src.splitOn "(.block ").drop 1 do
    let some n := (block.splitOn " ").head!.toNat? | throw (IO.userError "block length")
    let limbs := (((block.splitOn "(pack [")[1]!.splitOn "]").head!.splitOn "0x").drop 1
    let mut code := 0
    for limb in limbs.reverse do
      let mut v := 0
      for ch in limb.toList.takeWhile (fun c ↦ c.isDigit || ('a' ≤ c && c ≤ 'f')) do
        v := v * 16 + (if ch.isDigit then ch.toNat - 48 else ch.toNat - 87)
      code := (code <<< 256) + v
    for _ in [:n] do
      requireTest (code % 8 < 7) "bad switch"
      out := out.push (code % 8)
      code := code / 8
    requireTest (code == 0) "excess bits"
  return out

def scale : Int := 2^62

def replaySeven (second : Bool) (roots : Array (Int × Int)) (digits : Array Nat) :
    IO (Array P) := do
  let mut (a,b) := roots[if second then 1 else 6]!
  a := a / 2
  b := b / 2
  let mut pts := #[]
  let mut peak : Int := 0
  let mut index := 0
  for m in [:digits.size+1] do
    let sign : Int := if m % 2 == 0 then 1 else -1
    let x := a + sign * (if second then -1531010731148 else 1531010731148)
    let y := b + sign * 1220940316184
    if x^2+y^2 > peak then
      peak := x^2+y^2
      index := m
    pts := pts.push (⟨x.toFloat / scale.toFloat, y.toFloat / scale.toFloat⟩ : P)
    if m < digits.size then
      let (u,v) := roots[digits[m]!]!
      a := u-a
      b := v-b
  requireTest (10^30 * peak ≤ (811787388530814 * scale)^2 &&
    index == (if second then 19403 else 19402) &&
    a + 2*scale == (if second then 12848362957817334311 else 12848359895795872016) &&
    b + 2*scale == 10133255385315485207) "order-seven replay"
  IO.println s!"{digits.size} switches, peak at {index}"
  return pts

def sevenData : IO (Array P × Array P) := do
  let src ← IO.FS.readFile "TDCSG/CriticalRadius/SevenClosePair.lean"
  let lines := ((src.splitOn "private def root :")[1]!.splitOn "=> ⟨").drop 1 |>.take 7
  let roots := lines.toArray.map fun line ↦
    let s := ((line.splitOn "⟩").head!).splitOn ", "
    (s[0]!.toInt! - 2*scale, s[1]!.toInt! - 2*scale)
  let digits ← switches src
  requireTest (digits.size == 58470 + 59472) "order-seven length"
  return (← replaySeven false roots (digits.extract 0 58470),
    ← replaySeven true roots (digits.extract 58470 digits.size))

/-! ## SVG primitives -/

def navy := "#091c30"
def ice := "#d8eff5"
def cyan := "#74e2dc"
def gold := "#ffcd70"
def coral := "#ff947e"
def ink := "#142940"
def gray := "#455e71"
def teal := "#006d6a"
def clay := "#ae3d28"
def rule := "#cfdbdf"

def f (n : Nat) := n.toFloat
def px (x : Float) : String :=
  let i := (x.abs * 10 + 0.5).toUInt64.toNat
  (if x < 0 then "-" else "") ++ s!"{i / 10}.{i % 10}"
def xy (p : P) := s!"{px p.x},{px p.y}"

def label (x y : Float) (msg color : String) (size := 20) (bold := false)
    (anchor := "start") : String :=
  let weight := if bold then 700 else 400
  s!"<text x='{px x}' y='{px y}' fill='{color}' font-size='{size}' " ++
    s!"font-weight='{weight}' text-anchor='{anchor}'>{msg}</text>\n"

def dot (p : P) (r : Float) (fill : String) (stroke := "none") (w := 1.5) :=
  s!"<circle cx='{px p.x}' cy='{px p.y}' r='{px r}' fill='{fill}' " ++
    s!"stroke='{stroke}' stroke-width='{px w}'/>\n"

def line (p q : P) (color : String) (w := 2.0) :=
  s!"<path d='M{xy p}L{xy q}' fill='none' stroke='{color}' stroke-width='{px w}'/>\n"

def box (x y width height : Float) (color : String) :=
  s!"<rect x='{px x}' y='{px y}' width='{px width}' height='{px height}' fill='{color}'/>\n"

def border (y : Float) := line ⟨746,y⟩ ⟨1354,y⟩ rule 1.5

def save (id title subtitle left right a b c d : String) : IO Unit := do
  let name := s!"notes/figures/physics/{id}.svg"
  let svg := "<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 1400 740' " ++
    "width='1400' height='740' font-family='Helvetica,Arial,sans-serif' role='img'>\n" ++
    s!"<title>{title} · {subtitle}</title><desc>{a} {b} {c} {d}</desc>\n" ++
    "<!-- Apache 2.0 · Eric Vergo and OpenAI GPT-6.3 Astra -->\n" ++
    box 0 0 1400 740 "#fff" ++ box 0 0 700 740 navy ++
    label 44 54 ("DISK ORBITS     /     " ++ (id.take 2).toString) cyan 17 true ++
    label 44 102 title "#fff" 35 true ++
    label 746 54 "PROOF DIAGRAM" teal 17 true ++ label 746 102 subtitle ink 35 true ++
    left ++ right ++ line ⟨44,620⟩ ⟨656,620⟩ "#365366" 1.5 ++ border 620 ++
    label 44 662 a gold 21 true ++ label 44 698 b ice 19 ++
    label 746 662 c ink 21 true ++ label 746 698 d gray 19 ++ "</svg>\n"
  IO.FS.writeFile name svg

structure View where
  x : Float
  y : Float
  zoom : Float

def View.point (v : View) (p : P) : P := ⟨v.x + v.zoom*p.x, v.y - v.zoom*p.y⟩
def View.atZ (v : View) (z : Z) := v.point (project z)

def points (pts : Array P) (color : String) (w : Float) := Id.run do
  let mut s := s!"<path stroke='{color}' stroke-width='{px w}' stroke-linecap='round' d='"
  for p in pts do
    s := s ++ "M" ++ xy p ++ "h0"
  return s ++ "'/>\n"

def disks (v : View) (r : Price) (color := "#55718a") :=
  String.join ([-unit,unit].map fun c ↦ dot (v.atZ c) (v.zoom * rad r) "none" color)

def field (v : View) (r : Price) (pts : Array Z) (color := "#73b8c9") (size := 3.2) :=
  disks v r ++ points (pts.map v.atZ) color size

def radiusPlate (pts : Array Z) : IO Unit := do
  let v : View := ⟨350,362,99⟩
  let mut right := ""
  for r in [(4,0),patch,critical,(5,0)], i in [:4] do
    let y := 186 + f i * 106
    let a := (cloud r 16).size
    let b := (cloud r 32).size
    let c := (cloud r 48).size
    let expected := [(71,71,71),(415,1561,3181),(415,1561,3181),(615,2463,6017)]
    requireTest ((a,b,c) == expected[i]!) s!"unexpected orbit counts for {r}"
    IO.println s!"Radius² {r} depth 16/32/48 = {a}/{b}/{c}"
    let color := if i == 2 then teal else gray
    right := right ++ label 746 y (["2","√(79 − 46φ)","√(3 + φ)","√5"][i]!) color 22 true ++
      label 746 (y+29) (["below","fan bound","critical","above"][i]!) gray 17
    for n in [a,b,c], j in [:3] do
      let x := 963 + 148 * f j
      right := right ++ label x y (toString n) ink 24 true "middle" ++
        box (x-57) (y+17) 114 9 "#e0e9eb" ++ box (x-57) (y+17) (114 * f n / 6017) 9 color
    right := right ++ border (y+52)
  let heads := label 746 141 "RADIUS" gray 16 true ++
    label 963 141 "16 letters" teal 18 true "middle" ++
    label 1111 141 "32 letters" teal 18 true "middle" ++
    label 1259 141 "48 letters" teal 18 true "middle"
  save "01-radius" "The orbit of zero" "What changes with radius?"
    (field v patch pts cyan 4.1 ++ dot (v.atZ zero) 5 gold)
    (heads ++ right ++ label 746 593 "Each bar counts distinct endpoints up to that depth." gray 19)
    "1,561 endpoints within 32 letters at the fan bound"
    "The gold point is zero. Circles mark the two disk tests."
    "The two middle counts agree at each depth shown."
    "The orbit is infinite at √(3 + φ) and √5, finite below √(3 + φ)."

/-- Draw normalized tiles in the original orientation and mark the common vertex. -/
def tileView (f : Fan) (x y side : Float) : View :=
  let pts := (f.pairs.flatMap fun (i,j) ↦
    [f.c, f.c + ray f.k i, f.c + ray f.k i + ray f.k j]).map project
  let zoom := side / (project (ray f.k 2)).y
  let mid := fun values : List Float ↦ (values.min?.get! + values.max?.get!) / 2
  ⟨x - zoom*mid (pts.map P.x), y + zoom*mid (pts.map P.y), zoom⟩

def tiles (fan : Fan) (v : View) (dark := false) (numbered := false) := Id.run do
  let mut s := ""
  let c := v.atZ fan.c
  let edge := if dark then "#fff" else ink
  for (i,j) in fan.pairs do
    let a := v.atZ (fan.c + ray fan.k i)
    let b := v.atZ (fan.c + ray fan.k j)
    let d := v.atZ (fan.c + ray fan.k i + ray fan.k j)
    let color := if [1,4].contains (gap i j) then gold else cyan
    let alpha := if dark then "0.35" else "0.8"
    s := s ++ s!"<path d='M{xy c}L{xy a}L{xy d}L{xy b}Z' fill='{color}' " ++
      s!"fill-opacity='{alpha}' stroke='{edge}' stroke-width='2'/>\n"
  for (i,j) in fan.pairs do
    let a := v.atZ (fan.c + ray fan.k i)
    let d := v.atZ (fan.c + ray fan.k i + ray fan.k j)
    s := s ++ dot a 3.4 edge ++ dot d 3.4 edge
    if numbered then
      let t := if dark then 1.19 else 0.74
      s := s ++ label (c.x+t*(a.x-c.x)) (c.y+t*(a.y-c.y)+7) (toString i) edge 21 true "middle"
  return s ++ dot c 6 (if dark then gold else clay) edge

def fanPlate (pts : Array Z) : IO Unit := do
  let v : View := ⟨350,364,99⟩
  let mut right := ""
  for fan in fans, i in [:6] do
    let x := 839 + 211*f (i%3)
    let y := 230 + 219*f (i/3)
    right := right ++ tiles fan (tileView fan x y 58) ++
      label x (y+112) s!"{fan.name}   /   k = {fan.k}" ink 20 true "middle"
  right := right ++ box 822 581 22 15 gold ++ label 855 595 "Thin" gray 18 ++
    box 1003 581 22 15 cyan ++ label 1036 595 "Thick" gray 18 ++
    dot ⟨1186,588⟩ 6 clay ++ label 1204 595 "Center" gray 18
  save "02-fans" "Fan A in the orbit" "Six matched fans"
    (field v patch pts "#42778e" 3.6 ++ tiles fans.head! v true true) right
    "Ray 0 starts at 18°. Each step adds 36°."
    "White vertices have disk words. Edges join endpoints."
    "Each diagram uses the same printed side length."
    "In the orbit, increasing k by one divides the side length by φ."
  for fan in fans.tail do
    let t := tileView fan 1050 354 146
    let c := fan.c
    let h := [1,2,3,4].find? (matched fan) |>.get!
    let gaps := fan.pairs.map fun (i,j) ↦ 36*gap i j
    let angles := String.intercalate "   ·   " (gaps.map fun a ↦ s!"{a}°")
    let mut proof := tiles fan t
    for i in fan.rays do
      let a := t.atZ (c + ray fan.k i)
      let b := t.atZ c
      let p : P := ⟨0.64*a.x + 0.36*b.x, 0.64*a.y + 0.36*b.y⟩
      proof := proof ++ dot p 15 "#fff" ink 1.2 ++ label p.x (p.y+7) (toString i) ink 20 true "middle"
    save s!"02-fan-{fan.name}" s!"Fan {fan.name} in the orbit" s!"Ray indices at scale k = {fan.k}"
      (field v patch pts "#42778e" 3.6 ++ tiles fan v true) proof
      s!"Center in the root basis    ({c.a}, {c.b}, {c.c}, {c.d})"
      "Gold marks the center. White dots mark other vertices."
      s!"Angles    {angles}"
      s!"Central index {h} passes every shared edge test."

def controlPlate (pts : Array Z) : IO Unit := do
  let v : View := ⟨350,362,99⟩
  let mut right := ""
  for i in [:2] do
    let x := 889 + f i * 318
    let t := tileView control x 265 95
    let a := t.atZ (ray 1 (4+i))
    let c := t.atZ zero
    right := right ++ tiles control t ++ line a c clay 6 ++ dot a 6 clay ++
      label x 433 s!"Index {2+i}    /    ray {4+i}" clay 21 true "middle"
  right := right ++ border 471 ++ label 746 511 "36° on one side, 108° on the other" ink 24 true ++
    label 746 550 "The red seam requires two acute or two obtuse angles." gray 20 ++
    label 746 584 "Each possible central index forces a different conflict." gray 20
  save "03-control" "A failed match" "Which seam breaks?"
    (field v patch pts "#42778e" 3.6 ++ tiles control v true true) right
    "All nine vertices pass the disk tests."
    "The same orbit and side length also support fan A."
    "Even rays raise the index. Odd rays lower it."
    "Indices 1 and 4 would leave the allowed range of 1 through 4."

/-- Recover short witnesses by following the breadth-first order backwards. -/
def witness (pts : Array Z) (z : Z) : IO String := do
  let mut p := z
  let mut w := ""
  for _ in [:32] do
    if p == zero then break
    for q in pts do
      let some l := "abAB".toList.find? (fun l ↦ fits (q - center l) patch && move q l == p) |
        continue
      p := q
      w := String.singleton l ++ w
      break
  requireTest (p == zero && (← replay w patch) == z) "control path"
  return w

def reportControl (pts : Array Z) : IO Unit := do
  for (i,j) in control.pairs do
    let a := ray 1 i
    let b := ray 1 j
    IO.println s!"{i},{j} {← witness pts a} {← witness pts (a+b)} {repr a} {repr (a+b)}"

def clip (id shape content : String) :=
  s!"<clipPath id='{id}'>{shape}</clipPath><g clip-path='url(#{id})'>{content}</g>\n"

def boundaryPlate : IO Unit := do
  let w := "babABA"
  let centers := tests w
  let p := (← replay "abaBAB" critical chord)
  requireTest ((← replay w critical p) == chord && p == ray 1 0 - chord) "inverse chord"
  let costs := centers.map fun z ↦ sq (p-z)
  requireTest (costs == #[(41,-25),(25,-13),(11,-5),(5,-3),critical,critical]) "contacts"
  let u : View := ⟨375,354,58⟩
  let v : View := ⟨1166,362,132⟩
  let mut left := ""
  let mut right := ""
  let mut fill := box 0 0 1400 740 "#c5f1e9"
  for z in centers, i in [:6] do
    let a := u.atZ z
    let b := v.atZ z
    let color := if i < 4 then "#578798" else if i == 4 then gold else coral
    left := left ++ dot a (u.zoom * rad critical) "none" color 2 ++ dot a 4 color
    fill := clip s!"disk{i}" (dot b (v.zoom * rad critical) "black") fill
    right := right ++ dot b (v.zoom * rad critical) "none"
      (if i < 4 then "#9bafb9" else if i == 4 then "#bf7602" else clay) (if i < 4 then 1.5 else 3)
    if i ≥ 4 then
      right := right ++ dot b 5 ink ++ line b (v.atZ p) ink 1.8 ++
        label (b.x-12) (b.y+7) s!"C{i+1}" ink 21 true "end"
  left := left ++ dot (u.atZ p) 6 "#fff" navy ++ label 49 169 "babABA" ice 25 true
  let a := v.atZ p
  right := clip "window" (box 746 126 608 411 "black")
    (box 746 126 608 411 "#f4f8f9" ++ fill ++ right ++ dot a 6 navy ++
    label (a.x+11) (a.y-7) "p" ink 24 true ++
    box 763 481 102 36 "#c5f1e9" ++ label 789 506 "valid" teal 20 true) ++
    label 746 581 "Cᵢ = inverse of the first i − 1 moves applied to center i" gray 19
  save "04-pullback" "Six tests in one plane" "A boundary inside the disks"
    left right "Gold and coral mark the last two tests."
    "The white seed lies on both circles at the critical radius."
    "The shaded region passes all six tests."
    "Both final tests are tight at p. The first four are strict."

def spinPlate (pts : Array Z) : IO Unit := do
  let v : View := ⟨350,344,93⟩
  let mut left := field v critical pts "#395e77" 3.1
  let mut z := zero
  for _ in [:5] do
    let y := move z 'a'
    left := left ++ line (v.atZ z) (v.atZ y) cyan 3 ++ dot (v.atZ z) 5 cyan
    z := y
  let cp := v.atZ (-unit)
  left := left ++ dot cp 5 gold ++ label (cp.x-5) (cp.y+27) "−1" ice 18 true "middle" ++
    label 250 186 "Plane" cyan 21 true "middle" ++ label 489 186 "Spin phase" gold 21 true "middle"
  let t : View := ⟨491,344,95⟩
  left := left ++ dot ⟨491,344⟩ 95 navy "#5a7088" ++
    "<path d='M586,344 A95,95 0 0,1 396,344' fill='none' stroke='#ffcd70' stroke-width='3'/>"
  for i in [:6] do
    let ang := f i * 0.6283185307179586
    left := left ++ dot (t.point ⟨ang.cos,-ang.sin⟩) 5 gold
  left := left ++ label 571 320 "+1" gold 18 true "middle" ++
    label 410 320 "−1" gold 18 true "middle" ++ label 352 321 "0" ice 19 true "middle" ++
    label 350 586 "Five active a turns about the left center" ice 20 true "middle"
  let mut right := label 746 158 "WORD" gray 17 true ++ label 985 158 "NET TURNS" gray 17 true ++
    label 1238 158 "SIGN" gray 17 true ++ border 174
  for (w,e,sign) in [("AABAB","−5","−1"),("ababb","+5","−1"),("abaBAB","0","+1")], i in [:3] do
    let y := 216+f i*51
    right := right ++ label 746 y w ink 24 true ++ label 1029 y e ink 23 false "middle" ++
      label 1259 y sign (if i == 2 then teal else clay) 24 true "middle"
  right := right ++ border 348 ++ label 746 397 "After N returns from phase x" ink 24 true ++
    label 746 445 "Wrap count    m = floor(x + N / φ)" gray 22 ++
    label 746 492 "Order five      (−1) raised to N − m" teal 22 true ++
    label 746 539 "Order ten       +1 on every branch" gray 22 ++
    label 746 582 "The cover sends (m, N) to (−5m + 2N, N)." gray 20
  save "05-spin" "One turn, two outcomes" "Signs of the three returns"
    left right "The point returns to zero. Its spinor changes sign."
    "Each clockwise move contributes a half-angle of −36°."
    "The cover preserves the parity of N − m."
    "These signs use the continuous lift from the identity."

def bits (x y : Float) (word : String) (width : Float) (dark := true) := Id.run do
  let mut s := ""
  for c in word.toList, i in [:word.length] do
    let a := x + width*f i
    let color := if c == '0' then gold else cyan
    s := s ++ box a y (width-3) (width-3) (if dark then color else "#e6eff2") ++
      label (a+width/2-1) (y+width*0.66) (String.singleton c) ink
        (if width > 40 then 24 else 17) true "middle"
  return s

def codePlate : IO Unit := do
  let mut left := ""
  for s in seeds, j in [:2] do
    let x := 85 + f j * 300
    left := left ++ label (x+108) 158 (if j == 0 then "x = 1/10" else "x = 1/5") ice 21 true "middle"
    for row in windows s 6, i in [:6] do
      let y := 184 + f i * 45
      left := left ++ bits x y row 36
      if i == 0 then left := left ++ dot ⟨x-13,y+16⟩ 4 gold
    left := left ++ label (x+108) 482 "3 zeros   /   3 ones" ice 18 false "middle"
  left := left ++ label 350 540 "Cyclic triples in either column" cyan 21 true "middle" ++
    label 350 582 "001       010       011       100       101       110" ice 22 true "middle"
  let mut right := label 746 159 "Repeat each bit 3 times, then double the period." gray 21 ++
    label 746 204 "7 lost sites" teal 24 true ++ label 1354 204 "recoverable" teal 20 true "end"
  for i in [:12] do
    let x := 748 + 50*f i
    right := right ++ box x 230 46 40 (if i%2 == 0 then "#dfeaec" else rule)
    for j in [:3] do
      let k := 3*i+j
      let a := x + 15*f j
      right := right ++ box a 236 13 28 (if 2 ≤ k && k ≤ 8 then teal else "#fff")
  right := right ++ label 746 312 "At most three blocks are touched. A full copy of" gray 20 ++
    label 746 341 "every block remains elsewhere on the ring." gray 20 ++ border 370 ++
    label 746 414 "8 lost sites" clay 24 true ++ label 1354 414 "information leaks" clay 20 true "end" ++
    bits 746 444 "01110001" 48 false ++ label 746 541 "Probability for the first record" gray 20 ++
    label 1345 541 "1 / 18" ink 23 true "end" ++
    label 746 582 "Probability for the second record" gray 20 ++ label 1345 582 "0" ink 23 true "end"
  save "06-records" "Two records, six shifts" "How long a loss is safe?"
    left right "Gold dots identify the two disk records."
    "Each column encodes one basis state with equal amplitudes."
    "For 12m sites, the sharp burst limit is 2m + 1."
    "The decoder knows the lost positions. Here m = 3."

/-- Deduplicate rounded display pixels after checking every prefix. -/
def bin (v : View) (pts : Array P) : Array P := Id.run do
  let mut seen : Std.HashSet (UInt64 × UInt64) := ∅
  let mut dots := #[]
  for p in pts do
    let a := v.point p
    let key := (a.x.round.toUInt64, a.y.round.toUInt64)
    if !seen.contains key then
      seen := seen.insert key
      dots := dots.push a
  return dots

def sevenPlate : IO Unit := do
  let (p,q) ← sevenData
  let mut left := ""
  for pts in [p,q], i in [:2] do
    let color := if i == 0 then cyan else gold
    let x := 187 + f i * 326
    let v : View := ⟨x,359,187⟩
    let peak := v.point pts[19402+i]!
    left := left ++ dot ⟨x,359⟩ (v.zoom * 0.811787388531) "none" "#68859b" ++
      points (bin v pts) color 1.8 ++ dot peak 5 color navy ++
      label x (if i == 0 then 177 else 554) (if i == 0 then "19,402" else "19,403")
        color 21 true "middle"
  let b : P := ⟨1013,337⟩
  let c : P := ⟨1086,337⟩
  let right := dot b 198 "#e8f4f1" teal 2 ++ dot c 113 "#fff" clay 2 ++
    line b c ink ++ dot b 5 teal ++ dot c 5 clay ++
    label 1006 367 "b" teal 22 true ++ label 1080 367 "c" clay 22 true ++
    line c ⟨1086,224⟩ clay ++ label 1103 296 "R |c|" clay 20 true ++
    line b ⟨815,337⟩ teal ++ label 855 316 "r / 2 − s" teal 21 true ++
    label 1013 495 "available offsets" teal 18 true "middle" ++
    label 1354 161 "Schematic" gray 17 false "end" ++
    label 1050 589 "R |c| + |c − b| ≤ r / 2 − s" ink 25 true "middle"
  save "07-seven" "Two order-seven walks" "Fitting the model disk"
    left right "58,470 switches in cyan, 59,472 in gold"
    "The labels locate the farthest shifted point of each walk."
    "The new upper bound is 1.623576155885."
    "The diagram enlarges the gap between the two centers."

/-- Exact floor of k/φ + t/10 for nonnegative k and 0 ≤ t < 10. -/
def wraps (k t : Nat) : Int :=
  ((List.range (k+1)).filter (fun n ↦
    fits zero (Int.ofNat t - 10*(Int.ofNat k + Int.ofNat n), 10*Int.ofNat k))).length - (1 : Int)

def stepCount (upper : Bool) (k : Int) : Int :=
  if k < 0 then -wraps k.natAbs 0 - (if upper then 0 else 1)
  else wraps k.natAbs 0 + (if upper && k != 0 then 1 else 0)

def seamPlate : IO Unit := do
  for t in [1,2], s in seeds do
    let record := String.join ((List.range 6).map fun i ↦ toString (wraps (i+1) t - wraps i t))
    requireTest (record == s) "wrap record"
  let v : View := ⟨350,358,98⟩
  let mut left := field v critical (cloud critical 32 (-chord)) "#477d92" 3.4
  left := left ++ line (v.atZ (-chord)) (v.atZ chord) cyan 3
  let mut z := -chord
  for i in [:13] do
    let m := wraps i 0
    let y := (List.range i).foldl (fun p _ ↦ p + ray 1 0) (-chord)
    let target := (List.range m.toNat).foldl (fun p _ ↦ p - chord - chord) y
    requireTest (target == z) "seam return"
    left := left ++ dot (v.atZ z) 5 gold navy
    let w := if wraps (i+1) 0 > m then "abaBAB"
      else if fits zero (2 + 2*m + 2*Int.ofNat i, -(1 + 2*Int.ofNat i)) then "AABAB"
      else "ababb"
    z ← replay w critical z
  left := left ++ dot (v.atZ chord) 5 navy cyan 2 ++
    label 216 432 "−E" gold 22 true ++ label 464 305 "E" cyan 22 true
  let mut right := label 746 169 "Site" gray 20 true ++ label 746 235 "Floor" ink 20 true ++
    label 746 305 "Ceiling" ink 20 true
  for i in [:10] do
    let k := Int.ofNat i - 5
    let x := 852 + f i * 49
    let special := k == -1 || k == 0
    let a := stepCount false (k+1) - stepCount false k
    let b := stepCount true (k+1) - stepCount true k
    requireTest ((a != b) == special) "seam bits"
    right := right ++ label (x+21) 169 (toString k) gray 18 false "middle" ++
      box x 199 43 48 (if special then gold else "#e6eff2") ++
      box x 269 43 48 (if special then gold else "#e6eff2") ++
      label (x+21) 231 (toString a) ink 22 true "middle" ++
      label (x+21) 301 (toString b) ink 22 true "middle"
  right := right ++ border 366 ++ label 746 422 "Only −1 and 0 differ" ink 25 true ++
    label 746 471 "At every nonzero k, rounding k / φ up adds one" gray 21 ++
    label 746 506 "to its floor. The extra ones cancel in successive" gray 21 ++
    label 746 541 "differences except at the two steps touching zero." gray 21
  save "08-seam" "Returns at the seam" "Two sites carry the difference"
    left right "The return interval includes −E and excludes E."
    "Gold marks the start and the first twelve returns from −E."
    "Erasing both sites hides the endpoint choice."
    "The ceiling record enters as a limit from below at phase 1."

/-- In coordinates centered on the common vertex, the first perimeter
corner corresponds to the original left generator. -/
def exteriorCenters : IO (Array Z) := do
  let unitStep := fun j ↦ (List.range j).foldl (fun x _ ↦ ccw x) (unit + unit)
  let tip := fun j ↦ unitStep j - unitStep (j+1)
  let a := tip 0
  let b := tip 1
  let c := tip 2
  let d := tip 3
  let rim := [a+b, b, b+c, c, c+d, d, d+a, a]
  let bridges := [b + unitStep 0, unitStep 1, c + unitStep 1, unitStep 2,
    d + unitStep 2, d + unitStep 0, a + unitStep 3, unitStep 0]
  let expected := (rim.zip bridges).flatMap (fun (p,q) ↦ [p,q]) ++ [zero]
  let runs := [(1,4),(2,1),(4,4),(2,1),(4,4),(3,1),(3,4),(3,4)]
  let letters := runs.flatMap fun (u,v) ↦ List.replicate u 'a' ++ List.replicate v 'b'
  let origin := -unit - (a+b)
  let actual := (tests (String.ofList (letters ++ ['a']))).map (· - origin)
  let lengths := runs.flatMap (fun (u,v) ↦ [u,v]) ++ [1]
  let full := (expected.zip lengths).flatMap fun (z,n) ↦ List.replicate n z
  requireTest (actual.toList == full && expected.eraseDups.length == 17) "exterior tests"
  IO.println s!"Exterior walk: {actual.size} turns, 17 distinct transported centers."
  return expected.toArray

def dilate (n : Int) (z : Z) : Z := ⟨n*z.a, n*z.b, n*z.c, n*z.d⟩

/-- A cell with side vectors 1/n and ζ/n is either outside the target disk by
the triangle inequality, inside one earlier open disk by convexity, or subdivided.
Coordinates here are multiplied by n. -/
def coverCell (obstacles : Array Z) (n i j : Int) : Nat → IO Nat
  | 0 => throw (IO.userError s!"unresolved exterior cell ({i},{j})/{n}")
  | depth+1 => do
    let v : Z := ⟨i,j,0,0⟩
    if !fits v (3*n^2 + 10*n + 4, n^2) then return 0
    let corners := [v, v+unit, v+ccw unit, v+unit+ccw unit]
    if obstacles.any (fun p ↦ corners.all fun z ↦
        let d := z - dilate n p
        fits d (3*n^2, n^2) && sq d != (3*n^2, n^2)) then return 1
    let mut count := 0
    for u in [2*i,2*i+1] do
      for w in [2*j,2*j+1] do
        count := count + (← coverCell obstacles (2*n) u w depth)
    return count

def checkCover (cs : Array Z) : IO Unit := do
  for k in [15,16] do
    let obstacles := (cs.extract 0 15).map (· - cs[k]!)
    let mut count := 0
    for i in [:6] do
      for j in [:6] do
        count := count + (← coverCell obstacles 1 (Int.ofNat i - 3) (Int.ofNat j - 3) 12)
    IO.println s!"Disk {k+1}: {count} cells strictly inside earlier disks."

def exteriorPlate : IO Unit := do
  let cs ← exteriorCenters
  checkCover cs
  let v : View := ⟨340,390,58.5⟩
  let t : View := ⟨1044,385,39⟩
  let mut left := ""
  for i in [0,4,8,12] do
    let c := v.atZ zero
    let a := v.atZ cs[(i+14)%16]!
    let b := v.atZ cs[i]!
    let d := v.atZ cs[i+2]!
    let color := if i == 12 then gold else cyan
    left := left ++ s!"<path d='M{xy c}L{xy a}L{xy b}L{xy d}Z' fill='{color}' " ++
      "fill-opacity='0.16' stroke='#618294' stroke-width='1.5'/>\n"
  for i in [:8] do
    let a := v.atZ cs[2*i]!
    let b := v.atZ cs[2*i+1]!
    let d := v.atZ cs[2*i+2]!
    left := left ++ line a d (if i == 7 then coral else cyan) 3.3 ++
      s!"<path d='M{xy a}L{xy b}L{xy d}' stroke='{gold}' stroke-dasharray='6 5' " ++
      "stroke-width='1.9' fill='none'/>\n"
  let mut right := ""
  for z in cs, i in [:17] do
    let a := v.atZ z
    let color := if i ≥ 15 then coral else if i%2 == 0 then cyan else gold
    left := left ++ dot a 15 color navy 2 ++
      label a.x (a.y+6) (toString (i+1)) navy 17 true "middle"
    if i < 15 then
      right := right ++ dot (t.atZ z) (t.zoom * rad critical) "#d1eee9"
  for z in cs, i in [:17] do
    let a := t.atZ z
    if i < 15 then
      right := right ++ dot a (t.zoom * rad critical) "none" "#8cbfb9" 1 ++ dot a 4 teal
    else
      right := right ++ dot a (t.zoom * rad critical) "none" clay 3
  for i in [15,16] do
    let a := t.atZ cs[i]!
    right := right ++ dot a 15 clay "#fff" ++
      label a.x (a.y+6) (toString (i+1)) "#fff" 17 true "middle"
  save "09-exterior" "Exterior tests on fan A" "Two hidden disks"
    left right "Follow the solid edges from 1 to 15, then to 17."
    "Dashed paths visit the intermediate tests in gold and red."
    "All 15 earlier open disks together cover both red disks."
    "At r = √(3 + φ), even the two red circles are strictly covered."

end Plates

open Plates

def main : IO Unit := do
  checkFans
  let pts := cloud patch 32
  checkControl pts
  reportControl pts
  checkCode
  radiusPlate pts
  fanPlate pts
  controlPlate pts
  boundaryPlate
  spinPlate (cloud critical 32)
  codePlate
  sevenPlate
  seamPlate
  exteriorPlate

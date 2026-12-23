/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import Std

/-!
# What a marked return distinguishes

Run `lake env lean --run scripts/physics/MarkedReturns.lean --check` at the root.
Omit the flag to write plate 13. We count selected records by integer matrix
powers and use rational series and elimination. No orbit simulation is involved.
-/

namespace MarkedReturns

def check (ok : Bool) (why : String) : IO Unit :=
  unless ok do throw (IO.userError why)

abbrev Matrix := Array (Array Int)
abbrev Row := Array Rat

/-- Zero-based array indices. The sentinel defect row is the matrix size. -/
def edge (m : Nat) (signed := false) (row := m) (change : Int := 0) : Matrix :=
  (Array.range m).map fun i ↦ (Array.range m).map fun j ↦
    let mult := if i+j+1 < m then 2 else if i+j+1 == m then
      1 + (if i == row then change else 0) else 0
    if signed && i % 2 == 0 then -mult else mult

def mul (a b : Matrix) : Matrix :=
  a.map fun r ↦ (Array.range b.size).map fun j ↦
    (Array.range b.size).foldl (fun s k ↦ s + r[k]! * b[k]![j]!) 0

/-- Keep the diagonal for each positive power of the physical word. -/
def returns (a : Matrix) (periods : Nat) : Matrix := Id.run do
  let sq := mul a a
  let mut power := sq
  let mut rows := #[]
  for _ in [:periods] do
    rows := rows.push ((Array.range a.size).map fun i ↦ power[i]![i]!)
    power := mul power sq
  return rows

def moments (d : Matrix) (b : Nat) : Row :=
  d.map fun r ↦ (r.take b).sum - (b : Rat) * r.sum / r.size

/-- Coefficients up through degree n of tan(c t), or tan(c arctan t).
Use the first-order ODE, including the extra factor (1+t²) in the latter case. -/
def tangent (n : Nat) (c : Rat) (refine : Bool) : Row := Id.run do
  let mut f : Row := #[0]
  for k in [:n] do
    let sq := (Array.range (k+1)).foldl (fun s j ↦ s + f[j]! * f[k-j]!) 0
    let rhs := c * (sq + if k == 0 then 1 else 0)
    let correction := if refine && k ≥ 2 then ((k-1 : Nat) : Rat) * f[k-1]! else 0
    f := f.push ((rhs - correction) / (k+1 : Nat))
  return f

def product (a b : Row) : Row :=
  (Array.range a.size).map fun i ↦
    (Array.range (i+1)).foldl (fun s j ↦ s + a[j]! * b[i-j]!) 0

/-- Horner evaluation of the even series with coefficients indexed from z². -/
def substEven (data : Row) (f : Row) : Row := Id.run do
  let y := product f f
  let mut v := Array.replicate f.size (0 : Rat)
  for c in data.reverse do
    v := product y (v.modify 0 (· + c))
  return (Array.range data.size).map fun i ↦ v[2*i+2]!

def cosSeries (n : Nat) (c : Rat) : Row := Id.run do
  let mut a : Row := #[1]
  for i in [1:n+1] do
    a := a.push (-a[i-1]! * c * c / (2*i*(2*i-1) : Nat))
  return a

/-- Nonnegative integral square root, failing on any non-square input. -/
def root (x : Rat) : IO Nat := do
  let r := x.num.toNat.sqrt
  check ((r : Rat)^2 == x) s!"expected a square, got {x}"
  return r

/-- Undo an unknown nonzero common gain and return the smaller of the two cuts. -/
def identify (obs : Row) : IO (Nat × Nat × Rat) := do
  let c := substEven (obs.take 3) (tangent 6 (1/2) false)
  check (c[0]! != 0) "endpoint or zero gain"
  let s := 3 * c[1]! / c[0]!
  let t := 45 * c[2]! / (2 * c[0]!)
  let x := (3 * s - (← root (4*t - 3*s^2))) / 2
  let m ← root (s-x)
  let gap ← root (s-x-4*x)
  return (m, (m-gap)/2, 2*c[0]!/x)

def checkSeries : IO Row := do
  let clock := tangent 12 (1/2) false
  let mut reference := #[]
  for m in [2:17] do
    let d := returns (edge m) 6
    for a in [1:m] do
      let y := moments d a
      let c := substEven y clock
      let num := cosSeries 6 ((m : Rat) - 2*a)
      let den := cosSeries 6 m
      check (product (#[1] ++ c.map (4 * ·)) den == num) s!"cosine fraction {m}, {a}"
      for gain in [(13 : Rat), -7/3] do
        let ans ← identify (y.map (gain * ·))
        check (ans == (m, min a (m-a), gain)) s!"gain reconstruction {m}, {a}"
      if m % 4 == 0 && a == m/4 then
        let quarter := substEven y (tangent 12 (1/(2*m : Nat)) false)
        if m == 4 then reference := quarter
        check (quarter == reference && quarter.take 2 == #[3/32,19/512]) "quarter cut"
        IO.println s!"M = {m}, quarter moments {y.take 3}"
    for k in [2:5] do
      if k*m ≤ 16 then
        let fine := returns (edge (k*m)) 6
        for a in [1:m] do
          check (substEven (moments d a) (tangent 12 k true) == moments fine (k*a))
            s!"integer refinement {m}, {a}, {k}"
  let a := (moments (returns (edge 13) 3) 5).map (13 * ·)
  let b := (moments (returns (edge 14) 3) 1).map (40 * ·)
  check (a.take 2 == b.take 2 && a[2]! != b[2]!) "gain collision"
  IO.println s!"Gained moments {a} versus {b}. Calibrated quarter {reference}."
  return reference

/-- The two angular samples have opposite phases ±uπ/M. Compare angles in
units of π, using only residues to check the conditioning interval. -/
def checkAngles : IO Unit := do
  let mut count := 0
  for m in [3:65] do
    for a in [1:(m+1)/2] do
      let y := min (2*a) (m-2*a)
      let mut scale := 1
      while 4*scale*y < m do scale := 2*scale
      let u := if scale == 1 then 1 else scale+1
      let x := u*a % m
      let r := min x (m-x)
      check (u % 2 == 1 && m ≤ 8*r && 8*r ≤ 3*m) s!"angle {m}, {a}"
      if m % 2 == 1 then
        check ((-1 : Int)^a + (-1 : Int)^(m-a) == 0) "opposite rotations at odd size"
      if m == 8 && a == 1 then
        let odd := (Array.range m).map fun i ↦ 2*i+1
        check (odd.all fun u ↦ (u*a) % m % 2 == 1) "sharp octant"
      count := count + 1
  IO.println s!"{count} pairs admit the two angular samples."

/-- Each row corresponds to a physical period, each column to the second bin.
The first bin is allowed to range from 1 to b. -/
def gate (a : Matrix) (b : Nat) : Matrix := Id.run do
  let m := a.size
  let sq := mul a a
  let mut odd := a
  let mut out := #[]
  for _ in [:m] do
    out := out.push ((Array.range m).map fun i ↦
      (Array.range b).foldl (fun s j ↦ s + a[j]![i]! * odd[i]![j]!) 0)
    odd := mul odd sq
  return out

/-- Reduce the first m columns, retaining extra columns for the inverse. -/
def reduce (a : Array Row) (m : Nat) : Nat × Array Row := Id.run do
  let mut t := a
  let mut rank := 0
  for j in [:m] do
    let mut p := rank
    while p < t.size && t[p]![j]! == 0 do p := p + 1
    if p == t.size then continue
    let pivot := t[p]!.map (· / t[p]![j]!)
    t := (t.set! p t[rank]!).set! rank pivot
    for i in [:t.size] do
      let r := t[i]!
      if i != rank && r[j]! != 0 then
        t := t.set! i (r.zipWith (fun x y ↦ x - r[j]! * y) pivot)
    rank := rank + 1
  return (rank, t)

def absQ (x : Rat) := max x (-x)

def rational (a : Matrix) : Array Row := a.map fun r ↦ r.map Rat.ofInt

def checkGates : IO (Array Nat × Row) := do
  let mut ranks := #[]
  let mut norms := #[]
  for m in [1:13] do
    let a := edge m
    let full := rational (returns a m)
    check (full == rational (gate a m)) "full gate"
    let mut row := #[]
    for b in [1:m+1] do
      let g := rational (gate a b)
      let rank := (reduce (full ++ g) m).1
      check (rank == m - ((2*b-m+1)/2 - 1)) s!"gate rank {m}, {b}"
      row := row.push rank
    if m == 8 then ranks := row
    let y := rational (gate a 1)
    let aug := (Array.range m).map fun i ↦
      y[i]! ++ (Array.replicate m (0 : Rat)).set! i 1
    let (r, t) := reduce aug m
    check (r == m) "anchor rank"
    let inv := t.map (·.drop m)
    let err := (Array.range m).map fun i ↦ if i % 2 == 0 then (1 : Rat) else -1
    let applyRow := fun (v w : Row) ↦ (v.zipWith (· * ·) w).sum
    let bad := inv.map (applyRow · err)
    check (y.map (applyRow · bad) == err) "alternating input"
    let sums := inv.map fun v ↦ (v.map absQ).sum
    check (bad.map absQ == sums && sums.back! == 2 * 4^(m-1) - 1 &&
      sums.all (· ≤ sums.back!)) s!"sharp inverse norm {m}"
    norms := norms.push sums.back!
  IO.println s!"M = 8 joint ranks {ranks}. Raw inverse norms {norms}."
  return (ranks, norms)

/-- The first row of a class records the entire multi-period signature.
Check both orientations, every prefix and both unit changes. -/
def checkDefects : IO (Array Int) := do
  let mut shifts := #[]
  for m in [2:13] do
    let ordinary := returns (edge m) 2
    let base := returns (edge m true) 8
    let sign : Int := if m % 2 == 0 then -1 else 1
    for eta in [(-1 : Int), 1] do
      let mut observed : Array (Option (Array Int)) := Array.replicate (2*m+2) none
      for i in [:m] do
        let r := m-1-i
        if i == r then continue
        let s := min i r + 1
        let delta := (returns (edge m true i eta) 8).zipWith (fun x y ↦ x.zipWith (· - ·) y) base
        for b in [:m+1] do
          let data := delta.map fun x ↦ (x.take b).sum
          let bucket := 2*b + if s ≤ min b (m-b) then 1 else 0
          if let some old := observed[bucket]! then
            check (data == old) s!"signed prefixes {m}, {i}, {b}"
          observed := observed.set! bucket (some data)
          check (data[0]! == sign * eta *
            ((if i < b then 1 else 0) + (if r < b then 1 else 0))) "period one"
        let dif := (returns (edge m false i eta) 2).zipWith (fun x y ↦ x.sum - y.sum) ordinary
        check (dif == #[2 * eta, 4 * eta * (4*(m : Int)-3 + 8*i*r) + 2*eta^2])
          "unsigned edge signature"
        if m == 8 && eta == 1 && i < r then shifts := shifts.push dif[1]!
  IO.println s!"M = 8 unsigned second-period shifts {shifts}."
  return shifts

def navy := "#091c30"
def pale := "#d8eff5"
def teal := "#74e2dc"
def gold := "#ffcd70"
def coral := "#ff9581"
def ink := "#102b40"
def green := "#007568"
def rust := "#a03f25"

def label (x y size : Nat) (color t : String) (align := "start") (bold := false) : String :=
  s!"<text x='{x}' y='{y}' font-size='{size}' fill='{color}' text-anchor='{align}' " ++
  s!"font-weight='{if bold then 700 else 400}'>{t}</text>\n"

def path (d color : String) (weight := 2) (fill := "none") : String :=
  s!"<path d='{d}' stroke='{color}' stroke-width='{weight}' fill='{fill}'/>\n"

def circle (x y r : Nat) (fill : String) (stroke := "none") (weight := 1) : String :=
  s!"<circle cx='{x}' cy='{y}' r='{r}' fill='{fill}' stroke='{stroke}' stroke-width='{weight}'/>\n"

def field (shifts : Array Int) : String := Id.run do
  let mut svg := label 44 54 17 teal "DISK ORBITS     /     13" "start" true ++
    label 44 102 35 "#fff" "Which edge changed?" "start" true ++
    label 44 143 19 pale "Signed transitions at eight bins. Each dot is one side." ++
    label 344 188 17 teal "NEXT BIN" "middle" true
  let a := edge 8 true
  for i in [:8] do
    let y := 249 + 52*i
    svg := svg ++ label 78 (y+7) 20 pale s!"{i+1}" "middle" ++
      label (162+52*i) 221 20 pale s!"{i+1}" "middle"
    for j in [:8] do
      let x := 162 + 52*j
      let n := a[i]![j]!
      let c := if n > 0 then teal else coral
      if n == 0 then continue
      if n.natAbs == 1 then
        svg := svg ++ circle x y 8 c
        if i < 2 then
          svg := svg ++ circle x y 19 "none" gold 3 ++
            label (x+32) (y+7) 20 gold (if i == 0 then "A" else "B") "start" true
      else
        svg := svg ++ circle (x-10) y 7 c ++ circle (x+10) y 7 c
  svg := svg ++ path "M54 327H594" gold ++
    label 638 334 18 gold "¼" "middle" true ++
    label 464 427 18 gold "ADD ONE SIDE" "start" true ++
    label 464 457 20 "#fff" "A or B" ++
    label 409 510 18 teal "SIGNED QUARTER" "start" true ++
    label 409 540 20 "#fff" "Same at all periods" ++
    label 343 591 18 teal "UNSIGNED TOTAL CHANGE" "start" true ++
    label 343 621 20 "#fff" s!"Period 2,   A   +{shifts[0]!}" ++
    label 520 621 20 "#fff" s!"B   +{shifts[1]!}" ++
    circle 52 682 7 coral ++ label 70 689 19 pale "Negative" ++
    circle 203 682 7 teal ++ label 221 689 19 pale "Positive" ++
    label 363 689 19 gold "Line after two source bins" ++
    path "M44 720H656" "#36566e" 1 ++
    label 44 761 20 pale "A second cut after source bin 1 separates A and B."
  return svg

def panel (c : Row) (ranks : Array Nat) (norms : Row) : String := Id.run do
  let mut svg := label 744 54 17 green "UNSIGNED RETURNS     /     QUARTER CUT" "start" true ++
    label 744 102 35 ink "One angle at two scales" "start" true ++
    label 744 143 19 ink "The two mixing phases at the quarter cut differ by a right angle." ++
    circle 856 283 92 "none" "#9cb5c4" 2 ++
    path "M752 283H963M856 179V387" "#b9cbd4" 1 ++
    path "M921 218L856 283L921 348" green 3 ++
    path "M869 270L882 283L869 296" green 2 ++
    circle 921 218 6 green ++ circle 921 348 6 green ++
    label 937 211 18 green "+π/4" "start" true ++
    label 937 364 18 green "−π/4" "start" true ++
    label 1014 211 18 green "CALIBRATED MOMENTS" "start" true ++
    label 1014 248 23 ink s!"C₂ = {c[0]!}" "start" true ++
    label 1162 248 23 ink s!"C₄ = {c[1]!}" "start" true ++
    label 1014 295 19 ink "Odd residues" ++ label 1014 326 19 ink "Sign of χ₋₈" ++
    label 1014 367 21 rust "L(3, χ₋₈) = 3π³ / (64√2)" "start" true ++
    path "M744 410H1356" "#b9cbd4" 1 ++
    label 744 451 18 green "RAW MOMENTS AND RECOVERY ERROR" "start" true
  for i in [:4] do
    let x := 1168 + 43*i
    svg := svg ++ label x 295 19 ink s!"{2*i+1}" "middle" ++
      label x 326 21 ink (if i < 2 then "+" else "−") "middle" true
  for (x,t) in [(779,"Bins"),(897,"Δ₂"),(1006,"Δ₄"),(1210,"Anchor amplification")] do
    svg := svg ++ label x 491 19 ink t "middle" true
  for (y,m) in [(531,4),(568,8)] do
    let v := moments (returns (edge m) 2) (m/4)
    svg := svg ++ label 779 y 22 ink s!"{m}" "middle" ++
      label 897 y 22 ink s!"{v[0]!}" "middle" ++ label 1006 y 22 ink s!"{v[1]!}" "middle" ++
      label 1210 y 22 rust s!"{norms[m-1]!} ×" "middle" true
  svg := svg ++ path "M744 598H1356" "#b9cbd4" 1 ++
    label 744 638 18 green "PROFILE RECOVERY WITH TWO LISTS AT EIGHT BINS" "start" true ++
    label 744 685 19 ink "Gate width" ++ label 744 728 19 ink "Joint rank"
  for i in [:8] do
    let x := 922 + 57*i
    svg := svg ++ label x 685 19 ink s!"{i+1}" "middle" ++
      label x 728 23 (if ranks[i]! == 8 then green else rust) s!"{ranks[i]!}" "middle" true
  return svg ++ label 744 772 18 ink "Widths 1 through 5 recover all eight weights with exact data."

def plate (c : Row) (ranks : Array Nat) (norms : Row) (shifts : Array Int) : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 1400 804' width='1400' height='804' " ++
  "font-family='Helvetica,Arial,sans-serif' role='img' aria-labelledby='title desc'>\n" ++
  "<title id='title'>Which edge changed?</title>\n" ++
  "<desc id='desc'>Adding a side on edge one to eight or two to seven gives equal signed " ++
  "quarter counts. The unsigned second totals separate them. Four and eight bins give the " ++
  "same calibrated moments but different sensitivity to errors in the anchored scan.</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo and OpenAI GPT-6.3 Astra -->\n" ++
  "<rect width='1400' height='804' fill='#fff'/><rect width='700' height='804' fill='#091c30'/>\n" ++
  field shifts ++ panel c ranks norms ++ "</svg>\n"

end MarkedReturns

open MarkedReturns

def main (args : List String) : IO Unit := do
  check (args == [] || args == ["--check"]) "usage: MarkedReturns.lean [--check]"
  let c ← checkSeries
  checkAngles
  let (ranks, norms) ← checkGates
  let shifts ← checkDefects
  let svg := plate c ranks norms shifts
  let file := "notes/figures/physics/13-marked-returns.svg"
  if args.isEmpty then
    IO.FS.writeFile file svg
    IO.println s!"Wrote {file}"
  else
    check ((← IO.FS.readFile file) == svg) "plate 13 differs"
    IO.println "Plate 13 matches."

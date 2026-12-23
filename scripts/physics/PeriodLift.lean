/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
import Std

/-!
# A periodic readout and the loss of its unit control

Run `lake env lean --run scripts/physics/PeriodLift.lean` from the repository root.
All tests use integers. Common normalization factors are cleared in each comparison.
The optional `--check` compares the rendered SVG with the stored plate without writing.
-/

namespace PeriodLift

def check (ok : Bool) (why : String) : IO Unit :=
  unless ok do throw (IO.userError why)

/-- Coefficients on the five powers of a primitive fifth root, without reduction.
An inverse disk turn cyclically shifts the displacement by one. -/
def history (n : Nat) : IO Nat := do
  let mut z := Array.replicate 5 (0 : Int)
  let mut exponent := 0
  for _ in [:n] do
    for (c, k) in [((-1 : Int), 2), (1, 5)] do
      for j in [:5] do
        let offset := z.modify 0 (· - c)
        check (offset == (Array.replicate 5 0).set! j (-c)) s!"rim test {n}, {c}, {j}"
        z := ((Array.range 5).map fun i ↦ offset[(i + 4) % 5]!).modify 0 (· + c)
      check (z == Array.replicate 5 0) "loop endpoint"
      exponent := (exponent + k) % 6
  return exponent

def units (q : Nat) := (Array.range q).filter fun u ↦ u.gcd q == 1

def inverse (q u : Nat) := ((units q).find? fun v ↦ u * v % q == 1 % q).get!

abbrev Row := Array Nat

def marker (q r : Nat) : Row := (Array.range q).map fun n ↦ if n == r then 1 else 0

def branch (a : Row) (u : Nat) : Row :=
  (Array.range a.size).map fun n ↦ a[u * n % a.size]!

def gram (a b : Row) : Nat := (a.zip b).foldl (fun s (x,y) ↦ s + x*y) 0

def liftRow (a : Row) (Q : Nat) : Row := (Array.range Q).map fun n ↦ a[n % a.size]!

/-- Test the preparation on every basis vector. Include moduli where inversion matters.
Check the two branch destinations of every computational matrix unit after reduction,
as well as the residue and control fibre counts that normalize the preparation. -/
def checkLift (q Q : Nat) : IO Unit := do
  let small := units q
  let large := units Q
  for v in small do
    check ((large.filter (· % q == v)).size * small.size == large.size) s!"control {q} to {Q}"
  for u in large do
    let v := u % q
    check (small.contains v) "reduced unit"
    let dest := inverse Q u
    let base := inverse q v
    for x in [:Q] do
      check (branch (marker Q x) u == marker Q (dest*x%Q)) s!"inverse choice {Q}, {u}, {x}"
      for y in [:Q] do
        check ((dest*x%Q%q, dest*y%Q%q) == (base*x%q, base*y%q)) "channel endpoints"
    for x in [:q] do
      let a := marker q x
      check (branch (liftRow a Q) u == liftRow (branch a v) Q) "lift intertwining"
      for y in [:q] do
        check (gram (liftRow a Q) (liftRow (marker q y) Q) * q ==
          Q * gram a (marker q y)) "residue normalization"

/-- The two rows are orthogonal. The cleared control Gram matrix is a scalar identity. -/
def prepare (a : Row) : IO (Array Row) := do
  let rows := (units a.size).map (branch a)
  check (rows.size == 2 && gram a a > 0) "expected two branches and a nonzero input"
  for i in [:2] do
    for j in [:2] do
      check (gram rows[i]! rows[j]! == if i == j then gram a a else 0) "control Gram"
  return rows

/-- Each entry is the residue label for this syndrome and output bit.
The sentinel 6 is an empty slot. -/
abbrev Decoder := Array (Array Nat)

def standard : Decoder := #[#[1,2], #[5,4], #[0,6], #[3,6]]
def parity : Decoder := #[#[1,4], #[5,2], #[0,6], #[3,6]]

def amp (d : Decoder) (row : Row) (e k : Nat) : Nat := row[d[e]![k]!]?.getD 0

/-- Trace out only the syndrome. Keep both branch indices free. -/
def cross (d : Decoder) (a b : Row) (k l : Nat) : Nat :=
  (Array.range d.size).foldl (fun s e ↦ s + amp d a e k * amp d b e l) 0

def checkDecoder (sites : Array Nat) (d : Decoder) (good : Bool) : IO Unit := do
  check (sites.size == 2 && sites.all (· < 6)) "expected two residue markers"
  check (d.all fun row ↦ row.size == 2 && row.all (· ≤ 6)) "decoder slots"
  for x in [:6] do check (d.flatten.count x == 1) "isometry on all six sites"
  let rows ← sites.mapM fun x ↦ prepare (marker 6 x)
  for i in [:2] do
    for j in [:2] do
      for k in [:2] do
        for l in [:2] do
          let mut total := 0
          for u in [:2] do
            for v in [:2] do
              let c := cross d rows[i]![u]! rows[j]![v]! k l
              if good then
                check (c == if i == k && j == l && u == v then 1 else 0) "coherent branches"
              if u == v then total := total + c
          let target := if i == k && j == l && (good || i == j) then 2 else 0
          check (total == target) s!"erased channel at {i}, {j}, {k}, {l}"

/-- Twice the compression of the projection onto repeated period-three data. -/
def oldGram (sites : Array Nat) :=
  sites.map fun i ↦ sites.map fun j ↦ if i % 3 == j % 3 then 1 else 0

/-- For the two-unit moduli, a fixed point contributes only to the even space.
A transposed pair contributes one dimension of each sign. -/
def dimensions (q : Nat) :=
  let fixed := ((Array.range q).filter fun x ↦ 2*x % q == 0).size
  #[(q+fixed)/2, (q-fixed)/2]

/-- Count ordered pairs whose two branch families are mutually orthonormal.
This tests computational markers only, without a superposition search. -/
def countPairs (q : Nat) : Nat := Id.run do
  let mut count := 0
  for i in [:q] do
    for j in [:q] do
      let family := #[i,j].flatMap fun x ↦ (units q).map (branch (marker q x))
      if family.toList.eraseDups.length == family.size then count := count + 1
  return count

def experiment : IO (Array Row) := do
  check (dimensions 3 == #[2,1] && dimensions 6 == #[4,2]) "sign dimensions"
  let counts := #[3,5,6,10].map countPairs
  check (counts == #[0,0,8,32]) "ordered marker pairs"
  IO.println s!"Ordered pairs at 3, 5, 6, 10: {counts}."
  check (inverse 5 2 == 3 && branch (marker 5 1) 2 == marker 5 3) "orientation control"
  let mut lifts := 0
  for Q in [1:25] do
    for q in [1:Q+1] do
      if Q % q == 0 then
        checkLift q Q
        lifts := lifts + 1
  check (lifts == 84) "period pair count"
  IO.println s!"{lifts} period pairs through 24 passed, including unit inverses."
  check ((← history 0) == 0) "empty history"
  let mut phases := #[]
  for n in [1:7] do phases := phases.push (← history n)
  check (phases == #[1,2,3,4,5,0]) "history phases"
  let observed := (Array.range 6).map fun r ↦ if phases[(r+5)%6]! % 3 == 1 then 1 else 0
  let a := marker 3 1
  check (observed == liftRow a 6) "readout from histories"
  let small ← prepare a
  let large ← prepare observed
  check (large == small.map (liftRow · 6)) "repeated marker"
  -- The two period-three markers give identical mixtures despite their opposite order.
  check ((← prepare (marker 3 2)) == small.reverse) "period-three collision"
  IO.println s!"History exponents {phases}. Rows {small} lift to {large}."
  checkDecoder #[1,2] standard true
  checkDecoder #[1,4] parity true
  checkDecoder #[1,2] parity false
  check (oldGram #[1,2] == #[#[1,0],#[0,1]]) "constant old mass"
  check (oldGram #[1,4] == #[#[1,1],#[1,1]]) "one repeated direction"
  IO.println "Each matched decoder passes 64 branch entries. The mismatched decoder dephases."
  return large

namespace Plate

def navy := "#091c30"
def ice := "#d8eff5"
def cyan := "#74e2dc"
def gold := "#ffcd70"
def ink := "#142940"
def gray := "#455e71"
def teal := "#006d6a"
def clay := "#ae3d28"

def label (x y : Nat) (s colour : String) (size := 20) (bold := false)
    (anchor := "start") : String :=
  let weight := if bold then 700 else 400
  s!"<text x='{x}' y='{y}' fill='{colour}' font-size='{size}' " ++
    s!"font-weight='{weight}' text-anchor='{anchor}'>{s}</text>\n"

def mid (x y : Nat) (s colour : String) (size := 20) (bold := false) : String :=
  label x y s colour size bold "middle"

def rect (x y w h : Nat) (fill : String) (r := 0) :=
  s!"<rect x='{x}' y='{y}' width='{w}' height='{h}' rx='{r}' fill='{fill}'/>\n"

def line (x y x' y' : Nat) (colour : String) :=
  s!"<path d='M{x} {y}L{x'} {y'}' stroke='{colour}' stroke-width='2'/>\n"

/-- Sampled vertices on a circle of display radius 80, up to rounding. -/
def wheel (x : Nat) (colour : String) (flip : Bool) :=
  let sign := if flip then "-1" else "1"
  s!"<g transform='translate({x} 234) scale({sign} {sign})' fill='{colour}'>\n" ++
    s!"<circle r='80' fill-opacity='.06' stroke='{colour}' stroke-width='2'/>\n" ++
    s!"<path d='M80 0L25 -76L-65 -47L-65 47L25 76Z' fill='none' stroke='{colour}' " ++
    "stroke-opacity='.55' stroke-dasharray='4 4'/>\n" ++
    "<path d='M9 -86L-8 -80L9 -74Z'/>\n" ++
    "<circle cx='25' cy='-76' r='5'/><circle cx='-65' cy='-47' r='5'/>\n" ++
    "<circle cx='25' cy='76' r='5'/><circle cx='-65' cy='47' r='5'/>\n</g>\n"

def data (rows : Array Row) : String := Id.run do
  let mut s := label 44 54 "DISK ORBITS     /     11" cyan 17 true ++
    label 44 102 "One readout, two periods" "#fff" 35 true ++
    wheel 270 cyan false ++ wheel 430 gold true ++
    mid 270 244 "+2" cyan 30 true ++ mid 430 244 "+5" gold 30 true ++
    "<circle cx='350' cy='234' r='6' fill='#fff'/>\n" ++
    mid 119 226 "Left loop" cyan 20 true ++ mid 119 254 "5 turns" ice ++
    mid 581 226 "Right loop" gold 20 true ++ mid 581 254 "5 turns" ice ++
    mid 350 359 "Together they add 1 modulo 6. Read 1 at residues 1 and 4." ice ++
    line 44 390 656 390 "#365366" ++ label 44 432 "Residue" ice 19 true ++
    line 379 405 379 585 "#55718a"
  for n in [:6] do
    let x := 169 + 80*n + 20*(n/3)
    s := s ++ mid x 432 (toString n) ice
    for i in [:2] do
      let y := 477 + 69*i
      let val := rows[i]![n]!
      let colour := if i == 0 then cyan else gold
      if n == 0 then s := s ++ label 44 (y+9) s!"u = {(units 6)[i]!}" colour 24 true
      s := s ++ rect (x-34) (y-25) 68 52 (if val == 1 then colour else "#173651") 6 ++
        mid x (y+9) (toString val) (if val == 1 then navy else "#98b3c6") 25 true
  return s ++ line 44 620 656 620 "#365366" ++
    label 44 662 "Each row repeats its first three entries." gold 21 true ++
    label 44 698 "The rows are orthogonal. Both Schmidt weights stay at 1/2." ice 19

def proof : String := Id.run do
  let mut s := label 746 54 "PROOF DIAGRAM" teal 17 true ++
    label 746 102 "Where the qubit fits" ink 35 true ++
    label 746 164 "Residue space" gray 19 true ++
    mid 1067 164 "Even under −1" gray 19 true ++ mid 1265 164 "Odd under −1" gray 19 true
  for i in [:2] do
    let y := 212 + i*59
    s := s ++ label 746 (y+7) (if i == 0 then "Period 3 repeated" else "All of period 6") ink
    for j in [:2] do
      let count := (dimensions (3*(i+1)))[j]!
      let x := 1067 + j*198
      for k in [:count] do
        s := s ++ rect (x-19*count+38*k+3) (y-15) 32 30
          (if k < 2-j then teal else clay) 4
  s := s ++ label 746 325 "Each square is one dimension." gray 19 ++
    label 1037 325 "Two odd directions enable the qubit." clay 17 true ++
    line 746 352 1354 352 "#cfdbdf" ++
    label 746 393 "Keep the bit" ink 22 true ++ mid 1025 393 "0" teal 23 true ++
    mid 1130 393 "1" clay 23 true ++ mid 1280 393 "Discard" gray 19 true
  for i in [:2] do
    let y := 443 + i*68
    s := s ++ label 746 (y+8) s!"Unit {(units 6)[i]!}" ink 21 ++
      line 843 y 937 y gray ++ s!"<path d='M934 {y-6}L944 {y}L934 {y+6}Z' fill='{gray}'/>\n" ++
      rect 965 (y-26) 225 52 "#edf4f5" 8 ++ mid 1280 (y+7) s!"row {i}" gray
    for j in [:2] do
      s := s ++ mid (1025+105*j) (y+9) (toString standard[i]![j]!)
        (if j == 0 then teal else clay) 27 true
  return s ++ mid 1050 585 "Both bits in a branch leave the same row label." ink 21 ++
    line 746 620 1354 620 "#cfdbdf" ++
    label 746 662 "Relabel the residue into a bit and a row coherently." ink 21 true ++
    label 746 698 "Erasing the unit and discarding the row preserves coherence." gray 19

def svg (rows : Array Row) :=
  "<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 1400 740' width='1400' height='740' " ++
  "font-family='Helvetica,Arial,sans-serif' role='img' aria-labelledby='title desc'>\n" ++
  "<title id='title'>Repeating a readout and enlarging the code</title>\n" ++
  "<desc id='desc'>Two fivefold loops add one modulo six. A period-three marker gives " ++
  "two repeated orthogonal rows. Allowing all six inputs doubles the two sector dimensions " ++
  "from two and one to four and two. Decode residues one and five as bit zero, two and four " ++
  "as bit one. On code inputs, the discarded row records only the unit.</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol -->\n" ++
  rect 0 0 1400 740 "#fff" ++ rect 0 0 700 740 navy ++ data rows ++ proof ++ "</svg>\n"

end Plate

end PeriodLift

def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["--check"] do
    throw (IO.userError "Usage: lean --run scripts/physics/PeriodLift.lean [--check]")
  let file := "notes/figures/physics/11-period-lift.svg"
  let svg := PeriodLift.Plate.svg (← PeriodLift.experiment)
  if args.isEmpty then
    IO.FS.writeFile file svg
  else
    PeriodLift.check ((← IO.FS.readFile file) == svg) "plate mismatch"

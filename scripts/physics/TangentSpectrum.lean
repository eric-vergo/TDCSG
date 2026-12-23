/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import Std

/-!
# From tangent disk turns to cyclic triangle volumes

Run `lake env lean --run scripts/physics/TangentSpectrum.lean --check` at the project root.
Omit the flag to regenerate plate 12. The integer tests use no floating point.
The physical replay is numerical, with a fresh starting point for each two-block word.
See `notes/proofs/physics-tangent-spectrum.md` for bounds and conventions.
-/

namespace TangentSpectrum

def check (ok : Bool) (why : String) : IO Unit :=
  unless ok do throw (IO.userError why)

/-- Count alternating permutations by inserting the last rank into a shorter row. -/
def zigzag (n : Nat) : Nat := Id.run do
  let mut counts := #[1]
  for k in [1:n] do
    let row := counts
    counts := (Array.range (k + 1)).map fun j ↦
      (Array.range k).foldl (fun s i ↦
        if (i < j) == (k % 2 == 1) then s + row[i]! else s) 0
  return counts.sum

def factorial (n : Nat) := (Array.range n).foldl (fun a b ↦ a * (b + 1)) 1

/-- Trace list for degrees 0 to p. Sum each initial segment once, reverse,
then apply the optional sign on the row. Indices in arrays start at zero. -/
def traces (m p : Nat) (signed : Bool) : Array Int := Id.run do
  let mut tr := Array.replicate (p + 1) 0
  for i in [:m] do
    let mut col := (Array.replicate m (0 : Int)).set! i 1
    for k in [:p+1] do
      tr := tr.modify k (· + col[i]!)
      let mut s := 0
      let mut next := #[]
      for j in [:m] do
        s := s + col[j]!
        next := next.push (if signed && (m-j) % 2 == 1 then -s else s)
      col := next.reverse
  return tr

/-- Independent calculation of the even signed traces from the tridiagonal determinant.
Use -z Q'(z) / Q(z) for Q(z) = det(I - z L²). -/
def spinTraces (m k : Nat) : Array Int := Id.run do
  let mut prev := (Array.replicate (k + 1) (0 : Int)).set! 0 1
  let mut q := prev
  for _ in [:m] do
    let mut next := prev
    for j in [1:k+1] do
      next := next.modify j (· + if m % 2 == 0 then q[j-1]! else -q[j-1]!)
    prev := q
    q := next
  let mut tr := #[Int.ofNat m]
  for j in [1:k+1] do
    let mut s := -(Int.ofNat j) * q[j]!
    for i in [1:j] do s := s - q[i]! * tr[j-i]!
    tr := tr.push s
  return tr

def exactTest : IO Unit := do
  let pMax := 18
  let mesh := #[1,2,3,4,5,6,7,8,11,12,16,21,32,47,64,97]
  let nums := (Array.range pMax).map zigzag
  check (nums.extract 0 10 == #[1,1,1,2,5,16,61,272,1385,7936]) "Euler zigzag numbers"
  for m in mesh do
    let lower := traces (m-1) pMax false
    let upper := traces m pMax false
    let spin := traces m pMax true
    let even := spinTraces m (pMax/2)
    for p in [1:pMax+1] do
      let den := Int.ofNat (2 * factorial (p-1))
      let goal := Int.ofNat (nums[p-1]! * m^p)
      check (den * lower[p]! ≤ goal && goal ≤ den * upper[p]!) s!"bracket at {m},{p}"
      check (upper[p]! - lower[p]! ≤ Int.ofNat (p * m^(p-1))) s!"mesh gap at {m},{p}"
      check (spin[p]!.natAbs ≤ upper[p]!.natAbs) s!"signed count at {m},{p}"
      if p % 2 == 0 then
        check (spin[p]! == even[p/2]!) s!"spin recurrence at {m},{p}"
    if m == 6 then
      check (upper[2]! == 21 && spin[2]! == -3) "plate two-step counts"
      IO.println s!"H₆ and L₆ traces, p = 1 to 8: {upper.extract 1 9}, {spin.extract 1 9}"
  -- On either parity the (k-1)st difference at stride two isolates the leading term.
  for k in [2:10] do
    for m in [1:11] do
      let mut row := (Array.range k).map fun i ↦ (spinTraces (m + 2*i) k)[k]!
      for _ in [1:k] do
        let a := row
        row := (Array.range (a.size-1)).map fun i ↦ a[i+1]! - a[i]!
      let top := Int.ofNat (k * 2^(k-1))
      check (4 * row[0]! == if (m+1)*(k+1) % 2 == 0 then top else -top)
        s!"signed leading coefficient at {m},{k}"
  IO.println <| s!"{mesh.size*pMax} exact volume brackets, {mesh.size*(pMax/2)} spin traces, " ++
    "80 leading coefficients passed."

/-- Cartesian coordinates relative to the midpoint, in physical units. -/
abbrev Point := Float × Float
abbrev Symbol := Nat × Bool

def realOfNat (n : Nat) : Float := n.toUInt64.toFloat

def tau : Float := 6.283185307179586

def width (n : Nat) := 1 / realOfNat (4096 * n^3)

def exchange (z : Point) : Point := (-z.1, -z.2)

def error (z w : Point) := max (z.1-w.1).abs (z.2-w.2).abs

def angle (z : Point) := Float.atan2 z.2 (0.5+z.1) / tau

def logOdds (x : Float) := Float.log ((1-x)/x)

/-- Intersect two circles using the offset from the tangent point. -/
def intersect (h x y : Float) (above : Bool) : Point :=
  let a := logOdds x
  let b := logOdds y
  let d := h*(a-b)/2
  let height := Float.sqrt (h*(a+b)/2 - d*d)
  (d, if above then height else -height)

def cyclePoints (h : Float) (xs : Array Float) (code : Array Symbol) :=
  (Array.range code.size).map fun i ↦
    intersect h xs[i]! xs[(i+code.size-1)%code.size]! code[i]!.2

/-- Read the logistic profile again from a Cartesian point. -/
def profile (h c : Float) (z : Point) : Float :=
  let gap := (1-2*c)*z.1 + z.1*z.1 + z.2*z.2
  1 / (1 + Float.exp (gap / h))

/-- qN letters at c. The block preserves the input radius. -/
def block (n : Nat) (h c : Float) (z : Point) : Point :=
  let a := tau * realOfNat n * profile h c z
  let x := (0.5-c) + z.1
  let delta := -2 * Float.sin (a/2) * Float.sin (a/2)
  (z.1 + delta*x - Float.sin a*z.2, Float.sin a*x + Float.cos a*z.2)

structure Replay where
  points : Array Point
  stepError : Float
  wordError : Float

/-- Solve cyclically, then check winding, side, half-step, and the actual word
about 0 and 1, without an intervening reset inside the word. -/
def replay (n : Nat) (code : Array Symbol) : IO Replay := do
  let h := width n
  let p := code.size
  check (n ≥ 3 && p > 0) "empty cycle or small exponent"
  for i in [:p] do
    let a := code[i]!.1
    check (1 ≤ a && a + code[(i+1)%p]!.1 < n) s!"illegal code {code}"
  let windings := code.map fun v ↦ realOfNat v.1
  let mut xs := windings.map (· / realOfNat n)
  for _ in [:16] do
    let zs := cyclePoints h xs code
    xs := (Array.range p).map fun i ↦
      (windings[i]! + angle (exchange zs[(i+1)%p]!) - angle zs[i]!) / realOfNat n
  let zs := cyclePoints h xs code
  let mut step := 0.0
  let mut word := 0.0
  for i in [:p] do
    let z := zs[i]!
    let w := exchange zs[(i+1)%p]!
    let x := realOfNat n * profile h 0 z
    check ((z.2 > 0) == code[i]!.2 && (x-windings[i]!).abs < 0.25) "side or box"
    check ((x - angle w + angle z - windings[i]!).abs < 1e-12) "winding residual"
    let u := block n h 0 z
    let v := block n h 1 u
    let e := error u w
    let f := error v zs[(i+2)%p]!
    check (e < 1e-12 && f < 1e-8) s!"replay at {n},{code},{i}: {e}, {f}"
    step := max step e
    word := max word f
  return ⟨zs, step, word⟩

def physicalTest : IO (Array Point) := do
  let mut codes := #[]
  for a in [1:7] do
    for b in [1:8-a] do
      for s in [true,false] do
        for t in [true,false] do codes := codes.push (8, #[(a,s),(b,t)])
  check (codes.size == 84) "number of marked two-step codes"
  let mut marks := #[]
  let mut step := 0.0
  let mut word := 0.0
  for (n, code) in codes ++ #[(3, #[(1,true)]), (5, #[(1,true),(2,true)]),
      (6, #[(2,false),(3,true),(1,true)]), (7, #[(1,true),(5,false),(1,false),(2,true)])] do
    let r ← replay n code
    if n == 8 && code[0]!.2 == code[1]!.2 then marks := marks.push r.points[0]!
    if (n == 8 || n == 5) && code == #[(1,true),(2,true)] then
      let z := r.points[0]!
      IO.println s!"N={n}, (1+,2+), 10⁶(z₀−1/2) = {(z.1*1e6,z.2*1e6)}"
    step := max step r.stepError
    word := max word r.wordError
  check (marks.size == 42) "same-side sample"
  IO.println <| s!"88 marked cycles. Maximum half-step error ×10¹⁵ = {step*1e15}, " ++
    s!"two-block error ×10¹² = {word*1e12}."
  return marks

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

def line (x y x' y' : Nat) (colour : String) :=
  s!"<path d='M{x} {y}L{x'} {y'}' stroke='{colour}' stroke-width='2'/>\n"

def dot (x y r : Nat) (colour border : String) :=
  s!"<circle cx='{x}' cy='{y}' r='{r}' fill='{colour}' stroke='{border}' stroke-width='2'/>\n"

def pixel (x : Float) := x.round.toUInt64.toNat

/-- Draw x_h(r) = j/8 in coordinates (Re(z) - 1/2)/h and Im(z)/√h.
The visible branch satisfies u + h u² = logOdds(j/8) - v² for the left disk. -/
def contour (j : Nat) (left : Bool) : String := Id.run do
  let h := width 8
  let level := logOdds (realOfNat j / 8)
  let colour := if left then cyan else gold
  let mut path := ""
  for i in [:101] do
    let v := (realOfNat i - 50) / 32
    let a := level - v*v
    let u := 2*a/(1 + Float.sqrt (1 + 4*h*a))
    let x := (350 + if left then 125*u else -125*u).round.toInt64
    let y := pixel (365 - 128*v)
    path := path ++ (if i == 0 then "M" else "L") ++ s!"{x} {y}"
  return s!"<path d='{path}' fill='none' stroke='{colour}' stroke-opacity='.48' " ++
    "stroke-width='1.6'/>\n"

def featured (a b : Nat) := (a == 1 && b == 4) || (a == 4 && b == 1)

def field (marks : Array Point) : String := Id.run do
  let h := width 8
  let mut s := label 44 54 "DISK ORBITS     /     12" cyan 17 true ++
    label 44 102 "A close look at tangency" "#fff" 35 true ++
    line 44 138 75 138 cyan ++ label 86 145 "Left disk" ice 19 ++
    line 208 138 239 138 gold ++ label 250 145 "Right disk" ice 19 ++
    label 474 145 "N = 8" ice 19 true ++ label 568 145 "h = 2⁻²¹" ice 19 true ++
    "<clipPath id='window'><rect x='44' y='165' width='612' height='400'/></clipPath>\n" ++
    "<g clip-path='url(#window)'>\n" ++
    "<rect x='44' y='165' width='612' height='400' fill='#0f2941'/>\n" ++
    "<path d='M44 365H656M350 165V565' stroke='#638197' stroke-dasharray='4 5'/>\n"
  for a in [1:7] do s := s ++ contour a true ++ contour a false
  let mut i := 0
  for a in [1:7] do
    for b in [1:8-a] do
      for above in [true,false] do
        let z := marks[i]!
        let x := pixel (350 + 125*z.1/h)
        let y := pixel (365 - 128*z.2/Float.sqrt h)
        let lit := above && featured a b
        if lit then s := s ++ dot x y 11 "#ce5039" "#fff"
        s := s ++ dot x y (if lit then 4 else 5) "#fff" (if lit then "#ce5039" else navy)
        i := i+1
  return s ++ "</g>\n" ++
    label 44 598 "Zoom from 1/2 by 1/h horizontally and 1/√h vertically." ice 19 ++
    line 44 620 656 620 "#365366" ++
    label 44 662 "42 returns with matching side labels" gold 21 true ++
    label 44 698 "The marked pair swaps winding labels 1 and 4 at each step." ice 19

def proof : String := Id.run do
  let mut s := label 746 54 "PROOF DIAGRAM" teal 17 true ++
    label 746 102 "From a triangle to odd integers" ink 34 true ++
    "<g transform='rotate(-90 750 302)'>" ++ mid 750 302 "Previous winding / N" gray 18 true ++
    "</g>" ++
    "<path d='M783 174H1039V430H783Z' fill='#eff3f6'/>\n" ++
    "<path d='M783 174L1039 430H783Z' fill='#c8ebe6'/>\n"
  for i in [1:8] do
    let d := 32*i
    s := s ++ s!"<path d='M{783+d} 174V430M783 {430-d}H1039' stroke='#fff'/>\n"
  s := s ++ line 783 174 1039 430 teal ++ line 783 174 783 430 gray ++ line 783 430 1039 430 gray ++
    mid 769 181 "1" gray 18 ++ mid 768 449 "0" gray 18 ++ mid 1039 455 "1" gray 18 ++
    mid 911 475 "Current winding / N" gray 18 true
  for a in [1:7] do
    for b in [1:8-a] do
      let lit := featured a b
      s := s ++ dot (783+32*a) (430-32*b) (if lit then 9 else 6) (if lit then clay else teal) "#fff"
  return s ++ label 1075 192 "Allowed pairs" teal 22 true ++
    label 1075 229 "a, b ≥ 1  ·  a + b ≤ 7" ink 20 ++
    label 1075 269 "21 pairs × 4 side lists" ink 20 ++
    label 1075 300 "84 marked returns" ink 21 true ++
    line 1075 325 1354 325 "#cfdbdf" ++
    label 1075 363 "Limiting test" teal 22 true ++
    label 1075 399 "x + y &lt; 1" ink 25 true ++
    label 1075 437 "Integrate from 0 to 1 − x." gray 19 ++
    line 746 505 1354 505 "#cfdbdf" ++
    label 746 546 "Eigenvalues of the triangle kernel" gray 20 true ++
    label 746 592 "(2 / π) × (1,  −1/3,  1/5,  −1/7,  …)" teal 28 true ++
    line 746 620 1354 620 "#cfdbdf" ++
    label 746 662 "Even powers sum over odd integers without signs." ink 21 true ++
    label 746 698 "Odd powers alternate. Only even powers use full disk words." gray 19

def svg (marks : Array Point) :=
  "<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 1400 740' width='1400' height='740' " ++
  "font-family='Helvetica,Arial,sans-serif' role='img' aria-labelledby='title desc'>\n" ++
  "<title id='title'>The winding triangle at tangency</title>\n" ++
  "<desc id='desc'>Magnified fixed points of two smooth disk blocks cluster near the contact. " ++
  "The two highlighted points exchange labels one and four. Twenty-one winding pairs, each " ++
  "with four choices of sides, fit below the diagonal. The limiting kernel integrates up to " ++
  "one minus x. Its eigenvalues alternate in sign and decay like reciprocal odd integers.</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo and OpenAI GPT-6.3 Astra -->\n" ++
  "<rect width='1400' height='740' fill='#fff'/><rect width='700' height='740' fill='#091c30'/>\n" ++
  field marks ++ proof ++ "</svg>\n"

end Plate

end TangentSpectrum

def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["--check"] do
    throw (IO.userError "Usage: lean --run scripts/physics/TangentSpectrum.lean [--check]")
  TangentSpectrum.exactTest
  let svg := TangentSpectrum.Plate.svg (← TangentSpectrum.physicalTest)
  let file := "notes/figures/physics/12-tangent-spectrum.svg"
  if args.isEmpty then
    IO.FS.writeFile file svg
  else
    TangentSpectrum.check ((← IO.FS.readFile file) == svg) "plate mismatch"

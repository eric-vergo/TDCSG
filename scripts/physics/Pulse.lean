/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
import Init

/-! Check the finite pulse experiment independently of the proof library and draw plate 18. -/

namespace PulsePlate

abbrev Row := Array Int
abbrev Grid := Array Row

def check (p : Bool) (msg : String) : IO Unit :=
  unless p do throw (IO.userError msg)

def square (n : Nat) (f : Nat → Nat → Int) : Grid :=
  (Array.range n).map fun i ↦ (Array.range n).map (f i)

/-- Fraction-free elimination with row pivoting. -/
def det (A : Grid) : Int := Id.run do
  let mut a := A
  let mut sign := 1
  let mut prev := 1
  for k in [:A.size] do
    let mut t := k
    while t < A.size && a[t]![k]! == 0 do
      t := t + 1
    if t == A.size then return 0
    if k != t then
      a := a.swapIfInBounds k t
      sign := -sign
    let u := a[k]!
    for i in [k+1:A.size] do
      let mut v := a[i]!
      for j in [k+1:A.size] do
        let num := v[j]! * u[k]! - v[k]! * u[j]!
        if num % prev != 0 then panic! "inexact division"
        v := v.set! j (num / prev)
      a := a.set! i v
    prev := u[k]!
  return sign * prev

def edge (s : Row) : Row :=
  (Array.range s.size).map fun i ↦ s[i]! * (1 - s[(i+s.size-1)%s.size]!)

def delay (e : Row) (n : Nat) := square e.size fun i j ↦ e[(i+n*j)%e.size]!

def transpose (a : Grid) := square a.size fun i j ↦ a[j]![i]!

def product (a b : Grid) := square a.size fun i j ↦
  (Array.range a.size).foldl (fun z k ↦ z + a[i]![k]! * b[k]![j]!) 0

def read (s : Row) (n : Nat) : Grid :=
  let e := edge s
  product (transpose (delay e 1)) (delay e n)

def restrict (a : Grid) (d : Nat) :=
  square d fun i j ↦ a[i*(a.size/d)]![j*(a.size/d)]!

def foldEight (a : Grid) :=
  square 5 fun i j ↦ a[i]![j]! + if i == 0 || i == 4 then 0 else a[8-i]![j]!

def legendre (p a : Nat) : Int :=
  if a % p == 0 then 0 else if (Array.range p).any (fun x ↦ x*x%p == a%p) then 1 else -1

/-- Independent sign oracle by trial division and square enumeration. -/
def expected (n a : Nat) : Int := Id.run do
  if Nat.gcd n a != 1 then return 0
  if n%4 == 0 then return if a%4 == 1 then 1 else -1
  if n%2 == 0 then return 1
  let mut k := n
  let mut v : Int := 1
  for p in [3:n+1] do
    while k%p == 0 do
      v := v * legendre p a
      k := k / p
  return v

def checkRecovery (d : Row) : IO Unit := do
  let n := d.size
  let idx := Array.range n
  let w := idx.map fun j ↦ Int.ofNat ((j+3)^2 % 11)
  let r := idx.map fun i ↦ idx.foldl (fun z j ↦ z + d[(i+j)%n]! * w[j]!) 0
  for i in idx do
    let v := idx.foldl (fun z j ↦ z + d[(i+j)%n]! * r[j]!) 0
    check (v + w.foldl (· + ·) 0 == (n : Int) * w[i]!) "translated mass inverse"

def test (s : Row) : IO Row := do
  let n := s.size
  let idx := Array.range n
  let e := edge s
  let base := det (delay e 1)
  let length := (s.foldl (· + ·) 0).toNat
  check (base.natAbs == 1 && e.foldl (· + ·) 0 == 1) "edge"
  let raw := det (delay s 1)
  check (raw.natAbs == if Nat.gcd n length == 1 then length else 0) "raw determinant"
  let t := idx.map (read s)
  let d := t.map det
  for j in idx do
    check (d[j]! == expected n j && d[j]! * base == det (delay e j)) "Lerch"
    check (t[j]! == square n fun a b ↦ if a == j*b%n then 1 else 0) "matched column"
    if n ≤ 9 then
      for m in idx do
        check (product t[j]! t[m]! == t[(j*m)%n]!) "composition"
    if n == 24 then
      let odd := det (restrict t[j]! 3)
      let four := det (restrict t[j]! 4)
      let eight := det (foldEight (restrict t[j]! 8))
      check (odd == legendre 3 j && four == expected 4 j) "subgroup"
      let χ : Int := #[0,1,0,-1,0,-1,0,1][j%8]!
      check (eight == χ && four * eight == #[0,1,0,1,0,-1,0,-1][j%8]!) "fold"
      check (odd * eight == #[0,1,0,0,0,1,0,1,0,0,0,1,0,-1,0,0,0,-1,0,-1,0,0,0,-1][j]!)
        "primitive sign modulo 24"
  for b in idx do
    for a in [1,n-1] do
      let u := idx.map fun i ↦ s[(b+a*i)%n]!
      check (read u 3 == t[3%n]!) "time origin or direction"
  if [3,5,7,11,13].contains n then checkRecovery d
  IO.println s!"N={n}  bits={s}  raw det={raw}  signs={d}"
  return d

structure Point where
  x : Float
  y : Float
deriving Inhabited

def tau : Float := 6.283185307179586

/-- The coordinate origin is the left centre. The right centre is at two. -/
def orbit (n : Nat) (rho start : Float) (rate : Float := 1) : Array Point :=
  (Array.range n).map fun j ↦
    let a := tau * (start - j.toFloat * rate) / n.toFloat
    ⟨rho * Float.cos a, rho * Float.sin a⟩

def dist (z : Point) (c : Float) := Float.sqrt ((z.x-c)^2 + z.y^2)

def flag (r : Float) (v : Array Point) : Row :=
  v.map fun z ↦ if dist z 2 < r then 1 else 0

def seven := orbit 7 1.5 2

def experiment : IO Unit := do
  for (n,r,rho,j) in [(5,2.0,1.5,0.0),(7,2,1.5,2),(8,2,1,1.5),(7,1.5,0.52,0),
      (7,2.7,0.72,3.5),(24,2,1.5,0)] do
    let v := orbit n rho j
    for z in v do
      check (dist z 0 < r && Float.abs (dist z 2 - r) > 0.001) "rim"
    let s := flag r v
    let d ← test s
    if n == 5 then check (d == #[0,1,-1,-1,1]) "pentagon"
    if n == 7 then check (d == #[0,1,1,-1,1,-1,-1]) "heptagon"
    if n == 8 then check (det (delay s 1) == 0) "singular raw table"
  for n in [3:16] do
    let _ ← test ((Array.range n).map fun i ↦ if i < n/2 then 1 else 0)
  let s := flag 2 seven
  check (s == #[0,1,1,1,0,0,0]) "plotted bits"
  check (flag 2 (orbit 7 1.5 2 0.99) == s) "small rate loss"
  check (flag 2 (orbit 7 1.5 2.07 0.99) == s) "second block"
  check (flag 2 (orbit 7 1.5 2.7 0.99) != s) "phase drift"
  check (det (read #[1,0,1,0,1,0] 1) == 0) "aliased record"

def fixed (x : Float) (digits : Nat := 3) : String :=
  let s := toString x
  let fields := s.splitOn "."
  match fields with
  | a :: b :: _ => a ++ "." ++ String.ofList (b.toList.take digits)
  | _ => s

def navy := "#091c30"
def ink := "#142c3c"
def aqua := "#65dfd7"
def gold := "#ffd283"
def ice := "#bcd6e4"
def teal := "#087c78"
def rule := "#c7d9df"

def label (x y : Nat) (body color : String) (size : Nat := 19)
    (strong : Bool := false) (anchor : String := "start") : String :=
  let w := if strong then "700" else "400"
  s!"<text x='{x}' y='{y}' fill='{color}' font-size='{size}' font-weight='{w}' text-anchor='{anchor}'>{body}</text>
"

def line (x₀ y₀ x₁ y₁ : Nat) (color : String) : String :=
  s!"<line x1='{x₀}' y1='{y₀}' x2='{x₁}' y2='{y₁}' stroke='{color}' stroke-width='1.5'/>
"

def dot (x y r : Float) (color : String) : String :=
  s!"<circle cx='{fixed x 2}' cy='{fixed y 2}' r='{r}' fill='{color}'/>
"


def rect (x y width height r : Nat) (fill : String) :=
  s!"<rect x='{x}' y='{y}' width='{width}' height='{height}' rx='{r}' fill='{fill}'/>\n"

def field : String := Id.run do
  let mut body := label 44 54 "18    /    ONE BINARY RECORD" aqua 17 true ++
    label 44 103 "Seven left turns, one rise" "#fff" 34 true ++
    label 44 145 "Both radii equal 2. The orbit has radius 1.5." ice 19 ++
    "<circle cx='245' cy='383' r='210' fill='#112e49' stroke='#53768d'/>\n" ++
    "<circle cx='455' cy='383' r='210' fill='#65dfd7' fill-opacity='.12' stroke='#48b6b0'/>\n" ++
    "<circle cx='245' cy='383' r='157.5' fill='none' stroke='#a2bad1' stroke-width='1.6'/>\n" ++
    "<path d='M 290 232 l -14 -10 l -4 14 Z' fill='#fff'/>\n" ++
    label 220 408 "−1" ice 17 true "middle" ++ label 481 408 "+1" ice 17 true "middle" ++
    label 511 298 "Right disk" aqua 18 true ++ label 511 326 "Flag = 1" ice 17
  for x in [245,455] do
    body := body ++ line (x-6) 383 (x+6) 383 "#fff" ++ line x 377 x 389 "#fff"
  let s := flag 2 seven
  let e := edge s
  body := body ++ label 44 636 "Tick" ice 17 true ++ label 44 681 "Inside" aqua 17 true ++
    label 44 726 "Rise" gold 17 true
  for i in [:7] do
    let z := seven[i]!
    let x := 245 + 105*z.x
    let y := 383 - 105*z.y
    let color := if s[i]! == 1 then aqua else ice
    let atX := 166 + 76*i
    if e[i]! == 1 then
      body := body ++ dot x y 24 gold ++ rect (atX-25) 696 50 41 7 gold
    body := body ++ dot x y 18 navy ++ dot x y 15 color ++
      label x.round.toUInt64.toNat (y.round.toUInt64.toNat+6) (toString i) navy 17 true "middle" ++
      label atX 636 (toString i) ice 17 false "middle" ++
      label atX 681 (toString s[i]!) color 21 true "middle" ++
      label atX 725 (toString e[i]!) (if e[i]! == 1 then navy else ice) 21 true "middle"
  return body

def grid (x : Nat) (a : Grid) (name color : String) : String := Id.run do
  let mut b := label (x+77) 209 name color 22 true "middle"
  for j in [:7] do
    b := b ++ label (x+j*22+10) 242 (toString j) ink 13 false "middle" ++
      label (x-13) (268+j*22) (toString j) ink 13 false "middle"
    for i in [:7] do
      b := b ++ rect (x+j*22) (253+i*22) 20 20 3
        (if a[i]![j]! == 1 then color else "#e3edf1")
  let col := if x == 762 then 6 else 2
  let row := if x == 1202 then 6 else 2
  b := b ++ s!"<rect x='{x+col*22}' y='{253+row*22}' width='20' height='20' rx='3' " ++
    "fill='none' stroke='#e19510' stroke-width='3'/>\n"
  return b

def proof : String := Id.run do
  let s := flag 2 seven
  let e := edge s
  let mut b := label 744 54 "PROOF DIAGRAM    /    STRIDE 3" teal 17 true ++
    label 744 103 "Match the pulse rows" ink 34 true ++
    label 744 145 "Column j starts at tick j or 3j. Read down for seven ticks." ink 19 ++
    grid 762 (delay e 1) "H₁" "#455da9" ++ grid 982 (delay e 3) "H₃" "#455da9" ++
    grid 1202 (read s 3) "P₃ = H₁ᵀ H₃" teal ++
    label 744 455 "In column 2 the pulse lands in row 2 of H₃." ink ++
    label 744 489 "It matches column 6 of H₁, so 3 × 2 = 6 modulo 7." ink ++
    label 744 546 "All seven determinants" ink 23 true ++
    rect 744 570 612 116 9 "#e5f3f2" ++
    label 767 612 "Stride" ink 18 true ++ label 767 660 "Sign" teal 18 true
  for j in [:7] do
    let x := 901 + j*69
    let d := det (read s j)
    b := b ++ label x 612 (toString j) ink 18 false "middle" ++
      label x 660 (if d == -1 then "−1" else toString d) teal 22 true "middle"
  return b ++ label 744 733 "Stride 3 cycles the six nonzero labels. Its sign is −1." ink 18

def plate :=
  "<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 1400 776' width='1400' height='776' " ++
  "font-family='Helvetica,Arial,sans-serif' role='img' aria-labelledby='title desc'>\n" ++
  "<title id='title'>Multiplication from one sevenfold disk flag</title>\n" ++
  "<desc id='desc'>Three visits inside the right disk give one rising edge. " ++
  "The two delay grids match to give multiplication by three modulo seven.</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol -->\n" ++
  rect 0 0 1400 776 0 "#fff" ++ rect 0 0 700 776 0 navy ++ field ++ proof ++ "</svg>\n"

end PulsePlate

open PulsePlate

def main (args : List String) : IO Unit := do
  check (args == [] || args == ["--check"]) "expected no arguments or --check"
  experiment
  let file := "notes/figures/physics/18-pulse.svg"
  if args == [] then
    IO.FS.writeFile file plate
    IO.println s!"Wrote {file}"
  else
    check ((← IO.FS.readFile file) == plate) "plate 18 differs"
    IO.println "Plate 18 matches."

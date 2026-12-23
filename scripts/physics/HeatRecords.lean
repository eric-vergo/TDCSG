/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
import Init

/-! Recreate plate 17 and test the finite records without importing the proof library. -/

namespace HeatPlate

def check (p : Bool) (s : String) : IO Unit :=
  unless p do throw (IO.userError s)

def A := #[0, 1, 4, 10, 12, 17]
def B := #[0, 1, 8, 11, 13, 17]

def sq (a b : Nat) := (max a b - min a b) ^ 2

/-- Full ordered cycles of sizes two, three and four. -/
def counts (s : Array Nat) : Array Int × Array Int × Array Int := Id.run do
  let mut r := Array.replicate 290 0
  let mut p := Array.replicate 435 0
  let mut q := Array.replicate 579 0
  for a in s do
    for b in s do
      r := r.modify (sq a b) (· + 1)
      for c in s do
        let t := sq a b + sq b c
        p := p.modify ((t + sq c a) / 2) (· + 1)
        for d in s do
          q := q.modify ((t + sq c d + sq d a) / 2) (· + 1)
  return (r, p, q)

/-- Integer interval Horner. Both endpoints share denominator `scale` after each step. -/
def bounds (c : Array Int) (a b : Int) : Int × Int := Id.run do
  let mut l := 0
  let mut h := 0
  let mut scale := 1
  for i in [:c.size] do
    scale := scale * 1000000
    let u := scale * c[c.size-1-i]!
    l := u + min (a*l) (b*l)
    h := u + max (a*h) (b*h)
  return (l, h)

def eval (c : Array Int) (x : Float) : Float :=
  c.foldr (fun a v ↦ a.toFloat + x*v) 0

def cycles : IO Unit := do
  let (r,s,t) := counts A
  let (u,v,w) := counts B
  check (r == u && r[0]! == 6 && r.foldl (· + ·) 0 == 36) "pair equality"
  check ((Array.range r.size).foldl (fun z k ↦ z + k*r[k]!.toNat) 0 == 2728) "RMS"
  check (A != B && A.reverse.map (17 - ·) != B) "reflection"
  let c := s.zipWith (· - ·) v
  check (c.all (fun i ↦ i % 6 == 0)) "triple multiplicities"
  let p := c.map (· / 6)
  let q := t.zipWith (· - ·) w
  let mut d := p
  for _ in [:3] do
    for i in [1:d.size] do
      d := d.set! i (d[i-1]! + d[i]!)
    check (d.back! == 0) "factor at one"
  check (d.foldl (· + ·) 0 == -110880 && d[13]! == 1 && d[61]! == -1) "third quotient"
  for i in [:d.size] do
    check (if i < 61 then d[i]! ≥ 0 else d[i]! ≤ 0) "single variation"
  let l := (bounds p 956807 956807).1
  let h := (bounds p 956808 956808).2
  let (lo,hi) := bounds q 956807 956808
  let m := (1000000 : Int)^p.size
  let n := (1000000 : Int)^q.size
  check (10000000*l > 5*m && 1000000*h < -2*m) "third bracket"
  check (1000*lo > -788*n && 1000*hi < -786*n) "fourth bracket"
  let mut a := 0.956807
  let mut b := 0.956808
  for _ in [:30] do
    let x := (a+b)/2
    if eval p x > 0 then a := x else b := x
  IO.println s!"Exceptional intensity {-(1364/36)*Float.log a}, fourth difference {eval q a/1296}"
  for x in [0.85, 0.95, 0.96, 0.98] do
    IO.println s!"x={x}  common purity {eval r x/36}  P {eval p x}  Q {eval q x}"

/-- Photon number zero after centering both records and fixing RMS one. -/
def vacuum : IO Unit := do
  let radii := fun (s : Array Nat) ↦ s.map fun i ↦ sq (6*i) (s.foldl (· + ·) 0)
  let a := radii A
  let b := radii B
  for j in [:3] do
    let moment := fun (s : Array Nat) ↦ s.foldl (fun z i ↦ z + i^j) 0
    check (moment a == moment b) "radial moments"
  for i in a ++ b do
    if a.contains i != b.contains i then
      let x := Int.ofNat i
      check (((x-100)*(x-2000)*(x-3000) > 0) == a.contains i) "quadratic remainder"
  let probability := fun (s : Array Nat) ↦
    (s.map fun i ↦ Float.exp (-i.toFloat/1364)).foldl (· + ·) 0 / 6
  check (probability a < probability b) "vacuum ordering"
  IO.println s!"Vacuum probabilities at intensity 1, {probability a} and {probability b}."

/-- Simon, Example 3.15, P.1, with one row rotated and the other reflected. -/
def circle : IO Unit := do
  let a := [1,3,6,7,8,9,10,11,12,14,16,17]
  let b := [0,2,3,4,5,7,8,9,10,11,13,18]
  let triple := fun (s : List Nat) i j ↦
    (s.filter fun k ↦ s.contains ((k+i)%24) && s.contains ((k+j)%24)).length
  for i in [:24] do
    for j in [:24] do
      check (triple a i j == triple b i j) "oriented triple"
  let gaps := fun (s : List Nat) ↦
    ((s.tail ++ [s.head! + 24]).zipWith (· - ·) s).foldl max 0
  check (gaps a == 8 && gaps b == 6) "cyclic gaps"
  IO.println "Order 24, all 576 oriented triple counts agree."

structure Point where
  x : Float
  y : Float
  deriving Inhabited

def Point.distSq (z w : Point) := (z.x-w.x)*(z.x-w.x) + (z.y-w.y)*(z.y-w.y)

def theta := 2 * 3.141592653589793 / 5

def Point.turn (z : Point) (e : Float) : Point :=
  let c := Float.cos theta
  let s := Float.sin theta
  ⟨e + c*(z.x-e) + s*z.y, -s*(z.x-e) + c*z.y⟩

def block : IO Unit := do
  let v : Point := ⟨2*(1-Float.cos theta), -2*Float.sin theta⟩
  let mut z : Point := ⟨-8.5*v.x,-8.5*v.y⟩
  let mut mx := 0.0
  let mut ends := #[z]
  for j in [:17] do
    for e in [(-1 : Float),1,1,1,1] do
      mx := max mx (Float.sqrt (z.distSq ⟨e,0⟩))
      z := z.turn e
    ends := ends.push z
    let k := j.toFloat-7.5
    check (z.distSq ⟨k*v.x,k*v.y⟩ < 1e-22) "translation endpoint"
  check (mx < 22) "active forward block"
  IO.println s!"ABBBB repeated 17 times, largest tested radius {mx}."
  for s in [A,B] do
    let mut r := 0.0
    for i in s do
      for j in s do
        r := r + ends[i]!.distSq ends[j]!
    check (Float.abs (r / v.distSq ⟨0,0⟩ - 2728) < 1e-8) "physical pair sum"

def seed : Point := ⟨0.35, 0.8⟩

def path (letters : List Float) : Array Point := Id.run do
  let mut z := seed
  let mut out := #[z]
  for e in letters do
    if z.distSq ⟨e,0⟩ < 2.7*2.7 then z := z.turn e
    out := out.push z
  return out

def pentagon : Array Point := path [-1,-1,-1,-1]
def mixed : Array Point := path [-1,1,-1,-1]

def table (s : Array Point) : Array Float := Id.run do
  let mut d := #[]
  for a in s do
    for b in s do
      d := d.push (a.distSq b)
  let q := d.foldl (· + ·) 0 / (2*d.size.toFloat)
  return d.map (· / q)

def average (s : Array Float) (f : Float → Float) :=
  (s.map f).foldl (· + ·) 0 / s.size.toFloat

def heat (s : Array Float) (t : Float) := average s fun d ↦ Float.exp (-t*d)

def mode (s : Array Float) (k : Nat) := average s fun d ↦ Id.run do
  let mut a := 1.0
  let mut b := 1 - d/2
  for _ in [:k] do
    let t := (2-d)*b - a
    a := b
    b := t
  return d*(3-d)*a

def samples : IO Unit := do
  for s in [pentagon,mixed] do
    let d := table s
    let r := (Array.range 9).map fun j ↦ heat d ((j.toFloat+1)/4)
    IO.println s!"Heat at j/4  {r}"
    IO.println s!"a(1)..a(5)  {(Array.range 5).map fun j ↦ mode d (j+1)}"
    for j in [1:10] do
      let t := j.toFloat/4
      let odds := average d fun z ↦
        let u := 1 / (1 + Float.exp (t*(z-1)))
        Float.exp (-t)*u/(1-u)
      check (Float.abs (heat d t - odds) < 1e-12) "odds calibration"
  let d := table pentagon
  for j in [1:41] do
    let a := if j%5 == 0 then 0 else if j%5 == 1 || j%5 == 4 then 1 else -1
    check (Float.abs (mode d j - a) < 1e-10) "pentagon character"
    for k in [1:41] do
      check (Float.abs (mode d (j*k) - mode d j * mode d k) < 1e-8) "multiplication test"
  check (Float.abs (mode (table mixed) 1 - 1) > 0.001) "nonregular prefix"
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


def X (z : Point) := 350 + 82*z.x
def Y (z : Point) := 411 - 82*z.y

def field : String := Id.run do
  let mut body := label 44 54 "17    /    FIVEFOLD DISK ORBIT" aqua 17 true ++
    label 44 103 "One word, many pair readings" "#fff" 34 true ++
    label 44 145 "Clockwise turns about −1 and +1    ·    radius 2.7" ice 19
  for x in [268,432] do
    body := body ++ s!"<circle cx='{x}' cy='411' r='221.4' fill='none' stroke='#53768d'/>\n"
  let mut z := pentagon.back!
  let mut state := 13017
  body := body ++ "<g opacity='0.68'>\n"
  for _ in [:3200] do
    state := (state*48271)%2147483647
    let c := if state < 1073741824 then (-1 : Float) else 1
    if z.distSq ⟨c,0⟩ < 2.7*2.7 then
      z := z.turn c
      body := body ++ dot (X z) (Y z) 1.85 (if c < 0 then aqua else "#679bec")
  body := body ++ "</g><polygon fill='none' stroke='#ffd283' stroke-width='2.4' points='"
  for a in pentagon do
    body := body ++ s!"{fixed (X a) 2},{fixed (Y a) 2} "
  body := body ++ "'/>\n"
  for i in [:5] do
    let a := pentagon[i]!
    body := body ++ dot (X a) (Y a) 13 navy ++ dot (X a) (Y a) 10 gold ++
      label (X a).round.toUInt64.toNat ((Y a).round.toUInt64.toNat+5) (toString i) navy 14 true "middle"
  for x in [268,432] do
    body := body ++ line (x-6) 411 (x+6) 411 "#fff" ++ line x 405 x 417 "#fff"
  return body ++ dot 51 677 5 gold ++ label 65 683 "First five visits" ice 17 ++
    dot 243 677 5 aqua ++ label 257 683 "Left turn" ice 17 ++
    dot 389 677 5 "#679bec" ++ label 403 683 "Right turn" ice 17 ++
    label 44 729 "The gold pentagon gives a(1…5) = 1, −1, −1, 1, 0." gold 21 true

def ruler (s : Array Nat) (name : String) (y : Nat) (color : String) : String := Id.run do
  let mut body := label 747 (y+6) name color 20 true ++ line 790 y 1334 y rule
  for k in [:18] do
    let x := 790+32*k
    body := body ++ line x (y-4) x (y+4) rule
    if s.contains k then
      body := body ++ dot x.toFloat y.toFloat 7 color ++
        label x (y+31) (toString k) ink 16 true "middle"
  return body

def proof : String :=
  label 744 54 "PROOF DIAGRAM    /    BLOOM’S RULERS" teal 17 true ++
  label 744 103 "One walk, two selections" ink 34 true ++
  label 744 145 "Now use radius 22. Each tick ends one more ABBBB block." ink 19 ++
  ruler A "A" 197 teal ++ ruler B "B" 270 "#455da9" ++
  label 744 352 "1    Match the fifteen pair distances" ink 22 true ++
  label 744 388 "In steps, each list gives 1 through 13, then 16 and 17." ink ++
  label 744 421 "All Gaussian readings agree at every positive width." ink ++
  label 744 479 "2    Join the edges in cycles" ink 22 true ++
  label 744 515 "With x = exp(−36λ / 1364), the third traces agree only" ink ++
  label 744 547 "once inside (0, 1). The fourth traces differ there." ink ++
  "<rect x='744' y='577' width='612' height='110' rx='9' fill='#e5f3f2'/>\n" ++
  label 1050 619 "0.956807  &lt;  x  &lt;  0.956808" teal 24 true "middle" ++
  label 1050 661 "−0.788  &lt;  6⁴ × fourth trace difference  &lt;  −0.786" teal 20 true "middle" ++
  label 744 735 "Differences use A minus B after centering and RMS scaling." ink 17

def plate : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 1400 776' width='1400' height='776' " ++
  "font-family='Helvetica,Arial,sans-serif' role='img' aria-labelledby='title desc'>\n" ++
  "<title id='title'>Pair readings and cyclic traces of selected disk visits</title>\n" ++
  "<desc id='desc'>A fivefold disk trajectory begins with a regular pentagon. " ++
  "Two selections from a separate translation walk have identical distance lists. " ++
  "Their third and fourth traces separate them jointly.</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol -->\n" ++
  "<rect width='1400' height='776' fill='#fff'/><rect width='700' height='776' fill='" ++
  navy ++ "'/>\n" ++ field ++ proof ++ "</svg>\n"

end HeatPlate

open HeatPlate

def main (args : List String) : IO Unit := do
  check (args == [] || args == ["--check"]) "expected no arguments or --check"
  cycles
  vacuum
  circle
  block
  samples
  let file := "notes/figures/physics/17-heat-records.svg"
  if args == [] then
    IO.FS.writeFile file plate
    IO.println s!"Wrote {file}"
  else
    check ((← IO.FS.readFile file) == plate) "plate 17 differs"
    IO.println "Plate 17 matches."

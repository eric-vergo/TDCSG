/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import Std

/-! Generate the paired wall plates with `lean --run scripts/WallPlates.lean`.
All membership, distance and patch comparisons use exact integer arithmetic. -/

namespace WallPlates

/-- The two coefficients of an element of ℤ[φ], in increasing order. -/
structure Gold where
  a : Int
  b : Int
  deriving BEq

instance : Add Gold := ⟨fun x y ↦ ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Sub Gold := ⟨fun x y ↦ ⟨x.a - y.a, x.b - y.b⟩⟩

def Gold.scale (x : Gold) (n : Int) : Gold := ⟨n * x.a, n * x.b⟩

def Gold.nonneg (x : Gold) : Bool :=
  let u := 2 * x.a + x.b
  let v := x.b
  if u ≥ 0 then v ≥ 0 || u^2 ≥ 5 * v^2 else v ≥ 0 && 5 * v^2 ≥ u^2

def Gold.abs (x : Gold) : Gold := if x.nonneg then x else x.scale (-1)

def Gold.le (x y : Gold) : Bool := (y - x).nonneg

abbrev Label := Array Int

def zero : Label := #[0, 0, 0, 0, 0]

def root (i : Nat) : Label :=
  (zero.set! i 1).set! ((i + 1) % 5) (-1)

def diff (a b : Label) : Label := (Array.range 5).map fun j ↦ a[j]! - b[j]!

def step (a : Label) : Label :=
  (Array.range 5).map fun j ↦ a[(j + 1) % 5]! + a[(j + 4) % 5]!

def sq (a : Label) (internal := false) : Gold := Id.run do
  let mut s := 0
  let mut u := 0
  let mut v := 0
  for i in [:5] do
    s := s + a[i]!^2
    u := u + a[i]! * a[(i + 1) % 5]!
    v := v + a[i]! * a[(i + 2) % 5]!
  return if internal then ⟨s-v, v-u⟩ else ⟨s-u, u-v⟩

def gauge (a : Label) : Gold :=
  let ta := step a
  (Array.range 5).foldl (fun g j ↦ g + (⟨-a[j]! - ta[j]!, a[j]!⟩ : Gold).abs) ⟨0, 0⟩

def fib (n : Nat) : Nat :=
  ((List.range n).foldl (fun (a,b) _ ↦ (b,a+b)) (0,1)).1

def cost (k : Nat) (a : Label) : Nat :=
  let evolved := (List.range k).foldl (fun b _ ↦ step b) a
  (evolved.foldl (fun s j ↦ s + j.natAbs) 0) / 2

def accepted (p q : Int) (a : Label) : Bool :=
  ((gauge a).scale q).le ⟨2*p, 2*p⟩

/-- Parseval gives ∑ aⱼ² ≤ 2(12²+5²)/5 < 68. -/
def candidates : Array Label := Id.run do
  let mut pts := #[zero]
  for i in [:17] do
    for j in [:17] do
      for k in [:17] do
        for l in [:17] do
          let a : Int := Int.ofNat i - 8
          let b : Int := Int.ofNat j - 8
          let c : Int := Int.ofNat k - 8
          let d : Int := Int.ofNat l - 8
          let e := -(a+b+c+d)
          if a^2+b^2+c^2+d^2+e^2 ≤ 67 && a^2+b^2+c^2+d^2+e^2 > 0 then
            let label := #[a,b,c,d,e]
            if (sq label).le ⟨144,0⟩ && (sq label true).le ⟨25,0⟩ then
              pts := pts.push label
  return pts

def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

/-- The consecutive ratios for k and k+1 bracket every subsequent ratio.
For accepted labels convexity suffices. For rejected labels the signs
at τ give one linear inequality that fails at both ends. -/
def stableAt (k : Nat) (a : Label) : Bool :=
  let ta := step a
  let ratios := [k,k+1]
  if accepted 3 2 a then
    ratios.all fun j ↦ 2 * cost j a ≤ 3 * fib (j+2)
  else
    ratios.all fun j ↦
      let numerator := Int.ofNat (fib (j-1))
      let denominator := Int.ofNat (fib j)
      let score := (Array.range 5).foldl (fun sum i ↦
        let r : Gold := ⟨-a[i]! - ta[i]!, a[i]!⟩
        let term := numerator * a[i]! - denominator * ta[i]!
        sum + if r.nonneg then term else -term) 0
      2 * score > 6 * (2 * denominator + numerator)

/-- The five oriented positive root offsets occur at this center. -/
def returns (points : Array Label) : Array Label := Id.run do
  let radius : Gold := ⟨3,-1⟩
  let patch := (Array.range 5).map root
  let mut found := #[]
  for b in points do
    if (sq b).le ⟨100,0⟩ then
      let shifted := points.filterMap fun a ↦
        let d := diff a b
        if (sq d).le radius then some d else none
      if patch.all shifted.contains then
        found := found.push b
  return found

/-! The rendering layer. -/

def tau : Float := (Float.sqrt 5 - 1) / 2
def pi : Float := 3.141592653589793
abbrev Point := Float × Float
def angle (i : Nat) := 2 * pi * i.toFloat / 5

def project (a : Label) (internal := false) : Point :=
  (Array.range 5).foldl (fun (x,y) j ↦
    let θ := angle (if internal then 2*j else j)
    (x + a[j]!.toFloat * θ.cos, y + a[j]!.toFloat * θ.sin)) (0,0)

structure View where
  x : Float
  y : Float
  scale : Float

def View.place (v : View) (z : Point) : Point := (v.x + z.1*v.scale, v.y - z.2*v.scale)

def dark := "#101c2c"
def ink := "#19334a"
def pale := "#b6c6d6"
def slate := "#52697c"
def cyan := "#85e8e1"
def teal := "#067e78"
def gold := "#ffc875"
def rust := "#9b4b18"
def pink := "#fa9aaf"
def red := "#a62d51"

def circle (x y r : Float) (style : String) : String :=
  s!"<circle cx=\"{x}\" cy=\"{y}\" r=\"{r}\" {style}/>\n"

def dot (z : Point) (r : Float) (fill : String) :=
  circle z.1 z.2 r s!"fill=\"{fill}\""

def ring (z : Point) (r : Float) (stroke : String) (width : Float := 1) :=
  circle z.1 z.2 r s!"fill=\"none\" stroke=\"{stroke}\" stroke-width=\"{width}\""

def line (a b : Point) (color : String) (width : Float := 1) (extra := "") : String :=
  s!"<line x1=\"{a.1}\" y1=\"{a.2}\" x2=\"{b.1}\" y2=\"{b.2}\" stroke=\"{color}\" stroke-width=\"{width}\" {extra}/>\n"

def label (x y : Float) (msg : String) (color := ink) (cls := "note") :=
  s!"<text x=\"{x}\" y=\"{y}\" class=\"{cls}\" fill=\"{color}\">{msg}</text>\n"

def rect (x y w h : Float) (fill : String) :=
  s!"<rect x=\"{x}\" y=\"{y}\" width=\"{w}\" height=\"{h}\" fill=\"{fill}\"/>\n"

def dots (a : Array Label) (v : View) (r : Float) (fill : String) (internal := false) :=
  String.join (a.toList.map fun p ↦ dot (v.place (project p internal)) r fill)

def badge (x y : Float) (color : String) (s : String) (font := ink) :=
  dot (x,y-5) 4 color ++ label (x+13) y s font "small"

def frame (n title subtitle proofTitle left right : String) : String :=
  "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 1200 680\" role=\"img\">\n" ++
  s!"<title>{title} — {proofTitle}</title>\n" ++
  "<style>.title{font:34px Georgia,serif}.section{font:27px Georgia,serif}.note{font:16px -apple-system,BlinkMacSystemFont,Segoe UI,sans-serif}.small{font:13px -apple-system,BlinkMacSystemFont,Segoe UI,sans-serif}.mono{font:14px ui-monospace,monospace}.eyebrow{font:12px ui-monospace,monospace;letter-spacing:2px}</style>\n" ++
  rect 0 0 1200 680 "#eef1f3" ++ rect 12 12 600 656 dark ++ rect 624 12 564 656 "#fff" ++
  label 42 53 ("FIVEFOLD WALLS  /  " ++ n) cyan "eyebrow" ++
  label 42 96 title "#f5f9ff" "title" ++ label 42 125 subtitle pale "small" ++
  label 656 53 "GEOMETRY" teal "eyebrow" ++ label 656 96 proofTitle ink "section" ++ left ++ right ++ "</svg>\n"

def writePlate (name content : String) : IO Unit :=
  IO.FS.writeFile ("notes/figures/walls/" ++ name ++ ".svg") content

/-- Display each second circle twice, clipping the solid arc to its branch. -/
def jumpPlate : String := Id.run do
  let v : View := ⟨314, 400, 63⟩
  let a := v.place (-1,0)
  let b := v.place (1,0)
  let c := v.place (-1 + 2 * (angle 1).cos, 2 * (angle 1).sin)
  let disc := fun z color ↦ dot z 126 color
  let hidden := fun z ↦ circle z.1 z.2 126 "fill=\"none\" stroke=\"#8294a7\" stroke-width=\"1.2\" stroke-dasharray=\"4 6\""
  let left :=
    "<defs><clipPath id=\"inside\">" ++ disc a "#fff" ++ "</clipPath>" ++
    "<mask id=\"outside\" maskUnits=\"userSpaceOnUse\" x=\"12\" y=\"12\" width=\"600\" height=\"656\">" ++
    rect 12 12 600 656 "#fff" ++ disc a "#000" ++ "</mask></defs>\n" ++
    disc a "#1b3147" ++ hidden c ++ hidden b ++
    "<g clip-path=\"url(#inside)\">" ++ ring b 126 gold 3 ++ "</g>" ++
    "<g mask=\"url(#outside)\">" ++ ring c 126 cyan 3 ++ "</g>" ++
    ring a 126 "#f5f9ff" 2 ++
    line a b "#617990" 1 "stroke-dasharray=\"3 6\"" ++
    line a c "#617990" 1 "stroke-dasharray=\"3 6\"" ++
    dot a 4 "#f5f9ff" ++ dot b 4 gold ++ dot c 4 cyan ++
    label (a.1-27) (a.2+22) "−1" "#f5f9ff" "mono" ++
    label (b.1+12) (b.2+23) "+1" gold "mono" ++
    label (c.1+10) (c.2-10) "a⁻¹(+1)" cyan "mono" ++
    badge 42 590 "#f5f9ff" "a jumps" pale ++
    badge 153 590 gold "b jumps when a fixes" pale ++
    badge 347 590 cyan "b jumps after a turns" pale ++
    label 42 628 "Dashed arcs belong to the other branch." pale "small"
  let right :=
    label 656 131 "Both letters turn clockwise by 72° outside their closed disks." slate "small" ++
    rect 656 170 500 120 "#f2f5f7" ++ rect 656 170 5 120 rust ++
    label 678 204 "Inside the first disk" ink "section" ++
    label 678 236 "a fixes z. The next test still has center +1." ++
    label 678 262 "Only the arc inside the first disk survives." slate "small" ++
    rect 656 306 500 120 "#f2f5f7" ++ rect 656 306 5 120 teal ++
    label 678 340 "Outside the first disk" ink "section" ++
    label 678 372 "a turns z. The next center pulls back to −1 + 2ζ." ++
    label 678 398 "Only the arc outside the first disk survives." slate "small" ++
    line (656,475) (1156,475) "#c9d5dc" ++
    label 656 518 "On the first circle" ink "section" ++
    label 656 552 "The two first-letter limits stay distinct after b." ++
    label 656 583 "Even the mixed case b(a(z)) = z would require" slate ++
    label 656 607 "|z + 1| = 2/φ, below the test radius 2." slate
  return frame "01" "A literal word cuts the plane" "Word ab · radius 2 · starting coordinates"
    "Where the second test survives" left right

def signedRoots : Array Label :=
  (Array.range 5).flatMap fun i ↦ #[root i, diff zero (root i)]

def nearestPlate : String := Id.run do
  let v : View := ⟨312, 374, 175⟩
  let mut left := dot (v.x,v.y) 3 "#ffffff"
  let colors := #[cyan, "#9fc4ff", gold, pink, "#c9b9ff", "#9dd6a6", "#e2ed91", "#82bdcf"]
  let mut right := label 656 133 "m counts complete run pairs. There are 2m switches." slate "small" ++
    label 658 183 "k" slate "eyebrow" ++ label 722 183 "FIRST m" slate "eyebrow" ++
    label 843 183 "LAST m" slate "eyebrow" ++ label 982 183 "DISTANCE / 2d" slate "eyebrow"
  for k in [:8] do
    let factor := ((List.range k).foldl (fun s _ ↦ s*tau) 1)
    let vk : View := {v with scale := v.scale*factor}
    let d := (3 - (1+tau)).sqrt
    let ringRadius := vk.scale*d
    let markerRadius := min (if k < 4 then 5 else 3) (0.18*ringRadius)
    left := left ++ ring (v.x,v.y) ringRadius "#395469" ++
      dots signedRoots vk markerRadius colors[k]!
    let y := 216 + k.toFloat * 47
    right := right ++ line (656,y+14) (1156,y+14) "#e2e9ed" ++
      dot (666,y-5) 4 colors[k]! ++
      label 684 y (toString k) ink "mono" ++
      label 724 y (toString (fib (k+2))) ink "mono" ++
      label 846 y (toString (fib (k+3)-1)) ink "mono" ++
      label 985 y (if k == 0 then "1" else s!"τ^{k}") ink "mono"
  left := left ++ label 42 628 "All eight rings share the original displacement scale." pale "small"
  right := right ++ label 656 628 "d = |1 − ζ|. Each threshold multiplies the minimum by τ." slate "small"
  return frame "02" "Ten nearest tests, again" "Nested regular decagons about the starting left center"
    "The Fibonacci thresholds" left right

structure PatchRow where
  k : Nat
  missed : Nat
  extra : Nat

def patchPlate (pts limit : Array Label) (rows : Array PatchRow) : String := Id.run do
  let v : View := ⟨312, 374, 26⟩
  let w : View := ⟨904, 286, 26⟩
  let early := pts.filter fun a ↦ cost 1 a ≤ 3
  let extra := early.filter fun a ↦ !limit.contains a
  let common := early.filter limit.contains
  let left := ring (v.x,v.y) (8*v.scale) "#537086" ++
    dots extra v 5 pink ++ dots common v 4 gold ++
    badge 42 597 gold "limit and k = 1" pale ++
    badge 199 597 pink "k = 1 only" pale ++
    label 42 628 s!"{limit.size} accepted points in the closed physical disk |z| ≤ 8." pale "small"
  let apothem := 1.5 * (1 + (1+tau)/2)
  let circumradius := apothem / (pi/10).cos
  let verts := (List.range 10).map fun i ↦
    let θ := (2*i.toFloat+1)*pi/10
    let (x,y) := w.place (circumradius*θ.cos,circumradius*θ.sin)
    s!"{x},{y}"
  let polygon := s!"<polygon points=\"{String.intercalate " " verts}\" fill=\"#e2f5f1\" stroke=\"{teal}\" stroke-width=\"2\"/>\n"
  let rejected := pts.filter fun a ↦ !accepted 3 2 a
  let mut right :=
    label 656 127 "Project the same labels into the conjugate plane." slate "small" ++
    ring (w.x,w.y) (5*w.scale) "#d9e2e8" ++ polygon ++
    dots rejected w 1.8 "#8ca1b3" true ++ dots limit w 2.4 teal true ++
    badge 656 445 teal "accepted" ++ badge 770 445 "#8ca1b3" "rejected" ++
    label 656 474 "k" slate "eyebrow" ++ label 745 474 "BUDGET m" slate "eyebrow" ++
    label 885 474 "MISSING" slate "eyebrow" ++ label 1023 474 "EXTRA" slate "eyebrow"
  for row in rows do
    let y := 502 + row.k.toFloat * 25
    right := right ++ line (656,y+7) (1156,y+7) "#e2e9ed" ++
      label 656 y (toString row.k) ink "mono" ++
      label 746 y (toString (3 * fib (row.k+2) / 2)) ink "mono" ++
      label 886 y (toString row.missed) ink "mono" ++ label 1024 y (toString row.extra) ink "mono"
  return frame "03" "Magnification reveals the limit" "Scale 3/2 · physical displacement divided by 2τᵏ"
    "A regular decagon accepts the labels" left right

def motif (v : View) (b : Label) (stroke fill : String) : String := Id.run do
  let c := v.place (project b)
  let mut svg := dot c 3 fill
  for i in [:5] do
    let z := v.place (project (diff b (diff zero (root i))))
    svg := svg ++ line c z stroke 1 ++ dot z 3.8 fill
  return svg

def repeatPlate (unit wider unitReturns widerReturns : Array Label) : String := Id.run do
  let v : View := ⟨312, 373, 20⟩
  let w : View := ⟨905, 373, 20⟩
  let left := ring (v.x,v.y) (12*v.scale) "#395469" ++ dots unit v 2.8 "#a8bbc9" ++
    motif v zero "#a98249" gold ++ ring (v.x,v.y) ((3-(1+tau)).sqrt*v.scale) gold ++
    badge 42 628 gold s!"Scale 1 · {unitReturns.size} occurrence in |z| ≤ 10" pale
  let right :=
    label 656 125 "Look for the same five offsets with the same orientation." slate "small" ++
    ring (w.x,w.y) (12*w.scale) "#d5e0e7" ++ dots wider w 2.5 "#8299ab" ++
    String.join (widerReturns.toList.map fun b ↦ motif w b "#50a69f" teal) ++
    ring (w.x,w.y) ((3-(1+tau)).sqrt*w.scale) teal ++
    badge 656 628 teal s!"Scale 3/2 · {widerReturns.size} occurrences in |z| ≤ 10"
  return frame "04" "An origin that cannot repeat" "Five oriented root offsets · one occurrence at unit scale"
    "Widen the acceptance window" left right

def main : IO Unit := do
  let pts := candidates
  check (sq (root 0) == ⟨3,-1⟩ && sq (root 0) true == ⟨2,1⟩) "Wrong root lengths"
  check (pts.all fun a ↦ (a.foldl (·+·) 0 == 0) &&
    (sq a + sq a true).scale 2 == ⟨5 * a.foldl (fun s j ↦ s+j^2) 0,0⟩) "Parseval failure"
  for k in [:8] do
    let near := pts.filter fun a ↦ a != zero && (sq a).le ⟨3,-1⟩
    for m in [fib (k+2), fib (k+3)-1] do
      let closest := near.filter fun a ↦ cost k a ≤ m
      check (closest.size == 10 && closest.all signedRoots.contains) s!"Wrong nearest set at {k}, {m}"
  let localPts := pts.filter fun a ↦ (sq a).le ⟨64,0⟩
  let limit := localPts.filter (accepted 3 2)
  check (localPts.all (stableAt 5)) "Fibonacci ratio bracket did not certify the tail"
  let mut rows := #[]
  for k in [:10] do
    let budget := 3 * fib (k+2) / 2
    let finite := localPts.filter fun a ↦ cost k a ≤ budget
    let missed := (limit.filter fun a ↦ !finite.contains a).size
    let extra := (finite.filter fun a ↦ !limit.contains a).size
    if k < 6 then rows := rows.push ⟨k,missed,extra⟩
    IO.println s!"k={k}, m={budget}: {finite.size} points, {missed} missing, {extra} extra"
  let unit := pts.filter (accepted 1 1)
  let wider := pts.filter (accepted 3 2)
  let unitReturns := returns unit
  let widerReturns := returns wider
  check (unitReturns == #[zero]) "Expected the unique unit-scale return at zero"
  check (widerReturns.size > 1) "Expected multiple returns at scale 3/2"
  let unitBoundary := unit.filter fun a ↦ gauge a == ⟨2,2⟩
  let widerBoundary := wider.filter fun a ↦ (gauge a).scale 2 == ⟨6,6⟩
  check (unitBoundary.size ≥ 10 && widerBoundary.isEmpty) "Unexpected boundary decisions"
  IO.println s!"Candidate labels: {pts.size}. Unit versus wider patch: {unit.size}, {wider.size} points."
  IO.println s!"Boundary hits: {unitBoundary.size}, {widerBoundary.size}. Oriented root occurrences: {unitReturns.size}, {widerReturns.size}."
  IO.FS.createDirAll "notes/figures/walls"
  writePlate "01-word" jumpPlate
  writePlate "02-budget" nearestPlate
  writePlate "03-window" (patchPlate localPts limit rows)
  writePlate "04-returns" (repeatPlate unit wider unitReturns widerReturns)

end WallPlates

def main := WallPlates.main

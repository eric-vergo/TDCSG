/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
import Std

/-! Generate the paired wall plates with `lean --run scripts/plates/WallPlates.lean`.
Penrose and wall checks use exact integer arithmetic. Smooth dynamics use numerical replay. -/

namespace WallPlates

/-- The two coefficients of an element of ℤ[φ], in increasing order. -/
structure Gold where
  a : Int
  b : Int
  deriving BEq, Inhabited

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

/-- Enumerate exactly inside the two projection bounds. Parseval gives
an upper bound on the sum of squared coordinates. -/
def boundedLabels (physical internal bound : Nat) (weight : Int := 0) : Array Label := Id.run do
  let maxSum := (Int.ofNat (2 * (physical^2 + internal^2)) + weight^2) / 5
  let width := 2 * bound + 1
  let mut pts := if weight == 0 then #[zero] else #[]
  for i in [:width] do
    for j in [:width] do
      for k in [:width] do
        for l in [:width] do
          let a : Int := Int.ofNat i - Int.ofNat bound
          let b : Int := Int.ofNat j - Int.ofNat bound
          let c : Int := Int.ofNat k - Int.ofNat bound
          let d : Int := Int.ofNat l - Int.ofNat bound
          let e := weight - (a+b+c+d)
          if a^2+b^2+c^2+d^2+e^2 ≤ maxSum && a^2+b^2+c^2+d^2+e^2 > 0 then
            let label := #[a,b,c,d,e]
            if (sq label).le ⟨Int.ofNat (physical^2),0⟩ && (sq label true).le ⟨Int.ofNat (internal^2),0⟩ then
              pts := pts.push label
  return pts

def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

/-- The consecutive ratios for k and k+1 bracket every subsequent ratio.
For accepted labels convexity suffices. For rejected labels the signs
at τ give one linear inequality that fails at both ends. -/
def stableAt (p q k : Nat) (a : Label) : Bool :=
  let ta := step a
  let ratios := [k,k+1]
  if accepted (Int.ofNat p) (Int.ofNat q) a then
    ratios.all fun j ↦ q * cost j a ≤ p * fib (j+2)
  else
    ratios.all fun j ↦
      let numerator := Int.ofNat (fib (j-1))
      let denominator := Int.ofNat (fib j)
      let score := (Array.range 5).foldl (fun sum i ↦
        let r : Gold := ⟨-a[i]! - ta[i]!, a[i]!⟩
        let term := numerator * a[i]! - denominator * ta[i]!
        sum + if r.nonneg then term else -term) 0
      Int.ofNat q * score > 2 * Int.ofNat p * (2 * denominator + numerator)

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

/-! The right centers of the full observable pattern. All plotted
coordinates now have denominator five, including the left layer. -/

def scaled (n : Int) (a : Label) : Label := a.map (n * ·)

def omega : Label := #[4,-1,-1,-1,-1]

def rightLabels (base : Array Label) (s : Nat) : Array Label :=
  let h : Int := (#[1,-2,-1,2] : Array Int)[s]!
  base.filterMap fun a ↦
    let b := diff (scaled 5 a) (scaled (-h) omega)
    if (sq b).le ⟨900,0⟩ && (sq b true).le ⟨625,0⟩ then some b else none

def finiteRight (k : Nat) (b : Label) : Bool :=
  let evolved := (List.range k).foldl (fun a _ ↦ step a) b
  (diff evolved omega).foldl (fun s j ↦ s + j.natAbs) 0 ≤ 10 * fib (k+2)

/-- The consecutive ratios at k and k+1 bracket every later ratio.
On the phase of k, δ runs between 0 and (-1)^k/Fₖ. At the four corners,
evaluate the convex budget test or one fixed violating inequality. -/
def stableRight (k : Nat) (b : Label) : Bool :=
  let tb := step b
  let inside := accepted 5 1 b
  [k,k+1].all fun j ↦
    ([0, if k % 2 == 0 then 1 else -1] : List Int).all fun sign ↦
      let a := Int.ofNat (fib (j-1))
      let d := Int.ofNat (fib j)
      let f := Int.ofNat (fib k)
      let score := (Array.range 5).foldl (fun sum i ↦
        let residual : Gold := ⟨-b[i]! - tb[i]!, b[i]!⟩
        let term := f * (a * b[i]! - d * tb[i]!) - sign * d * omega[i]!
        sum + if inside then Int.ofNat term.natAbs else if residual.nonneg then term else -term) 0
      let bound := 10 * f * (2 * d + a)
      if inside then score ≤ bound else score > bound

def leftLabels (base : Array Label) : Array Label :=
  base.filter fun a ↦ (sq a).le ⟨36,0⟩ && (sq a true).le ⟨16,0⟩

def phaseWitnesses : Array Label :=
  let phi := diff omega (scaled (-1) (step omega))
  #[omega,phi,scaled (-1) omega,scaled (-1) phi]

def cyclePlate (limits : Array (Array Label)) (threshold : Nat) : String := Id.run do
  let mut left := ""
  let mut right :=
    label 656 126 "A filled dot marks a real-axis position in the full patch." slate "small" ++
    label 656 174 "PHASE" slate "eyebrow" ++ label 770 174 "POINTS" slate "eyebrow"
  let headings : Array String := #["+1","+φ","−1","−φ"]
  for i in [:4] do
    let x := 898 + i.toFloat*70
    right := right ++ label (x-7) 174 headings[i]! ink "mono"
  for s in [:4] do
    let x : Float := if s % 2 == 0 then 171 else 453
    let y : Float := if s < 2 then 264 else 508
    let v : View := ⟨x,y,3.4⟩
    let yRow := 222+s.toFloat*54
    left := left ++ label (x-102) (y-112) s!"k ≡ {s} (mod 4)" pale "mono" ++
      ring (x,y) 102 "#526d87" ++ dots limits[s]! v 2.25 "#d3e4ee"
    right := right ++ line (656,yRow+17) (1156,yRow+17) "#e2e9ed" ++
      label 658 yRow (toString s) ink "mono" ++ label 775 yRow (toString limits[s]!.size) ink "mono"
    for i in [:4] do
      let mark := (898+i.toFloat*70,yRow-5)
      right := right ++ if limits[s]!.contains phaseWitnesses[i]! then dot mark 5.5 ink
        else ring mark 5.5 "#8ca1b3" 1.5
  left := left ++ label 42 643 "Same scale and orientation in all four fields." pale "small"
  right := right ++
    label 656 438 "A half-turn exchanges the top and bottom of each column." ink ++
    label 656 474 "Residues of the right labels follow −1, 2, 1, −2." slate "small" ++
    label 656 499 "Negating a label switches residues and preserves its gauge." slate "small" ++
    rect 656 541 500 69 "#eef4f6" ++ rect 656 541 5 69 teal ++
    label 676 570 s!"For every k ≥ {threshold}, the finite patch matches its phase." ink ++
    label 676 593 "Unit budget · closed disk of radius 6" slate "small"
  return frame "05" "Four limits in one color" "Both sets of test centers · full observable pattern"
    "Four witnesses without layer colors" left right

def sameLabels (a b : Array Label) : Bool := a.size == b.size && a.all b.contains

def checkCycle : IO String := do
  -- |P(a)| ≤ 8 and |P*(a)| ≤ 7 follow by subtracting hΩ/5.
  let base := boundedLabels 8 7 7
  let left := leftLabels base
  let common := (left.filter (accepted 1 1)).map (scaled 5)
  let phases := (Array.range 4).map (rightLabels base)
  let limits := phases.map fun group ↦ common ++ group.filter (accepted 5 1)
  for s in [:4] do
    let patch := limits[s]!
    let residue := (#[4,2,1,3] : Array Int)[s]!
    check (phases[s]!.all fun b ↦ (b.foldl (·+·) 0) == 0 &&
      b.all (fun item ↦ item % 5 == residue)) "Invalid phase representatives"
    check ((patch.filter phaseWitnesses.contains) == #[phaseWitnesses[s]!]) s!"Bad witness at phase {s}"
    check (sameLabels (patch.map (scaled (-1))) limits[(s+2)%4]!) s!"Inversion failed at phase {s}"
    IO.println s!"Phase {s}: {patch.size} points ({common.size} common)"
  let certifies := fun k ↦ left.all (stableAt 1 1 k) &&
    (Array.range 4).all fun i ↦ phases[(k+i)%4]!.all (stableRight (k+i))
  let threshold := 7
  check (certifies threshold) "Could not certify the full cycle tail"
  IO.println s!"Uniform cycle certificate from k={threshold}"
  for k in [:12] do
    let finite := ((left.filter fun a ↦ cost k a ≤ fib (k+2)).map (scaled 5)) ++
      phases[k%4]!.filter (finiteRight k)
    let limit := limits[k%4]!
    let missing := (limit.filter fun a ↦ !finite.contains a).size
    let extra := (finite.filter fun a ↦ !limit.contains a).size
    if k ≥ threshold then check (missing == 0 && extra == 0) s!"Phase mismatch at {k}"
    if k + 1 == threshold then
      check (missing + extra > 0) "The previous stage already equals its limit"
    IO.println s!"Full patch k={k}, phase {k%4}: {finite.size} points, {missing} missing, {extra} extra"
  return cyclePlate limits threshold

/-! Finite observations from 9 and independent pentagonal window tests. -/

def add (a b : Label) : Label := (Array.range 5).map fun j ↦ a[j]! + b[j]!

def basis (i : Nat) : Label := zero.set! i 1

def labelWeight (a : Label) : Int := a.foldl (·+·) 0

def normalize (a : Label) : Label :=
  let correction := (labelWeight a + 2) / 5
  a.map (· - correction)

def length (a : Label) : Nat := a.foldl (fun sum entry ↦ sum + entry.natAbs) 0

abbrev LabelSet := Std.HashSet Label

structure Observation where
  coordinates : LabelSet
  leftCount : Nat
  rightCount : Nat
  deriving Inhabited

/-- Every coordinate is represented as P(b)/5. Retain both observable
families before taking the intersection. -/
def observeNine (base : Array Label) (k : Nat) : Observation := Id.run do
  let mut left : LabelSet := {}
  let mut right : LabelSet := {}
  for a in base do
    let h : Int := (#[1,-2,-1,2] : Array Int)[k%4]!
    let bLeft := scaled 5 a
    let bRight := add bLeft (scaled h omega)
    let evolve := fun b ↦ (List.range k).foldl (fun c _ ↦ step c) b
    let budget := 10 * fib (k+2)
    if (sq bLeft).le ⟨4900,0⟩ && (sq bLeft true).le ⟨400,0⟩ &&
        length (add (evolve bLeft) (scaled 5 omega)) ≤ budget then
      left := left.insert bLeft
    if (sq bRight).le ⟨4900,0⟩ && (sq bRight true).le ⟨400,0⟩ &&
        length (add (evolve bRight) (scaled 4 omega)) ≤ budget then
      right := right.insert bRight
  return ⟨left.fold (fun all b ↦ all.insert b) right, left.size, right.size⟩

/-- Divide by five after the uncolored intersection certifies divisibility. -/
def intersection (a b : Observation) : IO LabelSet := do
  let mut out : LabelSet := {}
  for z in a.coordinates.toArray do
    if b.coordinates.contains z then
      check (z.all (fun c ↦ c % 5 == 0)) "A right-layer point survived intersection"
      out := out.insert (z.map (· / 5))
  return out

def neighborCenters (a : LabelSet) : Array Label :=
  a.toArray.filterMap fun z ↦
    let c := add z (basis 0)
    if (Array.range 5).all (fun i ↦ a.contains (diff c (basis i))) then some c else none

def recover (a b : LabelSet) (r : Nat) : Array Label :=
  let even := neighborCenters a
  let odd := neighborCenters b
  let vertices := even ++ odd.map step ++ even.map (fun c ↦ scaled (-1) (step c)) ++ odd.map (scaled (-1))
  vertices.filter fun a ↦ (sq a).le ⟨Int.ofNat (r^2),0⟩

/-- Twice the real part of ζ^i. -/
def doubleCos (i : Nat) : Gold :=
  (#[⟨2,0⟩,⟨-1,1⟩,⟨0,-1⟩,⟨0,-1⟩,⟨-1,1⟩] : Array Gold)[i%5]!

/-- The internal projection plus real shift sign/n is in the pentagon
for this weight. Each test is a doubled component cleared of its denominator. -/
def inPenroseWindow (a : Label) (sign n : Int) : Bool :=
  let w := labelWeight a
  let scale : Gold := if w.natAbs == 1 then ⟨0,1⟩ else ⟨1,1⟩
  let orientation : Int := if w == 1 || w == -2 then 1 else -1
  (Array.range 5).all fun i ↦
    let value := (Array.range 5).foldl (fun sum j ↦
      sum + (doubleCos (2*j+5-i)).scale a[j]!) ⟨0,0⟩
    let shifted := value.scale n + (doubleCos i).scale sign
    (scale.scale (-n)).le (shifted.scale orientation)

def pentagonPatch (base : Array Label) (sign : Int) : Array Label :=
  base.filter fun b ↦ inPenroseWindow b sign 101

structure Rhomb where
  corners : Array Label
  thin : Bool
  deriving Inhabited

def rhombs (vertices : Array Label) : Array Rhomb := Id.run do
  let seen := vertices.foldl (fun (acc : LabelSet) a ↦ acc.insert a) {}
  let mut result := #[]
  for a in vertices do
    for i in [:5] do
      for j in [i+1:5] do
        let b := normalize (add a (basis i))
        let d := normalize (add a (basis j))
        let c := normalize (add b (basis j))
        if seen.contains b && seen.contains c && seen.contains d then
          result := result.push ⟨#[a,b,c,d], j-i == 2 || j-i == 3⟩
  return result

/-- The signed component perpendicular to ζⁱ, divided by sin(π/5). -/
def normalComponent (a : Label) (i : Nat) : Gold :=
  (Array.range 5).foldl (fun sum j ↦
    let values : Array Gold := #[⟨0,0⟩,⟨0,1⟩,⟨1,0⟩,⟨-1,0⟩,⟨0,-1⟩]
    sum + (values[(j+5-i)%5]!).scale a[j]!) ⟨0,0⟩

/-- A separating line parallel to one of the five possible edge directions
proves the interiors disjoint. Touching along sides or vertices is allowed. -/
def disjointInteriors (a b : Rhomb) : Bool :=
  (Array.range 5).any fun i ↦
    let p := a.corners.map (normalComponent · i)
    let q := b.corners.map (normalComponent · i)
    (p.all fun x ↦ q.all (fun y ↦ x.le y)) || (q.all fun x ↦ p.all (fun y ↦ x.le y))

def drawRhombs (v : View) (tiles : Array Rhomb) (thin thick stroke : String) :=
  String.join (tiles.toList.map fun tile ↦
    let corners := tile.corners.toList.map fun a ↦
      let xy := v.place (project a)
      s!"{xy.1},{xy.2}"
    let fill := if tile.thin then thin else thick
    s!"<polygon points=\"{String.intercalate " " corners}\" fill=\"{fill}\" stroke=\"{stroke}\" stroke-width=\"1.1\"/>\n")

def penrosePlate (large even odd closed : Array Label) (tiles : Array Rhomb) : String := Id.run do
  let v : View := ⟨309,377,29⟩
  let shared := even.filter odd.contains
  let evenOnly := even.filter fun z ↦ !odd.contains z
  let oddOnly := odd.filter fun z ↦ !even.contains z
  let closedOnly := closed.filter fun z ↦ !even.contains z && !odd.contains z
  let thin := "#cf9462"
  let thick := "#62a5ab"
  let left := ring (v.x,v.y) (8*v.scale) "#395469" ++ drawRhombs v tiles thin thick dark ++
    dots large v 1.95 "#f5f9ff" ++
    badge 42 635 thin s!"{(tiles.filter (·.thin)).size} thin rhombs" pale ++
    badge 206 635 thick s!"{(tiles.filter (fun tile ↦ !tile.thin)).size} thick rhombs" pale ++
    badge 392 635 "#f5f9ff" s!"{large.size} vertices" pale
  let w : View := ⟨902,295,74⟩
  let right :=
    label 656 128 "Closed disk of radius 2 · faint rhombs use the even vertices." slate "small" ++
    ring (w.x,w.y) 148 "#a3b6c5" ++
    drawRhombs w (rhombs even) "#f9efe5" "#f1f4f4" "#d6e0e4" ++
    dots shared w 4.8 ink ++ dots evenOnly w 4.8 rust ++ dots oddOnly w 4.8 teal ++
    String.join (closedOnly.toList.map fun a ↦ ring (w.place (project a)) 5.3 slate 1.5) ++
    badge 656 476 ink "10 shared" ++ badge 778 476 rust "6 even only" ++ badge 910 476 teal "6 odd only" ++
    ring (660,499) 4 slate 1.4 ++ label 673 504 "8 extra in the closed windows at zero shift (30 total)" slate "small" ++
    line (656,534) (1156,534) "#d6e0e4" ++
    label 656 561 "The two intersections choose opposite boundaries." ink ++
    label 656 586 "W12 ∩ W14 and W13 ∩ W15 supply the five-neighbor tests." slate "small" ++
    label 656 609 "Apply scales 1, τ, −τ, −1 to the retained centers and take their union." slate "small"
  return frame "06" "Rhombs from four observations" "Observer 9 · stages 12–15 · closed disk of radius 8"
    "A boundary decides the small patch" left right

def checkPenrose : IO (String × Array Label × Array Rhomb) := do
  let base := boundedLabels 16 6 10
  let windows := (#[1,2,-2,-1] : Array Int).flatMap (fun w ↦ boundedLabels 8 3 5 w)
  let positive := pentagonPatch windows 1
  let negative := pentagonPatch windows (-1)
  let closed := pentagonPatch windows 0
  let small := fun points : Array Label ↦ points.filter fun a ↦ (sq a).le ⟨4,0⟩
  let even := small positive
  let odd := small negative
  let raw := small closed
  check (even.size == 16 && odd.size == 16 && raw.size == 30 &&
    (even.filter odd.contains).size == 10 && even.all raw.contains && odd.all raw.contains)
    "Radius-two parity regression failed"
  check (sameLabels (positive.map (scaled (-1))) negative) "Penrose parity inversion failed"
  IO.println s!"Radius two: {even.size} even, {odd.size} odd, {(even.filter odd.contains).size} shared, {raw.size} closed"
  let stages := (Array.range 7).map fun j ↦ observeNine base (12+j)
  let mut intersections := #[]
  for j in [:5] do
    let a := stages[j]!
    let b := stages[j+2]!
    let points ← intersection a b
    intersections := intersections.push points
    IO.println s!"Observer 9, stage {12+j}: {a.leftCount} left, {a.rightCount} right, {points.size} retained"
  let mut displayed := #[]
  for j in [:4] do
    let recovered := recover intersections[j]! intersections[j+1]! 8
    let expected := if j % 2 == 0 then positive else negative
    check (sameLabels recovered expected && expected.all recovered.contains)
      s!"Penrose comparison failed for start {12+j}"
    IO.println s!"Observer 9, start {12+j}: {recovered.size} vertices, layers {([1,2,-2,-1] : List Int).map fun w ↦ (recovered.filter (fun a ↦ labelWeight a == w)).size}"
    if j == 0 then displayed := recovered
  let tiles := rhombs displayed
  for i in [:tiles.size] do
    for j in [i+1:tiles.size] do
      check (disjointInteriors tiles[i]! tiles[j]!) s!"Rhomb interiors overlap at {i}, {j}"
  IO.println s!"Rhombs in radius eight: {(tiles.filter (·.thin)).size} thin, {(tiles.filter (fun t ↦ !t.thin)).size} thick"
  return (penrosePlate displayed even odd raw tiles, displayed, tiles)

/-- Relative coordinates of the ordered middle-layer walk. -/
def ringWalk : Array Label :=
  (Array.range 4).flatMap (fun i ↦
    let j := (i + 3) % 5
    let b := diff (basis i) (basis j)
    #[basis i, b, add b (basis (i + 1)), diff (basis (i + 1)) (basis j)]) ++
    #[basis 4, zero]

def drawRingWalk (offsets : Array Label) : String := Id.run do
  let v : View := ⟨315, 378, 83⟩
  let xy := offsets.map (fun a ↦ v.place (project a))
  let mut drawing :=
    "<defs><marker id='walk-arrow' markerWidth='6' markerHeight='6' refX='4.5' " ++
    "refY='3' orient='auto'><path d='M 0 0 L 6 3 L 0 6 Z' fill='#7495aa'/>" ++
    "</marker></defs>" ++
    ring (v.x,v.y) v.scale "#314b62"
  for i in [:xy.size - 1] do
    let a := xy[i]!
    let b := xy[i + 1]!
    let near := (a.1 + (b.1 - a.1) * 0.65, a.2 + (b.2 - a.2) * 0.65)
    drawing := drawing ++ line a near "#7495aa" 1.8 "marker-end='url(#walk-arrow)'" ++
      line near b "#7495aa" 1.8
  for i in [:xy.size] do
    let pt := xy[i]!
    let color := if i == 17 then "#f5f9ff" else if i % 4 == 0 then cyan
      else if i % 2 == 0 then gold else "#a2bad0"
    drawing := drawing ++ dot pt 13 color ++
      s!"<text x='{pt.1}' y='{pt.2 + 4.4}' class='small' fill='{dark}' text-anchor='middle'>{i + 1}</text>\n"
  return drawing ++ badge 42 626 cyan "Five earlier neighbors" pale ++
    badge 217 626 gold "Other level-3 sites" pale ++ badge 390 626 "#a2bad0" "Level-2 sites" pale ++
    label 42 650 "Site 18 is p = (−4, −1, 4, 4, −1). Each arrow is one coordinate step." pale "small"

def contactDiagram (v : View) (r : Float) (clipId : String) (offsets : Array Label)
    (atThreshold : Bool) : String := Id.run do
  let coords := offsets.map fun a ↦
    let (x,y) := project a
    v.place (2*x,2*y)
  let radius := r * v.scale
  let center := (v.x,v.y)
  let mut drawing := s!"<defs><clipPath id='{clipId}'>" ++
    rect (v.x - 112) (v.y - 109) 224 218 "#fff" ++ "</clipPath></defs>" ++
    s!"<g clip-path='url(#{clipId})'>"
  if !atThreshold then
    for i in [:coords.size - 1] do
      if i % 4 != 0 then
        drawing := drawing ++ ring coords[i]! radius "#e7e9ed"
  for i in [:5] do
    let q := coords[4*i]!
    drawing := drawing ++ circle q.1 q.2 radius
      "fill='#83d8ce' fill-opacity='0.36' stroke='#56a79e' stroke-width='1.3'"
  if atThreshold then
    for i in [2,3] do
      drawing := drawing ++ line center coords[4*i]! "#619b99" 1.0 "stroke-dasharray='3 4'"
  drawing := drawing ++ ring center radius red 2.4 ++ dot center 3.2 ink
  for i in [:5] do
    drawing := drawing ++ dot coords[4*i]! 3 teal
  let witness := (v.x - radius,v.y)
  return drawing ++ dot witness 4.2 red ++ "</g>"

def checkRing : IO String := do
  let center : Label := #[-4,-1,4,4,-1]
  let prior := ringWalk.extract 0 17
  let sites := ringWalk.map (add center)
  check (sites.size == 18 && sites.back! == center) "Wrong middle-layer walk size or endpoint"
  for i in [:sites.size] do
    check (labelWeight sites[i]! == if i % 2 == 0 then 3 else 2) "Wrong middle-layer weight"
    let a := if labelWeight sites[i]! == 3 then sites[i]!.map (· - 1) else sites[i]!
    check (inPenroseWindow a 1 101 && inPenroseWindow a (-1) 101) "Site misses a shifted window"
    for j in [:i] do
      check (sq (diff sites[i]! sites[j]!) != ⟨0,0⟩) "Repeated projected center"
    if i > 0 then
      check (length (diff sites[i]! sites[i-1]!) == 1) "Nonunit step in middle-layer walk"
  check ((Array.range 5).all (fun i ↦ prior[4*i]! == basis i)) "Missing earlier neighbor"
  for a in prior do
    let twiceRe := (Array.range 5).foldl (fun s j ↦ s + (doubleCos j).scale a[j]!) (⟨0,0⟩ : Gold)
    let margin := (sq a).scale 4 + twiceRe.scale 2
    check (margin != ⟨0,0⟩ && margin.nonneg) "The radius-1 illustrated contact is occluded"
  IO.println "Middle-layer walk: 18 distinct sites, 17 unit steps, both shifted windows, radius-1 clearance"
  let left := drawRingWalk ringWalk
  let right :=
    label 656 129 "Centers are scaled by 2 and translated so the final center is at zero." slate "small" ++
    label 656 177 "r = 1 &lt; 2τ" ink ++ label 916 177 "r = 2τ" ink ++
    contactDiagram ⟨768, 306, 34⟩ 1 "smaller-contact" ringWalk false ++
    contactDiagram ⟨1028, 306, 34⟩ (2 * tau) "threshold-contact" ringWalk true ++
    label 656 429 "The leftmost contact is clear." slate "small" ++
    label 916 429 "Five earlier disks cover the circle." slate "small" ++
    line (656,454) (1156,454) "#d6e0e4" ++
    label 656 485 "A previous neighbor covers a contact when r cos θ ≥ 1." ink ++
    label 656 514 "Every radial direction is within 36° of a neighbor." slate ++
    label 656 543 "At equality the least r cos θ is 2τ · φ/2 = 1." slate ++
    label 656 587 "Below 2τ the outward horizontal contact always clears" slate ++
    label 656 612 "the earlier disks in any simple walk on the middle levels." slate
  return frame "07" "The last contact disappears" "18 sites · two middle levels · follow the arrows"
    "The sharp contact radius" left right

def polygon (points : Array Point) (style : String) : String :=
  let xy := points.toList.map fun (x,y) ↦ s!"{x},{y}"
  s!"<polygon points='{String.intercalate " " xy}' {style}/>\n"

/-- The thick-rhomb circumcenter is A + (1-τ)(D-A), where D is opposite A. -/
def thickCircumcenter (tile : Rhomb) : Label :=
  let a := tile.corners[0]!
  let diagonal := diff tile.corners[2]! a
  add a (diff diagonal (step diagonal))

def coveringProof : String := Id.run do
  let v : View := ⟨771, 271, 148⟩
  let u := ((pi/5).cos, -(pi/5).sin)
  let w := (u.1, -u.2)
  let a := v.place (0,0)
  let b := v.place u
  let d := v.place (u.1+w.1,0)
  let e := v.place w
  let c := v.place (tau,0)
  return label 656 126 "The short diagonal splits each tile into two triangles." slate "small" ++
    polygon #[a,b,d,e] "fill='#eef4f6' stroke='#8299ab' stroke-width='1.5'" ++
    polygon #[a,b,e] "fill='#e0f4ee' stroke='#8299ab' stroke-width='1.5'" ++
    ring c (tau*v.scale) "#c2d7d5" ++
    line c d slate 1.4 "stroke-dasharray='4 5'" ++
    String.join (#[a,b,e].toList.map fun vertex ↦ line c vertex teal 2.1) ++
    String.join (#[a,b,d,e].toList.map fun vertex ↦ dot vertex 4 ink) ++ dot c 5 rust ++
    label (a.1-24) (a.2+5) "A" ink "mono" ++ label (b.1-3) (b.2+22) "B" ink "mono" ++
    label (e.1-3) (e.2-12) "C" ink "mono" ++ label (d.1+13) (d.2+5) "D" ink "mono" ++
    label (c.1-13) (c.2-11) "c" rust "mono" ++
    label (a.1+29) (a.2-10) "s/φ" teal "mono" ++ label (c.1+69) (c.2-9) "s" slate "mono" ++
    label 656 417 "c = A + ((B − A) + (C − A))/(1 + φ)" ink "mono" ++
    label 656 446 "A, B and C are at distance s/φ. D is at distance s." ink ++
    label 656 470 "No vertex outside the tile is closer. Thin tiles need a smaller radius." slate "small" ++
    line (656,491) (1156,491) "#d6e0e4" ++
    label 656 515 "RADIUS IN THE DISK MODEL  ·  s = 2" slate "eyebrow" ++
    label 656 544 "2/φ ≈ 1.236" teal "mono" ++ label 829 544 "Coverage by all vertices" ++
    label 656 572 "2" ink "mono" ++ label 829 572 "Coverage by middle-layer charts" ++
    label 656 600 "R = √(3 + φ)" ink "mono" ++ label 829 600 "First infinite interior group" ++
    label 656 628 "S = 2√(4 − √5)" ink "mono" ++ label 829 628 "Coverage and orbit agreement on overlaps"

def checkCovering (vertices : Array Label) (tiles : Array Rhomb) : IO String := do
  let some tile := tiles.find? (fun t ↦ !t.thin && (sq (thickCircumcenter t)).le ⟨4,0⟩)
    | throw (IO.userError "No thick rhomb witness near the origin")
  let center := thickCircumcenter tile
  check (tile.corners.map (fun a ↦ sq (diff a center)) == #[⟨2,-1⟩,⟨2,-1⟩,⟨1,0⟩,⟨2,-1⟩])
    "Wrong distances at the thick-rhomb circumcenter"
  check (vertices.all fun a ↦ (⟨2,-1⟩ : Gold).le (sq (diff a center)))
    "A vertex is closer than the thick-rhomb circumradius"
  check ((⟨8,-4⟩ : Gold).le ⟨4,0⟩ && (⟨4,0⟩ : Gold).le ⟨3,1⟩ &&
    (⟨3,1⟩ : Gold).le ⟨20,-8⟩) "Covering thresholds out of order"
  let v : View := ⟨312,371,36⟩
  let clip := 6*v.scale
  let radius := tau*v.scale
  let witness := v.place (project center)
  let disks := String.join (vertices.toList.map fun a ↦
    let p := v.place (project a)
    circle p.1 p.2 radius "fill='#278983' fill-opacity='.14' stroke='#589895' stroke-opacity='.58' stroke-width='.8'")
  let left := "<defs><clipPath id='covering-field'>" ++ dot (v.x,v.y) clip "#fff" ++
    "</clipPath></defs><g clip-path='url(#covering-field)'>" ++
    drawRhombs v tiles "#182e43" "#142739" "#466275" ++ disks ++
    dots vertices v 2.1 "#c6e5e6" ++
    polygon (tile.corners.map fun a ↦ v.place (project a)) s!"fill='none' stroke='{gold}' stroke-width='1.9'" ++
    dot witness 4.2 gold ++ "</g>" ++ ring (v.x,v.y) clip "#4c697e" 1.3 ++
    badge 42 621 cyan "Disks of radius s/φ" pale ++ badge 222 621 gold "Thick tile and witness c" pale
  IO.println "All-vertex covering: exact thick-rhomb distances and nearest-vertex witness checked"
  return frame "08" "The vertices cover the plane" "One-sided Penrose tiling · all four vertex weights"
    "A thick rhomb sets the radius" left coveringProof

/-! The angular and radial code displacements use integer labels divided by 50. -/

def clockwise (a : Label) : Label := (Array.range 5).map fun j ↦ a[(j+1)%5]!

def five : Array Nat := Array.range 5

def codePairs : Array (Nat × Nat) := five.flatMap fun b ↦ five.map fun c ↦ (b,c)

def angularOffset (b c : Nat) : Label := scaled (5 * Int.ofNat (c+1)) (basis b)

def radialIndex (b c : Nat) : Nat := 5*b+c+1

def codePair (a j : Nat) : Nat × Nat := ((a+j)%5,(a+2*j)%5)

def examplePair (b c : Nat) : Bool := five.any fun a ↦ codePair a 2 == (b,c)

def placeCode (v : View) (a : Label) : Point :=
  let (x,y) := project a
  v.place (x/50,y/50)

def drawAngular (v : View) (center : Label) (field : Bool) (highlight : Nat → Nat → Bool) : String :=
  let origin := placeCode v center
  let rings := String.join (five.toList.map fun c ↦
    ring origin (v.scale * (c+1).toFloat / 10) (if field then "#3b576c" else "#bcd4d3"))
  let marks := String.join (codePairs.toList.map fun (b,c) ↦
    let p := placeCode v (add center (angularOffset b c))
    if highlight b c then dot p (if field then 4.6 else 5.2) (if field then gold else rust)
    else dot p (if field then 2.5 else 3.4) (if field then cyan else teal))
  rings ++ marks

def drawRadial : String := Id.run do
  let v : View := ⟨681,468,867⟩
  let origin := (v.x,v.y)
  let endpt := v.place (0.5,0)
  let mut diagram := line origin endpt "#bcd4d3" 1.4 ++ ring origin 3.5 slate 1.3
  for (b,c) in codePairs do
    let p := placeCode v (scaled (Int.ofNat (radialIndex b c)) (basis 0))
    diagram := diagram ++ if examplePair b c then dot p 5.1 rust else dot p 3.65 teal
  return diagram ++ label 669 498 "−1" slate "mono" ++ label 1081 498 "−1/2" slate "mono"

def foldCodePlate : String := Id.run do
  let v : View := ⟨311,368,97⟩
  let centers := five.map fun a ↦ scaled 100 (basis a)
  let addresses := centers.map (placeCode v)
  let labels : Array Point := #[(489,442),(429,187),(87,204),(87,536),(435,572)]
  let mut left := polygon addresses "fill='none' stroke='#47657d' stroke-width='1.2' stroke-dasharray='4 6'"
  for a in five do
    let center := centers[a]!
    let p := addresses[a]!
    let (x,y) := labels[a]!
    left := left ++ line (v.x,v.y) p "#365066" 1 "stroke-dasharray='3 5'" ++
      drawAngular v center true (fun b c ↦ codePair a 2 == (b,c)) ++ label x y s!"a = {a}" pale "mono"
  left := left ++ ring (v.x,v.y) 4 "#7796b1" 1.2 ++
    label 326 374 "2P(h)" pale "mono" ++
    label 42 609 "(a, b, c) = (i, i+j, i+2j) modulo 5" pale "mono" ++
    badge 42 639 gold "Five terms for logical symbol j = 2" pale
  let right :=
    label 656 126 "Each chart moves its address center to −1. The offsets stay fixed." slate "small" ++
    label 656 164 "ANGULAR REALIZATION" teal "eyebrow" ++
    drawAngular ⟨904,270,150⟩ (scaled (-50) (basis 0)) false examplePair ++
    label 856 205 "25 points, indexed by (b, c)" ink ++
    label 856 228 "Direction ζᵇ and radius (c + 1)/10" slate "small" ++
    label 856 259 "The folded matrix retains all coherences." slate "small" ++
    label 856 284 "The left turn cycles all five directions" slate "small" ++
    label 856 304 "at each radius. Classical orbit events" slate "small" ++
    label 856 324 "have input-independent probabilities." slate "small" ++
    label 856 349 "Tracing out direction gives I/5." slate "small" ++
    line (656,380) (1156,380) "#d6e0e4" ++
    label 656 409 "RADIAL REALIZATION" teal "eyebrow" ++
    label 656 434 "Place (b, c) at −1 + (5b + c + 1)/50." slate "small" ++ drawRadial ++
    label 656 531 "The 25 representatives belong to distinct actual disk orbits." ink ++
    label 656 556 "Classical orbit labels recover logical populations." slate "small" ++
    label 656 578 "Coherent access to the orbit-label basis recovers the full state." slate "small" ++
    rect 656 601 500 44 "#eef4f6" ++ rect 656 601 4 44 teal ++
    label 672 628 "At r ≥ S the 25 dense orbit sets have zero pairwise distance." slate "small"
  return frame "09" "Five addresses, one disk" "125 bulk sites · five weight-two addresses around h"
    "What the folded basis retains" left right

def checkFoldCode : IO String := do
  let h : Label := #[3,1,-2,-2,1]
  let addresses := five.map fun a ↦ add h (basis a)
  check (addresses.all fun a ↦ labelWeight a == 2 &&
    inPenroseWindow a 1 101 && inPenroseWindow a (-1) 101) "Invalid fold code addresses"
  let offsets := codePairs.map fun (b,c) ↦ angularOffset b c
  let radialOffsets := codePairs.map fun (b,c) ↦ scaled (Int.ofNat (radialIndex b c)) (basis 0)
  for chartOffsets in #[offsets,radialOffsets] do
    let points := addresses.flatMap fun a ↦ chartOffsets.map (add (scaled 100 a))
    for i in [:points.size] do
      for j in [:i] do
        check (sq (diff points[i]! points[j]!) != ⟨0,0⟩) "Repeated bulk point in the fold code"
    check (chartOffsets.all fun a ↦ (sq a).le ⟨625,0⟩) "A code point is outside its half-unit chart"
  for (b,c) in codePairs do
    check (clockwise (angularOffset b c) == angularOffset ((b+4)%5) c) "Wrong angular cycle"
    let n := Int.ofNat (radialIndex b c)
    for (u,v) in codePairs do
      let m := Int.ofNat (radialIndex u v)
      for d in five do
        let delta := diff (scaled m (basis 0)) (scaled n (basis d))
        let sameResidue := delta.all (fun x ↦ (x-delta[0]!) % 100 == 0)
        check (sameResidue == (m == n && d == 0)) "Unresolved congruence of radial orbit labels"
  IO.println "Fold code: 125 distinct points in each realization, exact angular cycles and radial residues checked"
  return foldCodePlate

/-- The upper necklace corner is τ(ζ²−ζ³). The second chart shifts by
twice ζ³−ζ². All plotted centers and corner points have integer labels. -/
def checkFoldOverlap : IO String := do
  let e := basis 0
  let leftCenter := scaled (-1) e
  let a := scaled 2 (basis 3)
  let b := scaled 2 (basis 2)
  let p := step (diff (basis 2) (basis 3))
  let q := add p (diff a b)
  let x := add (add a e) p
  let leftOrbit := five.map fun k ↦
    add leftCenter ((List.range k).foldl (fun z _ ↦ clockwise z) (add p e))
  let rightOrbit := leftOrbit.map (scaled (-1))
  let orbit := (leftOrbit ++ rightOrbit).foldl (fun (set : LabelSet) z ↦ set.insert (normalize z)) {}
  check (diff (diff x a) e == p && diff (diff x b) e == q) "Overlap chart values are wrong"
  check (sq (diff p leftCenter) == ⟨8,-4⟩ && sq (diff q leftCenter) == ⟨36,-20⟩ &&
    sq (diff q e) == ⟨36,-20⟩ && (⟨36,-20⟩ : Gold).le ⟨4,0⟩) "Wrong overlap distances"
  check (orbit.size == 8 && !orbit.contains (normalize q)) "Wrong necklace orbit geometry"
  let v : View := ⟨408,377,72⟩
  let av := v.place (project a)
  let bv := v.place (project b)
  let xv := v.place (project x)
  let disk := fun (pt : Point) color ↦ circle pt.1 pt.2 (2*v.scale)
    s!"fill='{color}' fill-opacity='.15' stroke='{color}' stroke-width='1.7'"
  let left := disk av cyan ++ disk bv gold ++
    line av xv cyan 1.6 ++ line bv xv gold 1.6 ++
    dot av 4.3 cyan ++ dot bv 4.3 gold ++ dot xv 5.5 "#f5f9ff" ++
    label (av.1-33) (av.2+19) "2P(a)" cyan "mono" ++
    label (bv.1-33) (bv.2-14) "2P(b)" gold "mono" ++
    label (xv.1+11) (xv.2-12) "x" "#f5f9ff" "mono" ++
    label 42 621 "a = h + e₃, b = h + e₂ · coordinates translated by −2P(h)" pale "small"
  let w : View := ⟨903,324,68⟩
  let draw := fun z ↦ w.place (project z)
  let pv := draw p
  let nv := draw (scaled (-1) p)
  let qv := draw q
  let right :=
    label 656 126 "Both charts land in the left disk. Here the disk radius is 2." slate "small" ++
    ring (draw leftCenter) (2*w.scale) "#bdcbd4" 1.1 ++ ring (draw e) (2*w.scale) "#bdcbd4" 1.1 ++
    polygon (leftOrbit.map draw) "fill='#e1f4f1' stroke='#318d87' stroke-width='1.7'" ++
    polygon (rightOrbit.map draw) "fill='#fcf0e2' stroke='#b36f35' stroke-width='1.7'" ++
    dots leftOrbit w 3.5 teal ++ dots rightOrbit w 3.5 rust ++
    dot (draw leftCenter) 3 ink ++ dot (draw e) 3 ink ++
    label 812 345 "−1" slate "mono" ++ label 964 345 "+1" slate "mono" ++
    dot pv 5.5 teal ++ label (pv.1+10) (pv.2-7) "p" teal "mono" ++
    label (nv.1+8) (nv.2+17) "−p" slate "mono" ++
    line (qv.1+6,qv.2-2) (qv.1+37,qv.2-15) red 1.0 ++
    dot qv 5.5 red ++ label (qv.1+43) (qv.2-13) "−√5 p" red "mono" ++
    line (656,480) (1156,480) "#d6e0e4" ++
    label 656 509 "f_a(x) = p = i tan(π/5)" teal "mono" ++ label 912 509 "f_b(x) = −√5 p" red "mono" ++
    label 656 541 "For 2 ≤ r &lt; S, the orbit of p is the eight necklace vertices." ink ++
    label 656 566 "The second output is farther from both centers than any" slate "small" ++
    label 656 586 "necklace vertex is from its own center." slate "small" ++
    label 656 626 "Every overlap agrees in orbit once r ≥ S = 2√(4 − √5)." ink
  IO.println "Fold overlap: exact chart values, distances, and eight necklace vertices checked"
  return frame "10" "One point, two disk orbits" "One overlap · two weight-two chart addresses · r = 2"
    "The necklace detects the mismatch" left right

/-! The same finite Penrose labels in physical and internal coordinates. -/

def centeredLabel (x y : Float) (msg : String) (color := ink) (cls := "small") : String :=
  s!"<text x='{x}' y='{y}' class='{cls}' fill='{color}' text-anchor='middle'>{msg}</text>\n"

def arrow (id color : String) : String :=
  s!"<defs><marker id='{id}' markerWidth='6' markerHeight='6' refX='5' refY='3' orient='auto'><path d='M0 0L6 3L0 6Z' fill='{color}'/></marker></defs>\n"

def rotateLabel (a : Label) (i : Nat) : Label :=
  (Array.range 5).map fun j ↦ a[(j+5-i%5)%5]!

def timesReal (g : Gold) (a : Label) : Label :=
  add (scaled (g.a + g.b) a) (scaled g.b (step a))

def multiplyLabels (a b : Label) : Label :=
  (Array.range 5).foldl (fun s i ↦ add s (scaled b[i]! (rotateLabel a i))) zero

def starLabel (a : Label) : Label :=
  (Array.range 5).map fun j ↦ a[(3*j)%5]!

def chordDirection : Label := diff (basis 1) (basis 2)

def oppositeLetter (l : Char) : Char :=
  if l.isUpper then l.toLower else l.toUpper

def inverseWord (w : List Char) : List Char := w.reverse.map oppositeLetter

def turnCenter (l : Char) : Label := scaled (if l.toLower == 'a' then -1 else 1) (basis 0)

def fullTurn (l : Char) (a : Label) : Label :=
  let c := turnCenter l
  add c (rotateLabel (diff a c) (if l.isUpper then 1 else 4))

def Gold.timesTau (g : Gold) : Gold := ⟨g.b - g.a,g.a⟩

/-- Referee's golden recurrence for an explicit witness in the positive e₀ direction. -/
def positiveWord : Nat → Bool → Gold → List Char
  | 0, true, t => if (t.scale 2).le ⟨-1,1⟩ then "AABAB".toList else "ababb".toList
  | 0, false, _ => inverseWord "abaBAB".toList
  | n+1, true, t => positiveWord n false t.timesTau
  | n+1, false, t =>
    positiveWord n true t.timesTau ++ inverseWord (positiveWord n false (t.timesTau + ⟨2,-1⟩))

def physicalEdgeStart : Label := add (basis 3) (basis 4)
def physicalEdgeEnd : Label := normalize (add physicalEdgeStart (basis 0))

def drawStarPath (v : View) (path : Array Label) (internal : Bool) : String := Id.run do
  let xy := path.map fun a ↦ v.place (project a internal)
  let first := if internal then rust else gold
  let rest := if internal then teal else cyan
  let mut svg := ""
  for i in [:xy.size-1] do
    svg := svg ++ line xy[i]! xy[i+1]! (if i == 0 then first else rest) 3 "stroke-linecap='round'"
  for i in [:xy.size] do
    let q := xy[i]!
    let fill := if i < 2 then first else rest
    svg := svg ++ dot q 10 fill ++ centeredLabel q.1 (q.2+4.5) (toString i)
      (if internal then "#ffffff" else dark)
  return svg

def starPlate (vertices : Array Label) (tiles : Array Rhomb) : IO String := do
  let v : View := ⟨311,379,38⟩
  let w : View := ⟨905,326,108⟩
  let patch := vertices.filter fun a ↦ (sq a).le ⟨28,0⟩
  let next := fun (a : Label) (seen : Array Label) ↦
    patch.find? fun b ↦ length (normalize (diff a b)) == 1 && !seen.contains b && (sq b).le ⟨9,0⟩
  let mut path := #[physicalEdgeStart,physicalEdgeEnd]
  for _ in [:2] do
    let some b := next path.back! path | throw (IO.userError "Cannot extend the illustrated path")
    path := path.push b
  check (path.all patch.contains && normalize (diff path[1]! path[0]!) == basis 0) "Wrong Penrose cost edge"
  check (patch.all fun a ↦ patch.all fun b ↦ a == b || sq (diff a b) true != ⟨0,0⟩)
    "Projected star vertices must be distinct"

  let seed := scaled (-1) chordDirection
  let deflated := (List.range 16).foldl (fun a _ ↦ step a) (scaled 2 chordDirection)
  let code := fun a ↦ add seed (multiplyLabels deflated (starLabel a))
  let word := positiveWord 15 true ⟨0,0⟩
  let minCost : Gold := (List.range 16).foldl (fun ⟨a,b⟩ _ ↦ ⟨b,a+b⟩) ⟨2,0⟩
  check ((⟨4413,0⟩ : Gold).le minCost && minCost != ⟨4413,0⟩ && minCost.le ⟨4414,0⟩)
    "Wrong lower rounding for a unit edge"
  let mut site := code physicalEdgeStart
  let mut test := seed
  let mut maximum : Gold := ⟨0,0⟩
  for l in word do
    let d := sq (diff test (turnCenter l))
    if maximum.le d then maximum := d
    check (d.le ⟨3,1⟩ && ((sq (diff site (turnCenter l))).scale 25).le ⟨121,0⟩)
      "The positive e₀ word left a required closed disk"
    site := fullTurn l site
    test := fullTurn l test
  check (word.length == 5545 && maximum == ⟨3,1⟩ && diff test seed == deflated &&
    site == code physicalEdgeEnd) "Wrong length or endpoint of the positive e₀ word"
  IO.println s!"Star image: {patch.size} exact correspondences; +e₀ uses {word.length} letters"

  let weights : Array Int := #[1,2,-2,-1]
  let warm := "#cf87ab"
  let cool := "#adbbff"
  let lightColors := #[cyan,"#e4ad7f",cool,warm]
  let darkColors := #[teal,"#a45520","#4e5fbd","#a45078"]
  let clipRadius := (Float.sqrt 28)*v.scale
  let mut left :=
    "<defs><clipPath id='physical-patch'>" ++ dot (v.x,v.y) clipRadius "#fff" ++ "</clipPath></defs>" ++
    "<g clip-path='url(#physical-patch)'>" ++
    drawRhombs v tiles "#274a60" "#20394e" "#38596d" ++ "</g>" ++
    ring (v.x,v.y) clipRadius "#547084"
  let mut right := label 656 126 "Translate by E, then divide by 2Eτ¹⁶ to show I(a)." slate "small" ++
    line (713,w.y) (1096,w.y) "#e8eef1" ++ line (w.x,149) (w.x,504) "#e8eef1"
  for i in [:weights.size] do
    let a := patch.filter fun b ↦ labelWeight b == weights[i]!
    let orientation : Float := if i == 0 || i == 2 then 1 else -1
    let r := if i == 1 || i == 2 then 1 + tau else 1
    let corners := (Array.range 5).map fun j ↦
      w.place (orientation*r*(angle j).cos,orientation*r*(angle j).sin)
    left := left ++ dots a v 2.8 lightColors[i]! ++
      badge (43 + 104*i.toFloat) 614 lightColors[i]! s!"Weight {i+1}" pale
    right := right ++ polygon corners s!"fill='none' stroke='{darkColors[i]!}' stroke-width='0.85' opacity='0.40' stroke-dasharray='3 4'"
  for i in [:weights.size] do
    right := right ++ dots (patch.filter fun a ↦ labelWeight a == weights[i]!) w 3.25 darkColors[i]! true
  left := left ++ drawStarPath v path false ++
    label 42 643 "0 → 1 is the positive e₀ edge. Numbers match across the two views." pale "small"
  right := right ++ drawStarPath w path true ++
    rect 656 531 500 104 "#eef4f6" ++ rect 656 531 5 104 rust ++
    label 678 555 "ONE UNIT EDGE  /  r = 2.2  /  DEPTH 16" slate "eyebrow" ++
    label 678 590 "4,414 ≤ shortest word length ≤ 5,545" ink "section" ++
    label 678 613 "Lower bound from Galois conjugation · upper bound from an explicit word" slate "small"
  return frame "11" "One patch, two projections" "A one-sided Penrose patch · unit physical edges"
    "Magnify the coded disk sites" left right

/-! Schematics for the critical obstruction and the two-site contrast. -/

def portalMesh (x width : Float) (columns : Nat) : String := Id.run do
  let atPoint := fun i j : Nat ↦
    (x + i.toFloat*width/(columns-1).toFloat + (if j%2 == 0 then 0 else 9),
      205 + 66*j.toFloat + ((3*i+5*j)%7).toFloat*3)
  let mut mesh := ""
  for j in [:6] do
    for i in [:columns] do
      let a := atPoint i j
      if i+1 < columns then
        mesh := mesh ++ line a (atPoint (i+1) j) "#456278" 1.3
      if j+1 < 6 && (i+j)%2 == 0 then
        mesh := mesh ++ line a (atPoint i (j+1)) "#456278" 1.3
      mesh := mesh ++ dot a 3 "#69869c"
  return mesh

def portalPlate : String := Id.run do
  let mut left :=
    rect 202 168 220 392 "#1b3247" ++
    line (202,164) (202,563) "#809bb1" 1.5 "stroke-dasharray='5 6'" ++
    line (422,164) (422,563) "#809bb1" 1.5 "stroke-dasharray='5 6'" ++
    centeredLabel 202 153 "a<tspan baseline-shift='sub' font-size='10'>0</tspan> = l" pale "mono" ++
    centeredLabel 422 153 "a<tspan baseline-shift='sub' font-size='10'>0</tspan> = h" pale "mono" ++
    portalMesh 62 103 4 ++ portalMesh 229 151 5 ++ portalMesh 450 96 4
  for route in (#[#[(174,271),(202,286),(238,286)], #[(380,481),(422,484),(450,487)]] : Array (Array Point)) do
    left := left ++ line route[0]! route[1]! gold 2.4 ++ line route[1]! route[2]! gold 2.4 ++
      ring route[1]! 9 gold 1.4 ++ dot route[1]! 4.5 gold
  for stub in #[((238,406),(184,411)), ((380,340),(442,343))] do
    left := left ++ line stub.1 stub.2 "#8298aa" 1.5 "stroke-dasharray='4 5'" ++
      ring stub.2 4 "#8298aa" 1.2
  left := left ++
    dot (304.5,343) 9 cyan ++ ring (304.5,343) 15 cyan 1 ++
    label 324 337 "seed" cyan "mono" ++
    label 42 590 "Every continuing crossing meets a portal." "#e6eff7" ++
    badge 42 621 gold "Forbidden set F" pale ++
    badge 183 621 cyan "Allowed strip outputs A ∪ {seed}" pale ++
    label 42 647 "Schematic of the label strip · positions and counts are illustrative." pale "small"

  let atGrid := fun i j : Nat ↦ (687 + 62*i.toFloat, 466 - 32*j.toFloat)
  let marked : Array (Nat × Nat) := #[(5,0),(1,2),(0,4)]
  let intact : Array Nat := #[1,3,5,6,7]
  let mut right :=
    arrow "grid-climb" teal ++ arrow "grid-entry" rust ++
    label 656 126 "Mark every vertex that can reach F within one edge budget b." slate "small" ++
    line (687,194) (873,194) "#8ca1b3" ++ line (687,194) (687,203) "#8ca1b3" ++
    line (873,194) (873,203) "#8ca1b3" ++ centeredLabel 780 181 "first n columns (n = 4 shown)" slate
  for j in [:8] do
    for i in [:8] do
      let a := atGrid i j
      if i+1 < 8 then
        right := right ++ line a (atGrid (i+1) j) "#d9e3e9"
      if j+1 < 8 then
        right := right ++ line a (atGrid i (j+1)) "#d9e3e9"
  for j in intact do
    right := right ++ line (atGrid 2 j) (atGrid 0 j) teal 2 "marker-end='url(#grid-climb)'" ++
      line (atGrid 2 j) (atGrid 7 j) teal 2 "marker-end='url(#grid-climb)'"
  right := right ++ line (atGrid 0 0) (atGrid 2 0) rust 2.4 "marker-end='url(#grid-entry)'" ++
    line (atGrid 2 0) (atGrid 2 7) teal 2.4 "marker-end='url(#grid-climb)'"
  for j in [:8] do
    for i in [:8] do
      let a := atGrid i j
      if marked.contains (i,j) then
        right := right ++ line (a.1-5,a.2-5) (a.1+5,a.2+5) red 2.4 ++
          line (a.1-5,a.2+5) (a.1+5,a.2-5) red 2.4
      else
        right := right ++ dot a 3.7 (if intact.contains j || i == 2 then teal else "#a8bbc9")
  right := right ++ dot (atGrid 0 0) 5 rust ++ label 679 493 "row 0" rust "mono" ++
    badge 790 494 teal "Intact rows and column" ++ badge 1016 494 red "Marked vertex" ++
    rect 656 523 500 116 "#eef4f6" ++ rect 656 523 5 116 teal ++
    label 676 552 "Fewer than n marks leave an intact column and ≥ N−n rows." ink "small" ++
    label 676 580 "The route sends at least N(N−n) grid vertices into A ∪ {seed}." ink "small" ++
    label 676 611 "But multiplicity J permits at most J(|A| + 1) &lt; N(N−n)." red "note"
  return frame "12" "Sparse exits at the critical radius" "One site · the frame graph at R = √(3 + φ)"
    "An intact column reaches intact rows" left right

structure TurnTrace where
  sites : Array Label
  active : Array Bool

def actualTrace (w : List Char) (a : Label) : TurnTrace := Id.run do
  let mut sites := #[a]
  let mut active := #[]
  for l in w do
    let p := sites.back!
    let inside := (sq (diff p (turnCenter l))).le ⟨3,1⟩
    active := active.push inside
    sites := sites.push (if inside then fullTurn l p else p)
  return ⟨sites,active⟩

def sheetSite (t : Gold) : Label :=
  fullTurn 'B' (fullTurn 'B' (timesReal t chordDirection))

def traceArc (v : View) (color : String) (w : List Char) (t : TurnTrace) : String := Id.run do
  let mut svg := ""
  for i in [:w.length] do
    if t.active[i]! then
      let a := v.place (project t.sites[i]!)
      let b := v.place (project t.sites[i+1]!)
      let c := v.place (project (turnCenter w[i]!))
      let radius := Float.sqrt ((a.1-c.1)*(a.1-c.1)+(a.2-c.2)*(a.2-c.2))
      let sweep := if w[i]!.isUpper then 0 else 1
      svg := svg ++ s!"<path d='M {a.1} {a.2} A {radius} {radius} 0 0 {sweep} {b.1} {b.2}' fill='none' stroke='{color}' stroke-width='1.8' opacity='.72'/>" ++
        dot b 2.3 color
  let start := v.place (project t.sites[0]!)
  let finish := v.place (project t.sites.back!)
  return svg ++ dot start 4.2 color ++ ring finish 7.6 color 2.2

def chordScene (v : View) (w : List Char) (moving fixed : TurnTrace) : String :=
  let a := v.place (-1,0)
  let b := v.place (1,0)
  let r := v.scale*(4+tau).sqrt
  circle a.1 a.2 r "fill='#1f3b52' fill-opacity='.58' stroke='#446177'" ++
    circle b.1 b.2 r "fill='#234258' fill-opacity='.36' stroke='#446177'" ++
    dot a 2.9 pale ++ dot b 2.9 pale ++
    traceArc v gold w fixed ++ traceArc v cyan w moving

def drawTraceMask (w : List Char) (t : TurnTrace) (y : Float) (color tag : String) : String :=
  label 42 y tag pale "small" ++ String.join ((w.zipIdx).map fun (l,i) ↦
    let x := 215 + 14.6*i.toFloat
    if t.active[i]! then centeredLabel x y (String.singleton l) color "mono"
    else centeredLabel x y (String.singleton l) "#6e8ba3" "mono")

def pairedPlate : IO String := do
  let first := "bbabaBABBabAABABBB".toList
  let second := "bbabaBABabaaBAbbabaBABBB".toList
  let c : Gold := ⟨3,-2⟩
  let t₁ : Gold := c + ⟨-6,4⟩
  let t₂ : Gold := t₁ + ⟨-10,6⟩
  let other := scaled (-1) (sheetSite ⟨0,0⟩)
  let m₁ := actualTrace first (sheetSite c)
  let f₁ := actualTrace first other
  let m₂ := actualTrace second (sheetSite t₁)
  let f₂ := actualTrace second other
  check (first.length == 18 && second.length == 24 && m₁.sites.back! == sheetSite t₁ &&
    m₂.sites.back! == sheetSite t₂ && f₁.sites.back! == other && f₂.sites.back! == other &&
    m₁.sites[0]! != m₁.sites.back! && m₂.sites[0]! != m₂.sites.back! &&
    f₁.sites.any (· != other) && f₂.sites.any (· != other)) "Wrong critical paired-track itinerary"
  IO.println s!"Critical paired tracks: {first.length} and {second.length} letters; both opposite endpoints return"
  let left :=
    chordScene ⟨172,294,39⟩ first m₁ f₁ ++ chordScene ⟨450,294,39⟩ second m₂ f₂ ++
    centeredLabel 172 173 "0 → 1 · W₃₁ · 18 letters" cyan "mono" ++
    centeredLabel 450 173 "1 → 2 · W₃₂₃ · 24 letters" cyan "mono" ++
    dot (46,404) 4.2 pale ++ label 59 409 "start" pale "small" ++
    ring (118,404) 5 pale 1.5 ++ label 131 409 "end" pale "small" ++
    label 194 409 "A start inside an end ring returns to the same site." pale "small" ++
    line (42,431) (581,431) "#365269" ++
    drawTraceMask first m₁ 466 cyan "W₃₁ advancing site" ++
    drawTraceMask first f₁ 492 gold "W₃₁ returning site" ++
    line (42,512) (581,512) "#365269" ++
    drawTraceMask second m₂ 544 cyan "W₃₂₃ advancing site" ++
    drawTraceMask second f₂ 570 gold "W₃₂₃ returning site" ++
    label 42 628 "Color shows active letters. Muted letters are idle at that site." pale "small" ++
    label 42 649 "Lowercase turns clockwise · uppercase turns counterclockwise." pale "small"

  let q : Point := (779,245)
  let phasePoint := fun x : Float ↦ (q.1 + 76*(2*pi*x-pi/2).cos,q.2 + 76*(2*pi*x-pi/2).sin)
  let p₀ := phasePoint 0
  let p₁ := phasePoint tau
  let p₂ := phasePoint (2*tau-1)
  let mut right :=
    label 656 127 "A common word can advance either coordinate at r = R." slate "small" ++
    arrow "phase-arrow" teal ++ arrow "paired-i" teal ++ arrow "paired-j" rust ++
    ring q 76 "#d9e3e9" 1.3 ++
    s!"<path d='M {p₀.1} {p₀.2} A 76 76 0 1 1 {p₁.1} {p₁.2}' fill='none' stroke='{teal}' stroke-width='2.4' marker-end='url(#phase-arrow)'/>" ++
    centeredLabel q.1 (q.2+5) "+τ" teal "section" ++
    dot p₀ 4.7 teal ++ dot p₁ 4.7 teal ++ dot p₂ 4.7 teal ++
    centeredLabel p₀.1 (p₀.2-9) "0" slate "mono" ++
    label (p₁.1-16) (p₁.2+19) "1" slate "mono" ++
    label (p₂.1+10) (p₂.2+4) "2" slate "mono" ++
    label 907 202 "Irrational return" ink "section" ++
    label 907 232 "Add τ = φ − 1 modulo 1." slate ++
    label 907 260 "No phase repeats." slate ++
    label 907 288 "The other site returns for every" slate "small" ++
    label 907 310 "parameter in its opposite window." slate "small" ++
    line (656,359) (1156,359) "#d6e0e4" ++
    label 656 394 "Common words give an injective quadrant" ink "section"
  let grid := fun i j : Nat ↦ (729 + 53*i.toFloat, 566 - 43*j.toFloat)
  for j in [:4] do
    for i in [:4] do
      let a := grid i j
      if i < 3 then
        right := right ++ line a (grid (i+1) j) "#6da9a4" 1.45
      if j < 3 then
        right := right ++ line a (grid i (j+1)) "#c39371" 1.45
      right := right ++ dot a 4.2 ink
  right := right ++ line (grid 0 0) (grid 1 0) teal 3 "marker-end='url(#paired-i)'" ++
    line (grid 0 0) (grid 0 1) rust 3 "marker-end='url(#paired-j)'" ++
    label 699 594 "(0,0)" slate "mono" ++
    label 897 463 "(Pᵢ, −Pⱼ) → (Pᵢ₊₁, −Pⱼ)" teal "note" ++
    label 897 503 "(Pᵢ, −Pⱼ) → (Pᵢ, −Pⱼ₊₁)" rust "note" ++
    label 897 543 "Exchange disk centers for the second move." slate "small" ++
    label 656 635 "At most 24 letters per edge at equality, with the same word at both sites." slate "small"
  return frame "13" "Two tracks, one word at a time" "Exact turns at R · advancing site in cyan, returning site in gold"
    "A return that fixes the other track" left right

def planeResidualPlate (vertices : Array Label) (tiles : Array Rhomb) : IO String := do
  let p := physicalEdgeStart
  let q := physicalEdgeEnd
  let u := basis 1
  let t := basis 4
  let samples := #[(p,u),(q,u),(q,t)]
  let v : View := ⟨309,227,121⟩
  let mut points := #[]
  for (a,d) in samples do
    let num := add (scaled 4 a) d
    let nearest := vertices.filter fun b ↦
      (sq (diff num (scaled 4 b))).le (sq d)
    check (nearest == #[a] && (sq num).le ⟨144,0⟩) "Wrong nearest Penrose vertex for a sample"
    let (x,y) := project num
    points := points.push (v.place (x/4,y/4))
  IO.println "Classical residual: three exact nearest-vertex checks, two distinct residuals"
  let a := v.place (project p)
  let b := v.place (project q)
  let x := points[0]!
  let y := points[1]!
  let z := points[2]!
  let left :=
    "<defs><clipPath id='plane-patch'>" ++ rect 42 158 540 413 "#fff" ++ "</clipPath></defs>" ++
    arrow "residual-u" gold ++ arrow "residual-v" pink ++
    "<g clip-path='url(#plane-patch)'>" ++
    drawRhombs v tiles "#25495d" "#1e374c" "#3b5a70" ++
    dots vertices v 2.2 "#a9bed0" ++ "</g>" ++
    line a b cyan 2.4 "stroke-dasharray='5 5'" ++
    line a x gold 2.1 "marker-end='url(#residual-u)'" ++
    line b y gold 2.1 "marker-end='url(#residual-u)'" ++
    line b z pink 2.1 "marker-end='url(#residual-v)'" ++
    dot a 5 cyan ++ dot b 5 cyan ++ dot x 4 gold ++ dot y 4 gold ++ dot z 4 pink ++
    label (a.1-25) (a.2+8) "p" cyan "mono" ++ label (b.1-22) (b.2+8) "q" cyan "mono" ++
    label (x.1+10) (x.2-7) "x" gold "mono" ++ label (y.1+10) (y.2-7) "y" gold "mono" ++
    label (z.1+10) (z.2+12) "z" pink "mono" ++
    badge 42 608 gold "x = p + u, y = q + u" pale ++
    badge 265 608 pink "z = q + v, v ≠ u" pale ++
    label 42 642 "Subtract the nearest vertex to get the residual." pale "small"
  let mean : Point := (910,516)
  let plusSite : Point := (1025,466)
  let minusSite : Point := (795,566)
  let right :=
    label 656 126 "Above R, the residual can be stored in the disks." slate "small" ++
    rect 656 152 500 198 "#eef4f6" ++ rect 656 152 5 198 teal ++
    label 677 184 "One site per plane point" ink "section" ++
    label 677 211 "The Borel encoding F gives each residual a separate orbit." slate "small" ++
    line (715,261) (895,261) rust 2 ++
    dot (715,261) 7 rust ++ dot (895,261) 7 rust ++ dot (1047,261) 7 red ++
    centeredLabel 715 288 "F(x)" rust "mono" ++ centeredLabel 895 288 "F(y)" rust "mono" ++
    centeredLabel 1047 288 "F(z)" red "mono" ++
    centeredLabel 805 245 "same orbit" rust ++ centeredLabel 1047 245 "different orbit" red ++
    label 677 324 "The encoded image has area zero." slate "small" ++
    label 656 399 "Two sites store the residual as a difference" ink "section" ++
    label 656 429 "The mean gives the coded vertex. Divide the difference by 2σ to get u." slate "small" ++
    arrow "pair-residual" rust ++
    line minusSite plusSite "#b7cad3" 1.5 ++ line mean plusSite rust 2 "marker-end='url(#pair-residual)'" ++
    dot minusSite 5.5 teal ++ dot plusSite 5.5 teal ++ dot mean 6 rust ++
    label 1038 469 "z₊ = C<tspan baseline-shift='sub' font-size='10'>n</tspan>(p) + σu" teal "mono" ++
    label 656 578 "z₋ = C<tspan baseline-shift='sub' font-size='10'>n</tspan>(p) − σu" teal "mono" ++
    label 926 540 "mean C<tspan baseline-shift='sub' font-size='10'>n</tspan>(p)" rust "mono" ++
    label 656 629 "One word moves both sites along a Penrose edge at fixed u." slate "small"
  return frame "14" "A Penrose address and a residual" "Classical position x = p(x) + u(x) · p(x) a nearest vertex"
    "The residual is a classical coordinate" left right

def representativeWords : Array (Array Nat) :=
  #[#[0,0,1,1],#[0,1,0,1],#[0,1,1,0],#[0,0,0,0]]

def wordCells (x y : Float) (bits : Array Nat) (constant : Bool) : String := Id.run do
  let mut svg := ""
  for i in [:bits.size] do
    let cellX := x+33*i.toFloat
    let color := if constant then "#52697c" else if bits[i]! == 0 then cyan else gold
    svg := svg ++ rect cellX (y-22) 29 31 color ++
      centeredLabel (cellX+14.5) y (toString bits[i]!) (if constant then "#ffffff" else dark) "mono"
  return svg

def erasurePlate : IO String := do
  let mut left :=
    label 111 178 "REPRESENTATIVE" pale "eyebrow" ++ label 345 178 "COMPLEMENT" pale "eyebrow"
  for i in [:representativeWords.size] do
    let a := representativeWords[i]!
    let b := a.map (1-·)
    let y := 247 + 96*i.toFloat
    let extra := i == 3
    let tag := if extra then "extra" else s!"|{i}⟩"
    left := left ++
      rect 42 (y-41) 540 71 (if extra then "#1a2d3d" else "#203649") ++
      label (if extra then 51 else 59) y tag (if extra then pale else "#ffffff") "mono" ++
      label 95 (y+4) "(" pale "section" ++ wordCells 111 y a extra ++
      centeredLabel 301 (y+2) "+" (if extra then pale else "#ffffff") "section" ++
      wordCells 345 y b extra ++ label 480 (y+4) ")" pale "section" ++
      label 506 y "/ √2" pale "mono"
  left := left ++
    badge 42 613 cyan "0 = site A" pale ++ badge 162 613 gold "1 = site B" pale ++
    label 42 641 "The constant complement pair is available when the alphabet is a block." pale "small"

  let mut right :=
    label 656 126 "Example with register 1 erased. The surviving positions stay ordered." slate "small" ++
    label 674 180 "LOGICAL" slate "eyebrow" ++ label 778 180 "SURVIVING POSITIONS" slate "eyebrow" ++
    label 1005 180 "SINGLETON AT" slate "eyebrow" ++
    centeredLabel 797 206 "2" slate "mono" ++ centeredLabel 870 206 "3" slate "mono" ++
    centeredLabel 943 206 "4" slate "mono"
  for i in [:3] do
    let a := representativeWords[i]!
    let row := a.extract 1 4
    let ys : Float := 245 + 60*i.toFloat
    let one := (Array.range 3).find? fun j ↦ row[j]! == 0
    check (one == some i) "Wrong displayed singleton position"
    let pairConnector := if i == 1 then
        s!"<path d='M797 {ys-5} Q870 {ys-51} 943 {ys-5}' fill='none' stroke='#a6ddd6' stroke-width='2'/>"
      else
        let x := if i == 0 then 870 else 797
        line (x,ys-5) (x+73,ys-5) "#a6ddd6" 2
    right := right ++ line (656,ys+22) (1156,ys+22) "#dce6ea" ++
      centeredLabel 704 ys s!"|{i}⟩" ink "mono" ++ pairConnector ++
      centeredLabel 1077 ys (toString (i+2)) rust "mono"
    for j in [:3] do
      let x := 797 + 73*j.toFloat
      let singleton := j == i
      right := right ++ dot (x,ys-5) 17 (if singleton then "#f4e1d3" else "#e1f3ef") ++
        centeredLabel x ys (if singleton then "U" else "V") (if singleton then rust else teal) "mono"
  for erased in [:4] do
    for k in [:3] do
      let w := representativeWords[k]!
      for lost in [:2] do
        let row := (Array.range 4).filterMap (fun j ↦
          if erased == j then none else some (if w[erased]! == lost then w[j]! else 1-w[j]!))
        check ((row.filter (· == lost)).size == 1) "The erased bit must survive once"
        let equalityClass := row.map (· == lost)
        for l in [:k] do
          let v := representativeWords[l]!
          let other := (Array.range 4).filterMap (fun j ↦ if erased == j then none else some (v[j]! == v[erased]!))
          check (equalityClass != other) "Two logical states have the same equality classes"
  IO.println "Erasure qutrit: all four known erasures and both lost-bit branches retain distinct equality classes"

  right := right ++
    label 656 424 "U occurs once and V twice, even after a common relabeling." slate "small" ++
    label 656 448 "These classes identify a logical basis tuple for coherent recovery." slate "small" ++
    rect 656 477 500 145 "#eef4f6" ++
    label 677 500 "SHARP DIMENSION IN THE CLOSED DISK UNION" slate "eyebrow" ++
    line (906,519) (906,606) "#cbd9df" ++
    centeredLabel 778 562 "4" teal "title" ++ centeredLabel 1025 562 "3" rust "title" ++
    centeredLabel 778 593 "0 ≤ r &lt; S" ink "mono" ++ centeredLabel 1025 593 "r ≥ S" ink "mono" ++
    label 656 649 "S = 2√(4 − √5). The upper bounds allow arbitrary complex amplitudes." slate "small"
  return frame "15" "Four registers protect a qutrit" "One known erasure · a common unknown permutation of physical sites"
    "Equality classes survive relabeling" left right

/-! The two one-sided Penrose patches, selected by the value and slope at zero. -/

def defectWeights : Array Int := #[1,2,-2,-1]

/-- The exact doubled component along ζʲ, physically or under the star map. -/
def doubledComponent (a : Label) (j : Nat) (internal := false) : Gold :=
  (Array.range 5).foldl (fun sum i ↦
    sum + (doubleCos ((if internal then 2 else 1) * (i+5-j))).scale a[i]!) ⟨0,0⟩

def penroseMargin (a : Label) (j : Nat) : Gold :=
  let w := labelWeight a
  let scale : Gold := if w.natAbs == 1 then ⟨0,1⟩ else ⟨1,1⟩
  let orientation : Int := if w == 1 || w == -2 then 1 else -1
  scale + (doubledComponent a j true).scale orientation

def sideAtZero (a : Label) (sign : Int) : Bool :=
  (Array.range 5).all fun j ↦
    let margin := penroseMargin a j
    let w := labelWeight a
    let orientation : Int := if w == 1 || w == -2 then 1 else -1
    margin.nonneg && (margin != ⟨0,0⟩ || ((doubleCos (2*j)).scale (sign*orientation)).nonneg)

/-- The doubles of the signed distances from zero to the four lines of each normal. -/
def defectLevels : Array Gold := #[⟨-1,1⟩,⟨2,-1⟩,⟨-2,1⟩,⟨1,-1⟩]

def Gold.toFloat (g : Gold) : Float := g.a.toFloat + g.b.toFloat * (1+tau)

def defectSegment (v : View) (level : Gold) (j : Nat) (active : Bool) : String :=
  let θ := angle j
  let d := level.toFloat / 2
  let half := (64-d*d).sqrt
  let endpoint (t : Float) := v.place (d*θ.cos-t*θ.sin, d*θ.sin+t*θ.cos)
  line (endpoint (-half)) (endpoint half) (if active then "#3e596a" else "#30495c")
    (if active then 1.1 else 0.8) (if active then "" else "stroke-dasharray=\"3 5\"")

def defectPlate (shared even odd : Array Label) (hits : Array (Array (Array Label))) : String := Id.run do
  let v : View := ⟨312,377,27.5⟩
  let mut field := ring (v.x,v.y) (8*v.scale) "#547185"
  for l in [:4] do
    for j in [:5] do
      field := field ++ defectSegment v defectLevels[l]! j (!hits[l]![j]!.isEmpty)
  let left := field ++ dots shared v 1.65 "#9eb4c6" ++ dots even v 3.25 gold ++ dots odd v 3.25 cyan ++
    ring (v.place (1,0)) 6.2 cyan 1.15 ++
    badge 42 635 "#9eb4c6" s!"{shared.size} shared" pale ++
    badge 200 635 gold s!"{even.size} even only" pale ++
    badge 369 635 cyan s!"{odd.size} odd only" pale
  let u : View := ⟨782,251,100⟩
  let witness := u.place (1,0)
  let mut diagram := polygon ((Array.range 5).map (fun j ↦ u.place (project (basis j))))
    "fill=\"#eaf4f3\" stroke=\"#adc5ce\" stroke-width=\"1.3\""
  for j in [1,4] do
    diagram := diagram ++ line witness (u.place (project (basis j))) teal 2
  let axis := "marker-end=\"url(#penrose-in)\""
  let axisOut := "marker-end=\"url(#penrose-out)\""
  diagram := diagram ++ "<defs>" ++ arrow "penrose-in" teal ++ arrow "penrose-out" rust ++ "</defs>" ++
    line (witness.1-7,witness.2) (witness.1-51,witness.2) teal 1.6 axis ++
    line (witness.1+7,witness.2) (witness.1+46,witness.2) rust 1.6 axisOut ++ dot witness 4 ink ++
    centeredLabel 838 235 "−ε" teal "mono" ++ centeredLabel 908 235 "+ε" rust "mono" ++
    label 860 297 "P*(e₀) = 1" ink "mono"
  let mut matrix := label 656 473 "CHANGED VERTICES ON EACH LINE" slate "eyebrow"
  let levelNames := #["φ − 1", "2 − φ", "φ − 2", "1 − φ"]
  for j in [:5] do
    matrix := matrix ++ centeredLabel (888+60*j.toFloat) 500 s!"{j}" slate "mono"
  matrix := matrix ++ label 671 500 "2 × offset" slate "small" ++ label 778 500 "normal j" slate "small" ++
    line (656,510) (1156,510) "#cfdae0"
  for l in [:4] do
    let y := 533+28*l.toFloat
    matrix := matrix ++ label 671 y levelNames[l]! ink "mono"
    for j in [:5] do
      let sites := hits[l]![j]!
      let e := (sites.filter even.contains).size
      let o := sites.size-e
      let content := if e == 0 then s!"{o} odd" else if o == 0 then s!"{e} even" else s!"{e}/{o}"
      matrix := matrix ++ centeredLabel (888+60*j.toFloat) y content (if e == 0 then teal else rust)
  let right := label 656 133 "INTERNAL WINDOW · WEIGHT ONE" slate "eyebrow" ++
    diagram ++ label 966 222 "Odd shift enters both" teal ++ label 966 248 "tight half-planes." teal ++
    label 966 285 "Even shift exits both." rust ++
    label 656 383 "Conjugate each tight equality to the physical plane." ink ++
    label 656 412 "2 Re(z ζ̄ʲ) = −ψ c′" slate "mono" ++ label 881 412 "ψ = 1 − φ" slate "mono" ++
    line (656,442) (1156,442) "#cfdae0" ++ matrix ++
    label 656 649 "All twenty lines are populated. A vertex can count on two lines." slate "small"
  return frame "16" "The two Penrose limits" "Observer 9 · exact one-sided selection · closed disk of radius 8"
    "A tie changes the selected side" left right

def checkDefect (recovered : Array Label) : IO String := do
  let candidates := defectWeights.flatMap fun w ↦ boundedLabels 8 2 5 w
  let evenPatch := candidates.filter (sideAtZero · 1)
  let oddPatch := candidates.filter (sideAtZero · (-1))
  let shared := evenPatch.filter oddPatch.contains
  let even := evenPatch.filter fun a ↦ !oddPatch.contains a
  let odd := oddPatch.filter fun a ↦ !evenPatch.contains a
  let changed := even ++ odd
  let hits := defectLevels.map fun level ↦ (Array.range 5).map fun j ↦
    changed.filter fun a ↦ doubledComponent a j == level
  check (sameLabels evenPatch recovered && shared.size == 200 && even.size == 46 && odd.size == 46 &&
    hits.all (·.all (fun sites ↦ !sites.isEmpty))) "Radius-eight defect counts or observation replay failed"
  check (odd.contains (basis 0) && sameLabels (even.map (scaled (-1))) odd)
    "Penrose defect parity or witness failed"
  for a in changed do
    let l := (defectWeights.findIdx? (· == labelWeight a)).getD 4
    check (l < 4 && (Array.range 5).any (fun j ↦ penroseMargin a j == ⟨0,0⟩) &&
      (Array.range 5).all (fun j ↦ penroseMargin a j != ⟨0,0⟩ ||
        hits[l]![j]!.contains a)) "A tight Penrose equality missed its corresponding physical line"
  IO.println s!"Exact Penrose defect in radius 8: {shared.size} shared, {even.size} even only, {odd.size} odd only"
  for l in [:4] do
    for j in [:5] do
      let sites := hits[l]![j]!
      let evenCount := (sites.filter even.contains).size
      let witness := sites[0]?.map (·.toList)
      IO.println s!"  weight {defectWeights[l]!}, normal {j}: {evenCount} even, {sites.size-evenCount} odd; witness {witness}"
  return defectPlate shared even odd hits

/-! Numerical crossings for the signed logistic word and the scaled rim experiment. -/

def pointSq (z : Point) : Float := z.1*z.1 + z.2*z.2

def subtractPoint (z w : Point) : Point := (z.1-w.1,z.2-w.2)

def reflectCenters (z : Point) : Point := (1-z.1,-z.2)

def conjugatePoint (z : Point) : Point := (z.1,-z.2)

def rotatePoint (z : Point) (t : Float) : Point :=
  (t.cos*z.1-t.sin*z.2,t.sin*z.1+t.cos*z.2)

def logisticTurns (x : Float) : Float := 2 / (1+x.exp)

def inverseTurns (t : Float) : Float := ((2-t)/t).log

def scaledRadius (h : Float) (z : Point) : Float := (pointSq z - 1)/h

def smoothStep (s h : Float) (z : Point) : Point :=
  reflectCenters (rotatePoint z (2*pi*s*logisticTurns (scaledRadius h z)))

/-- Replay the literal word, recomputing the distance before every letter. -/
def smoothLetters (s h : Float) (n : Nat) (z : Point) : Point := Id.run do
  let mut w := z
  for k in [:4*n] do
    let c : Float := if k < 2*n then 0 else 1
    let offset := (w.1-c,w.2)
    let frac := s * logisticTurns (scaledRadius h offset) / (2*n.toFloat)
    let rotated := rotatePoint offset (2*pi*frac)
    w := (c+rotated.1,rotated.2)
  return w

/-- Two squared radii and the sign of the imaginary part determine one site. -/
def rimSite (upper : Bool) (left right : Float) : Point :=
  let re := (1+left-right)/2
  let im := (left-re*re).sqrt
  (re,if upper then im else -im)

structure CyclicRimWord where
  upper : Array Bool
  winding : Array Nat

def cyclicRimWords (period : Nat) : Array CyclicRimWord := Id.run do
  let mut words := #[]
  for mask in [:2^period] do
    let upper := (Array.range period).map fun j ↦ (mask / 2^j) % 2 == 1
    let mut windings : Array (Array Nat) := #[#[]]
    for j in [:period] do
      let sign := upper[j]!
      let next := upper[(j+1)%period]!
      let allowed := if sign != next then #[1] else if sign then #[1,2] else #[0,1]
      windings := windings.flatMap fun initial ↦ allowed.map initial.push
    words := words ++ windings.map (⟨upper,·⟩)
  return words

def scaledAngle (h x y : Float) : Float := ((1+h*(x-y))/(2*(1+h*x).sqrt)).acos

def solveCyclicRim (h : Float) (word : CyclicRimWord) : IO (Array Point × Float) := do
  let period := word.upper.size
  let indices := Array.range period
  let mut xs : Array Float := indices.map (fun _ ↦ 0)
  let mut converged := false
  for _ in [:80] do
    let next := indices.map fun j ↦
      let k := (j+1)%period
      let x := xs[j]!
      let prevAngle := scaledAngle h x xs[(j+period-1)%period]!
      let nextAngle := scaledAngle h x xs[k]!
      let orient (i : Nat) (a : Float) := if word.upper[i]! then a else -a
      inverseTurns (word.winding[j]!.toFloat - (orient j prevAngle + orient k nextAngle)/(2*pi))
    converged := indices.all (fun j ↦ (next[j]!-xs[j]!).abs ≤ 1e-13)
    xs := next
    if converged then break
  check (converged && xs.all (fun x ↦ x.abs ≤ 3)) "Scaled rim recurrence failed to converge in the box"
  let sites := indices.map fun j ↦ rimSite word.upper[j]! ((1 : Float)+h*xs[j]!)
    ((1 : Float)+h*xs[(j+period-1)%period]!)
  let mut residual : Float := 0
  for j in [:period] do
    let z := sites[j]!
    let k := (j+1)%period
    for sign in [true,false] do
      let s : Float := if sign then 1 else -1
      let start := if sign then z else conjugatePoint z
      let finish := if sign then sites[k]! else conjugatePoint sites[k]!
      let reflected := reflectCenters finish
      let x := scaledRadius h start
      let angleChange := Float.atan2 start.2 start.1 - Float.atan2 reflected.2 reflected.1
      let winding := s*logisticTurns x + angleChange/(2*pi)
      let error := (pointSq (subtractPoint (smoothStep s h start) finish)).sqrt
      check (error ≤ 1e-11 && x.abs ≤ 3 && (scaledRadius h (reflectCenters start)).abs ≤ 3 &&
        decide (start.2 > 0) == (word.upper[j]! == sign) && (winding-s*word.winding[j]!.toFloat).abs ≤ 1e-11)
        "Scaled rim orbit failed independent forward replay"
      residual := max residual error
  return (sites,residual)

/-- Sort first coordinates so distant pairs can be skipped in the separation check. -/
def nearestSquared (sites : Array Point) : Float := Id.run do
  let sorted := sites.qsort (fun a b ↦ a.1 ≤ b.1)
  let mut best : Float := 4
  for i in [:sorted.size] do
    for j in [i+1:sorted.size] do
      let d := subtractPoint sorted[j]! sorted[i]!
      if d.1*d.1 > best then break
      best := min best (pointSq d)
  return best

def checkCyclicRims : IO Unit := do
  for h in [0.01,0.005] do
    for n in [1,2,3,4] do
      let words := cyclicRimWords (2*n)
      let mut sites := #[]
      let mut residual : Float := 0
      for word in words do
        let (orbit,error) ← solveCyclicRim h word
        sites := sites.push orbit[0]!
        residual := max residual error
      let separation := (nearestSquared sites).sqrt
      check (sites.size == 9^n+1 && separation > 0) "Periodic rim count or site distinctness failed"
      IO.println s!"Rim h={h}, W^{n}: {sites.size} candidates; maximum step residual {residual*1e15}e-15; minimum separation {separation*1e12}e-12"

def crossingSite (h t : Float) : Point := rimSite true (1+h*inverseTurns t) 1

def smoothPalette : Array String := #[cyan,gold,pink,"#f5f9ff"]

def smoothPlate (h : Float) (sites : Array Point) : String := Id.run do
  let v : View := ⟨250,302,131⟩
  let mut rims := ""
  for c in ([0,1] : List Nat) do
    let center := v.place (c.toFloat,0)
    rims := rims ++ ring center v.scale "#7b94a9" 1.6
    for t in [0.25,0.75,1.25,1.75] do
      rims := rims ++ ring center (v.scale*(1+h*inverseTurns t).sqrt) cyan 0.27
    let dx : Float := if c == 0 then -17 else 17
    rims := rims ++ dot center 3 pale ++ centeredLabel (center.1+dx) (center.2+21) s!"{c}" pale "mono"
  for σ in [1,-1] do
    rims := rims ++ ring (v.place (0.5,σ*(0.75 : Float).sqrt)) 6 cyan 1.3
  let chart : View := ⟨213,562,18⟩
  let bands : Array (Float × Float) := #[(inverseTurns 0.75,inverseTurns 0.25),(inverseTurns 1.75,inverseTurns 1.25)]
  let mut plot := ""
  for (lo,hi) in bands do
    for (low,high) in bands do
      let corner := chart.place (lo,high)
      plot := plot ++ rect corner.1 corner.2 ((hi-lo)*chart.scale) ((high-low)*chart.scale) "#385063"
  plot := plot ++ line (164,562) (262,562) "#8da5b9" ++ line (213,605) (213,519) "#8da5b9" ++
    label 268 567 "x₀" pale "mono" ++ label 221 521 "x₁" pale "mono"
  let mut legend := ""
  for i in [:sites.size] do
    let z := sites[i]!
    let scaled := chart.place (scaledRadius h z,scaledRadius h (smoothStep (-1) h z))
    plot := plot ++ dot scaled 3 smoothPalette[i]!
    legend := legend ++ badge (342+96*(i%2).toFloat) (552+30*(i/2).toFloat) smoothPalette[i]!
      s!"{i/2}{i%2}" pale
  let left := rims ++ line (42,455) (582,455) "#385063" ++
    label 42 484 "UPPER CROSSING · SCALED RIM COORDINATES" cyan "eyebrow" ++
    plot ++ legend ++
    label 42 639 "x₀ = (|z|²−1)/h, x₁ = (|T(z)|²−1)/h · dots show numerical examples" pale "small"
  let a := smoothStep (-1) h (crossingSite h 0.25)
  let b := smoothStep (-1) h (crossingSite h 0.75)
  let low := ((pointSq a * 1000 + 0.5).toUInt64.toNat)
  let high := ((pointSq b * 1000 + 0.5).toUInt64.toNat)
  let mut crossing := "<defs>" ++ arrow "crossing-arrow" slate ++ "</defs>"
  for i in [:2] do
    let y := 218+50*i.toFloat
    crossing := crossing ++ rect 656 (y-24) 146 36 "#eef4f6" ++
      centeredLabel 729 y (if i == 0 then "[¼, ¾]" else "[1¼, 1¾]") ink "mono" ++
      line (820,y-6) (871,y-6) slate 1.2 "marker-end=\"url(#crossing-arrow)\"" ++
      centeredLabel 945 y "below a²" teal "small" ++ centeredLabel 1076 y "above b²" rust "small"
  let right := label 656 133 "A subpath in each turn strip crosses again under T(z) = 1 − A(z)." slate "small" ++
    label 656 174 "TURN STRIP" slate "eyebrow" ++ label 884 174 "FIRST RADIUS² AFTER T" slate "eyebrow" ++ crossing ++
    label 656 312 "At the strip ends, A(z) = ±iz and |T(z)−1| = |z|." ink ++
    label 656 338 "Each pair straddles [a²,b²], where a = 0.95 and b = 1.05." slate "small" ++
    label 656 362 s!"Example squared radii ≈ {low/1000}.{low%1000} and {high/1000}.{high%1000}. Bounds are 0.9025 and 1.1025." slate "small" ++
    line (656,389) (1156,389) "#cfdae0" ++
    label 656 424 "Two choices at each of two half steps" ink ++
    label 656 452 "W = T² gives symbols 00, 01, 10, 11 in one full word." slate "small" ++
    rect 656 486 500 109 "#eef4f6" ++ line (905,501) (905,580) "#cfdae0" ++
    centeredLabel 780 520 "CLOSED SHARP WORD" slate "eyebrow" ++
    centeredLabel 780 560 "Identity" ink "section" ++
    centeredLabel 1030 520 "SMOOTH WORD ON K" slate "eyebrow" ++
    centeredLabel 1030 560 "Entropy ≥ log 4" teal "section" ++
    label 656 634 "The theorem gives every infinite sequence of the four symbols." slate "small"
  return frame "17" "One word, four choices" "Clockwise order five · ten turns about 0, then ten about 1 · h = 0.01"
    "Two crossings in one word" left right

def checkSmooth : IO String := do
  let h : Float := 0.01
  let mut seeds := #[]
  for i in [:4] do
    let word : CyclicRimWord := ⟨#[false,false],#[i/2,i%2]⟩
    let (orbit,_) ← solveCyclicRim h word
    let z := conjugatePoint orbit[0]!
    let w := smoothStep (-1) h z
    let readings := #[logisticTurns (scaledRadius h z),logisticTurns (scaledRadius h w)]
    for j in [:2] do
      let lo := 0.25 + word.winding[j]!.toFloat
      check (lo ≤ readings[j]! && readings[j]! ≤ lo+0.5) "Smooth example missed its coding strip"
    check (pointSq (subtractPoint z (smoothLetters (-1) h 5 z)) ≤ 1e-20 &&
      pointSq (subtractPoint z (smoothStep (-1) h w)) ≤ 1e-20)
      "Literal smooth word failed to replay the plotted example"
    seeds := seeds.push z
    IO.println s!"Clockwise symbol {i/2}{i%2}: z={z}; turns {readings}"
  for t in [0.25,1.25] do
    let start := crossingSite h t
    let finish := crossingSite h (t+0.5)
    check (pointSq (smoothStep (-1) h start) < 0.95^2 && pointSq (smoothStep (-1) h finish) > 1.05^2 &&
      (pointSq (reflectCenters (smoothStep (-1) h start)) - pointSq start).abs ≤ 1e-12)
      "Numerical crossing ends failed"
  checkCyclicRims
  return smoothPlate h seeds

def main : IO Unit := do
  let pts := boundedLabels 12 5 8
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
  check (localPts.all (stableAt 3 2 5)) "Fibonacci ratio bracket did not certify the tail"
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
  writePlate "05-cycle" (← checkCycle)
  let (penrose, vertices, tiles) ← checkPenrose
  writePlate "06-penrose" penrose
  writePlate "07-deep-ring" (← checkRing)
  writePlate "08-covering" (← checkCovering vertices tiles)
  writePlate "09-fold-code" (← checkFoldCode)
  writePlate "10-fold-overlap" (← checkFoldOverlap)
  writePlate "11-star-image" (← starPlate vertices tiles)
  writePlate "12-portal-obstruction" portalPlate
  writePlate "13-paired-tracks" (← pairedPlate)
  writePlate "14-plane-residual" (← planeResidualPlate vertices tiles)
  writePlate "15-erasure-qutrit" (← erasurePlate)
  writePlate "16-penrose-defect" (← checkDefect vertices)
  writePlate "17-smooth-word" (← checkSmooth)

end WallPlates

def main := WallPlates.main

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import Std

/-! Generate the paired radius plates with `lean --run scripts/plates/RadiusPlates.lean`.
The diagrams use floating-point coordinates and run numerical consistency checks.
The proof notes link to the exact calculations. -/

namespace RadiusPlates

structure Point where
  x : Float
  y : Float
  deriving Inhabited

instance : Add Point := ⟨fun z w ↦ ⟨z.x + w.x, z.y + w.y⟩⟩
instance : Sub Point := ⟨fun z w ↦ ⟨z.x - w.x, z.y - w.y⟩⟩
instance : Neg Point := ⟨fun z ↦ ⟨-z.x, -z.y⟩⟩

def Point.scale (z : Point) (k : Float) : Point := ⟨k * z.x, k * z.y⟩
def Point.norm (z : Point) : Float := (z.x * z.x + z.y * z.y).sqrt
def Point.rotate (z : Point) (angle : Float) : Point :=
  ⟨angle.cos * z.x - angle.sin * z.y, angle.sin * z.x + angle.cos * z.y⟩

structure View where
  origin : Point
  scale : Float

def View.place (v : View) (z : Point) : Point :=
  ⟨v.origin.x + z.x * v.scale, v.origin.y - z.y * v.scale⟩

def pi : Float := 3.141592653589793
def origin : Point := ⟨0, 0⟩
def leftCenter : Point := ⟨-1, 0⟩
def rightCenter : Point := ⟨1, 0⟩

def turn (center : Point) (angle : Float) (z : Point) : Point :=
  center + (z - center).rotate angle

def halfAngle (order : Nat) : Float := pi / order.toFloat
def tip (order : Nat) : Point :=
  let a := halfAngle order
  ⟨0, a.sin / a.cos⟩

def necklaceRadius (order : Nat) : Float :=
  let a := halfAngle order
  (1 / (a.cos * a.cos) + 16 * a.sin * a.sin).sqrt

def necklaceLeft (order : Nat) : Array Point :=
  (Array.range order).map fun k ↦ turn leftCenter (-2 * halfAngle order * k.toFloat) (tip order)

def epsilon : Float := 1e-9
def close (x y : Float) : Bool := (x - y).abs < epsilon
def samePoint (a b : Point) : Bool := close (a - b).norm 0

def check (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

/-! SVG primitives and the two-panel frame. -/

def dark := "#101c2c"
def navy := "#1b3147"
def ink := "#19334a"
def pale := "#b6c6d6"
def slate := "#52697c"
def cyan := "#85e8e1"
def teal := "#067e78"
def gold := "#ffc875"
def rust := "#9b4b18"
def pink := "#fa9aaf"
def red := "#a62d51"
def white := "#f5f9ff"
def grid := "#dce5eb"

def circle (z : Point) (r : Float) (style : String) : String :=
  s!"<circle cx='{z.x}' cy='{z.y}' r='{r}' {style}/>\n"

def dot (z : Point) (r : Float) (fill : String) : String :=
  circle z r s!"fill='{fill}'"

def ring (z : Point) (r : Float) (color : String) (width : Float := 1) (extra := "") :
    String :=
  circle z r s!"fill='none' stroke='{color}' stroke-width='{width}' {extra}"

def rect (x y w h : Float) (fill : String) : String :=
  s!"<rect x='{x}' y='{y}' width='{w}' height='{h}' fill='{fill}'/>\n"

def line (a b : Point) (color : String) (width : Float := 1) (extra := "") : String :=
  s!"<line x1='{a.x}' y1='{a.y}' x2='{b.x}' y2='{b.y}' stroke='{color}' stroke-width='{width}' {extra}/>\n"

def label (x y : Float) (message : String) (color := ink) (cls := "note") (anchor := "start") :
    String :=
  s!"<text x='{x}' y='{y}' class='{cls}' fill='{color}' text-anchor='{anchor}'>{message}</text>\n"

def polygon (points : Array Point) (style : String) : String :=
  let xy := points.toList.map fun z ↦ s!"{z.x},{z.y}"
  s!"<polygon points='{String.intercalate " " xy}' {style}/>\n"

def arc (start finish : Point) (radius : Float) (clockwise : Bool) (style : String) : String :=
  let sweep := if clockwise then "1" else "0"
  s!"<path d='M {start.x} {start.y} A {radius} {radius} 0 0 {sweep} {finish.x} {finish.y}' {style}/>\n"

def arrowHead (start finish : Point) (color : String) : String :=
  let back := start - finish
  let along := back.scale (8 / back.norm)
  let side : Point := ⟨-along.y / 2, along.x / 2⟩
  polygon #[finish, finish + along + side, finish + along - side] s!"fill='{color}'"

def arcArrow (v : View) (center start : Point) (angle : Float) (color : String) : String :=
  let sign : Float := if angle < 0 then -1 else 1
  let finish := turn center (angle - sign * 0.062) start
  let tail := turn center (angle - sign * 0.15) start
  arc (v.place start) (v.place finish) ((start - center).norm * v.scale) (angle < 0)
    s!"fill='none' stroke='{color}' stroke-width='2.5'" ++
  arrowHead (v.place tail) (v.place finish) color

def badge (x y : Float) (color message : String) (font := pale) : String :=
  dot ⟨x, y - 4⟩ 4 color ++ label (x + 13) y message font "small"

def frame (number title subtitle proofTitle description left right : String) : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 1200 680' role='img' aria-labelledby='title desc'>\n" ++
  s!"<title id='title'>{title} — {proofTitle}</title>\n<desc id='desc'>{description}</desc>\n" ++
  "<style>.title{font:34px Georgia,serif}.section{font:27px Georgia,serif}.note{font:16px -apple-system,BlinkMacSystemFont,Segoe UI,sans-serif}.small{font:14px -apple-system,BlinkMacSystemFont,Segoe UI,sans-serif}.mono{font:14px ui-monospace,monospace}.eyebrow{font:12px ui-monospace,monospace;letter-spacing:1.6px}.number{font:bold 14px -apple-system,BlinkMacSystemFont,Segoe UI,sans-serif}</style>\n" ++
  rect 0 0 1200 680 "#eef1f3" ++ rect 12 12 600 656 dark ++ rect 624 12 564 656 "#fff" ++
  label 42 53 ("TWO-DISK RADII  /  " ++ number) cyan "eyebrow" ++
  label 42 96 title white "title" ++ label 42 126 subtitle pale "small" ++
  label 656 53 "GEOMETRY" teal "eyebrow" ++ label 656 96 proofTitle ink "section" ++ left ++ right ++
  "</svg>\n"

def checkNecklace : IO Unit := do
  let left := necklaceLeft 7
  let right := left.map Neg.neg
  let radius := necklaceRadius 7
  let secant := 1 / (halfAngle 7).cos
  check (secant < 2 && 2 < radius) "The order-seven radii are out of order"
  for (points, own, other) in [(left, leftCenter, rightCenter), (right, rightCenter, leftCenter)] do
    for k in [:7] do
      let z := points[k]!
      let distance := (z - other).norm
      check (close (z - own).norm secant) s!"Necklace vertex {k} has the wrong own-centre distance"
      check ((points.filter (samePoint z)).size == 1) "Duplicate vertex in a heptagon"
      if k < 2 then
        check (close distance secant) "Shared vertex has wrong opposite-centre distance"
      else if k == 2 || k == 6 then
        check (close distance radius) "First contact misses the opposite rim"
        check (!(left ++ right).any (samePoint (turn other (-2 * halfAngle 7) z)))
          "First opposite turn did not leave the necklace"
      else
        check (distance > radius + epsilon) "An unmarked vertex hits the opposite disk"
  check ((left.filter fun z ↦ right.any (samePoint z)).size == 2)
    "The two heptagons must share exactly two vertices"

def necklacePlate : String := Id.run do
  let radius := necklaceRadius 7
  let left := necklaceLeft 7
  let right := left.map Neg.neg
  let v : View := ⟨⟨312, 372⟩, 86⟩
  let ca := v.place leftCenter
  let cb := v.place rightCenter
  let mut field := dot ca (radius * v.scale) navy ++ dot cb (radius * v.scale) navy ++
    ring ca (radius * v.scale) "#546f85" 1.2 ++ ring cb (radius * v.scale) "#546f85" 1.2 ++
    polygon (left.map v.place) s!"fill='#244c59' stroke='{cyan}' stroke-width='2'" ++
    polygon (right.map v.place) s!"fill='#463647' stroke='{pink}' stroke-width='2'" ++
    dot ca 3 white ++ dot cb 3 white ++
    label ca.x (ca.y + 21) "−1" pale "mono" "middle" ++
    label cb.x (cb.y + 21) "+1" pale "mono" "middle"
  for (points, color) in [(left, cyan), (right, pink)] do
    for k in [2:7] do
      let z := v.place points[k]!
      if k == 2 || k == 6 then
        field := field ++ dot z 8 dark ++ ring z 7 gold 2 ++ dot z 3 color
      else
        field := field ++ dot z 4.5 color
  for k in [:2] do
    field := field ++ dot (v.place left[k]!) 5 white
  let q := v.place left[0]!
  let p := v.place left[6]!
  field := field ++ label (q.x + 12) (q.y + 5) "q" white "mono" ++
    label (p.x - 12) (p.y - 15) "p" gold "mono" "middle" ++
    badge 42 592 cyan "Left heptagon" ++ badge 170 592 pink "Right heptagon" ++
    badge 307 592 white "Shared tip" ++ badge 415 592 gold "Rim contact" ++
    label 42 628 "All 12 vertices lie strictly inside at least one disk." pale "small"
  let w : View := ⟨⟨932, 319⟩, 116⟩
  let q := left[0]!
  let p := left[6]!
  let reached := turn rightCenter (2 * halfAngle 7) p
  let r := radius * w.scale
  let near := turn rightCenter (-0.25) p
  let far := turn rightCenter (2 * halfAngle 7 + 0.16) p
  let wp := w.place p
  let wq := w.place q
  let wz := w.place reached
  let wa := w.place leftCenter
  let wb := w.place rightCenter
  let proof := label 656 132 "A and B are counterclockwise turns about −1 and +1." slate "small" ++
    line wa wb grid 1 "stroke-dasharray='4 5'" ++
    line wp wb "#b3a17e" 1.3 "stroke-dasharray='4 5'" ++
    arc (w.place near) (w.place far) r false "fill='none' stroke='#eddbad' stroke-width='5'" ++
    arcArrow w leftCenter q (2 * halfAngle 7) teal ++
    arcArrow w rightCenter p (2 * halfAngle 7) rust ++
    dot wa 3 slate ++ dot wb 3 slate ++
    label (wa.x + 19) (wa.y + 20) "−1" slate "mono" "middle" ++
    label wb.x (wb.y + 20) "+1" slate "mono" "middle" ++
    dot wq 5 teal ++ dot wp 7 rust ++ dot wz 5 rust ++
    label (wq.x + 17) (wq.y - 19) "q = i tan(π/7)" teal "mono" ++
    label (wp.x - 11) (wp.y - 12) "p = A(q)" rust "mono" "end" ++
    label (wz.x - 11) (wz.y + 6) "B(p)" rust "mono" "end" ++
    label 923 226 "A" teal "mono" ++ label 775 313 "B" rust "mono" ++
    label 984 267 "N₇" rust "mono" ++
    line (⟨656, 444⟩ : Point) ⟨1156, 444⟩ grid ++
    label 656 481 "The second turn tests the right rim" ink "section" ++
    label 656 515 "|p − 1| = N₇ = √(sec²(π/7) + 16 sin²(π/7))." ink "note" ++
    label 656 551 "Strict turns stay on the two heptagons." slate "note" ++
    label 656 578 "At equality, the closed-disk turn B takes p off them." slate "note" ++
    label 656 626 "The closed-disk orbit of every vertex is dense in the union." teal "small"
  return frame "01" "A strict orbit at contact" "Equal order 7 · both circles have radius N₇"
    "One of four new disk contacts"
    "Two heptagons share two tips and have twelve distinct vertices. Four vertices lie on the opposite disk rim. The right diagram traces the two counterclockwise turns from the upper tip, with the second turn taking its rim contact off the heptagons."
    field proof

/-! The word table agrees with SevenCover.lean. Each distance is measured before its turn. -/

structure Vertex where
  i : Nat
  j : Nat
  deriving BEq, Inhabited

def Vertex.name (v : Vertex) : String := s!"{v.i}{v.j}"

def Vertex.point (v : Vertex) : Point :=
  ⟨v.i.toFloat / 4, (tip 7).y * v.j.toFloat / 4⟩

inductive Letter
  | a | b | A | B
  deriving BEq, Inhabited

def Letter.name : Letter → String
  | .a => "a"
  | .b => "b"
  | .A => "A"
  | .B => "B"

def Letter.center : Letter → Point
  | .a | .A => leftCenter
  | .b | .B => rightCenter

def Letter.angle : Letter → Float
  | .a | .b => -2 * halfAngle 7
  | .A | .B => 2 * halfAngle 7

def Letter.apply (l : Letter) (z : Point) : Point := turn l.center l.angle z

structure Piece where
  vertices : Array Vertex
  word : Array Letter
  darkFill : String
  lightFill : String
  bright : String
  muted : String
  deriving Inhabited

def pieces : Array Piece := #[
  ⟨#[⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 2⟩], #[.b, .a, .b, .A, .B, .A], "#244c59", "#c8eae6", cyan, teal⟩,
  ⟨#[⟨4, 0⟩, ⟨2, 2⟩, ⟨3, 0⟩], #[.b, .a, .b, .b, .a], "#5b4536", "#fae7cd", gold, rust⟩,
  ⟨#[⟨2, 2⟩, ⟨1, 3⟩, ⟨0, 0⟩], #[.b, .a, .b], "#344765", "#d6e4fb", "#a9caff", "#345e9c"⟩,
  ⟨#[⟨1, 3⟩, ⟨0, 4⟩, ⟨0, 0⟩], #[.A, .B, .A, .A, .B, .A], "#583c51", "#f5dce4", pink, red⟩]

def Piece.image (p : Piece) (z : Point) : Point :=
  p.word.foldl (fun current l ↦ l.apply current) z

def Piece.flight (p : Piece) (z : Point) : Point × Array Float :=
  p.word.foldl (fun (current, distances) l ↦
    (l.apply current, distances.push (current - l.center).norm)) (z, #[])

def targetRadius : Float := 0.43
def tipVertex : Vertex := ⟨0, 4⟩

def Piece.wordName (p : Piece) : String := String.join (p.word.toList.map Letter.name)

def area (a b c : Point) : Float :=
  let u := b - a
  let v := c - a
  (u.x * v.y - u.y * v.x).abs / 2

def checkCover : IO Unit := do
  let radius := necklaceRadius 7
  let mut totalArea : Float := 0
  let mut rimTests := 0
  for piece in pieces do
    let vertices := piece.vertices.map Vertex.point
    let a := vertices[0]!
    let b := vertices[1]!
    let c := vertices[2]!
    let sourceArea := area a b c
    totalArea := totalArea + sourceArea
    check (sourceArea > 0) "A source piece has zero area"
    check (close (area (piece.image a) (piece.image b) (piece.image c)) sourceArea)
      "A word did not preserve triangle area"
    for vertex in piece.vertices do
      check (vertex.i + vertex.j ≤ 4) s!"{vertex.name} is outside the source triangle"
      let (endpoint, distances) := piece.flight vertex.point
      check (endpoint.norm < targetRadius - epsilon)
        s!"{vertex.name} missed the target for {piece.wordName}"
      for k in [:distances.size] do
        let d := distances[k]!
        let isContact := vertex == tipVertex && k == 1
        if isContact then
          rimTests := rimTests + 1
          check (piece.word[k]! == .B && close d radius) "The second turn from 04 must test N₇"
        else
          check (d ≤ 2 + epsilon && d < radius - epsilon)
            s!"{vertex.name} has an illegal turn {k + 1} for {piece.wordName}"
  check (rimTests == 1) "Expected exactly one test of radius N₇"
  check (close totalArea ((tip 7).y / 2)) "The four source areas do not sum to the full sector"

def coverPlate : String := Id.run do
  let v : View := ⟨⟨98, 411⟩, 438⟩
  let mut field := ""
  let mut proof := label 656 132 "Each word carries its entire triangle into the same ball." slate "small"
  for i in [:pieces.size] do
    let piece := pieces[i]!
    let source := piece.vertices.map (fun z ↦ v.place z.point)
    let center := (source.foldl (· + ·) origin).scale (1 / 3)
    let number := toString (i + 1)
    field := field ++ polygon source s!"fill='{piece.darkFill}' stroke='{piece.bright}' stroke-width='1.7'" ++
      dot center 12 dark ++ label center.x (center.y + 5) number piece.bright "number" "middle"
    let column := (i % 2).toFloat
    let row := (i / 2).toFloat
    let w : View := ⟨⟨782 + 248 * column, 261 + 198 * row⟩, 157⟩
    let header := w.origin.y - 88
    proof := proof ++
      badge (w.origin.x - 52) header piece.muted (number ++ "   " ++ piece.wordName) ink ++
      dot w.origin (targetRadius * w.scale) "#f2f6f8" ++ ring w.origin (targetRadius * w.scale) "#7892a5" 1.2 ++
      line ⟨w.origin.x - 5, w.origin.y⟩ ⟨w.origin.x + 5, w.origin.y⟩ "#8296a5" ++
      line ⟨w.origin.x, w.origin.y - 5⟩ ⟨w.origin.x, w.origin.y + 5⟩ "#8296a5" ++
      polygon (piece.vertices.map fun z ↦ w.place (piece.image z.point))
        s!"fill='{piece.lightFill}' stroke='{piece.muted}' stroke-width='1.7'"
    for z in piece.vertices do
      let image := w.place (piece.image z.point)
      proof := proof ++ dot image 3 piece.muted
      if z == tipVertex then
        proof := proof ++ ring image 6 piece.muted 1.5 ++
          label (image.x + 10) (image.y - 6) "04" piece.muted "mono"
  for (z, dx, dy) in [(⟨0, 0⟩, -11, 23), (⟨3, 0⟩, -9, 23), (⟨2, 2⟩, 5, -12),
                      (⟨4, 0⟩, 7, 5), (⟨1, 3⟩, 4, -12), (⟨0, 4⟩, -31, -7)] do
    let p := v.place (Vertex.point z)
    let color := if z == tipVertex then pink else white
    field := field ++ dot p 4 color ++ label (p.x + dx) (p.y + dy) z.name color "mono"
  field := field ++ label 42 459 "ij = (i/4, j tan(π/7)/4)" pale "mono" ++
    line ⟨42, 482⟩ ⟨582, 482⟩ "#40566c" ++
    label 42 508 "04  /  TESTS IN TURN ORDER" pink "eyebrow"
  let tipPiece := pieces[3]!
  let (_, distances) := tipPiece.flight (tip 7)
  for k in [:tipPiece.word.size] do
    let x := 42 + k.toFloat * 89
    let contact := close distances[k]! (necklaceRadius 7)
    let radius := if contact then "N₇" else "&lt; 2"
    let color := if contact then gold else pale
    field := field ++ rect x 525 78 63 (if contact then "#493a2c" else navy) ++
      label (x + 39) 549 s!"{k + 1}  {tipPiece.word[k]!.name}" white "mono" "middle" ++
      label (x + 39) 573 radius color "mono" "middle"
  field := field ++ label 42 628 "All other vertex paths are legal at radius 2." pale "small"
  proof := proof ++ line ⟨656, 553⟩ ⟨1156, 553⟩ grid ++
    label 656 581 "Each image is drawn to scale in |z| ≤ 43/100." ink "note" ++
    label 656 608 "Affine turns preserve convex combinations at each step." slate "small" ++
    label 656 631 "Disk convexity extends the vertex tests to the whole piece." slate "small"
  return frame "02" "Four paths to the central ball"
    "Equal order 7 · a, b clockwise · A, B inverse · read left to right"
    "The four images"
    "Four source triangles with a certified word each. The right panel shows their actual images in equal views of the central ball. A six-turn chronology highlights the unique radius-N-seven test before the second turn from vertex 04."
    field proof

/-! The active core is drawn as the union of rigid images of an exact circular lens. -/

def coreRadius : Float := 1.5
def leftOrder : Nat := 220
def rightOrder : Nat := 221
def cycleRadius : Float := 0.25

def lensHeight (r : Float) : Float := (r * r - 1).sqrt

def lens (v : View) (r : Float) (style : String) : String :=
  let top := v.place ⟨0, lensHeight r⟩
  let bottom := v.place ⟨0, -lensHeight r⟩
  let radius := r * v.scale
  s!"<path d='M {top.x} {top.y} A {radius} {radius} 0 0 1 {bottom.x} {bottom.y} A {radius} {radius} 0 0 1 {top.x} {top.y} Z' {style}/>\n"

def imageLens (id : String) (v : View) (center : Point) (k order : Nat) : String :=
  let z := v.place center
  let degrees := 360 * k.toFloat / order.toFloat
  s!"<use href='#{id}' transform='rotate({degrees} {z.x} {z.y})'/>\n"

def checkActiveCore : IO Unit := do
  let k := min leftOrder rightOrder
  check (coreRadius < 2 && close coreRadius (1 + 110 / k.toFloat))
    "The mixed-order example should attain the linear sufficient bound below two"
  check (1 < coreRadius && 2 - cycleRadius > coreRadius)
    "The displayed finite cycle is supposed to miss the other disk"
  for j in [:leftOrder] do
    let start := leftCenter + ⟨cycleRadius, 0⟩
    let z := turn leftCenter (-2 * pi * j.toFloat / leftOrder.toFloat) start
    check (close (z - leftCenter).norm cycleRadius && (z - rightCenter).norm > coreRadius)
      s!"Cycle vertex {j} can reach the other disk"

def activePlate : String := Id.run do
  let v : View := ⟨⟨312, 361⟩, 104⟩
  let l := v.place leftCenter
  let r := v.place rightCenter
  let edgeRadius := coreRadius * v.scale
  let mut field := "<defs>" ++ lens v coreRadius "id='core-lens' fill='#235763'" ++ "</defs>\n" ++
    dot l edgeRadius navy ++ dot r edgeRadius navy
  for (order, center) in [(leftOrder, leftCenter), (rightOrder, rightCenter)] do
    for i in [:order] do
      field := field ++ imageLens "core-lens" v center i order
  field := field ++ ring l edgeRadius "#5d8292" 1.4 ++ ring r edgeRadius "#5d8292" 1.4 ++
    lens v coreRadius s!"fill='#2d6872' stroke='{cyan}' stroke-width='1.5'" ++
    dot (v.place origin) 5 cyan ++ label (v.origin.x + 12) (v.origin.y + 5) "0" white "mono" ++
    dot l 4 white ++ dot r 4 white ++ label l.x (l.y + 51) "−1" pale "mono" "middle" ++
    label r.x (r.y + 51) "+1" pale "mono" "middle"
  for j in [:leftOrder / 5] do
    let z := turn leftCenter (-2 * pi * (5 * j).toFloat / leftOrder.toFloat)
      (leftCenter + ⟨cycleRadius, 0⟩)
    field := field ++ dot (v.place z) 1.4 gold
  field := field ++ badge 42 573 cyan "Overlap L" ++ badge 152 573 "#367380" "Active core K" ++
    badge 291 573 gold "Finite cycle" ++ badge 417 573 white "Fixed centers" ++
    label 42 628 "Every orbit starting in K is dense in K." pale "small"
  let w : View := ⟨⟨899, 239⟩, 50⟩
  let proof := label 656 132 "A seed belongs to K exactly when its orbit meets L." slate "small" ++
    "<defs>" ++ lens w coreRadius "id='opposite-lens' fill='#c5e5e2' stroke='#438a84' stroke-width='1.5'" ++ "</defs>\n" ++
    dot (w.place leftCenter) 75 "#f2f6f8" ++ dot (w.place rightCenter) 75 "#f2f6f8" ++
    ring (w.place leftCenter) 75 "#8da4b4" 1.2 ++ ring (w.place rightCenter) 75 "#8da4b4" 1.2 ++
    imageLens "opposite-lens" w leftCenter 110 leftOrder ++
    lens w coreRadius "fill='#067e78'" ++ label 899 244 "L" "#fff" "mono" "middle" ++
    dot (w.place leftCenter) 3 slate ++ dot (w.place rightCenter) 3 slate ++
    label 749 246 "A¹¹⁰(L)" teal "mono" "end" ++
    line ⟨760, 240⟩ ⟨791, 240⟩ teal ++
    label 656 341 "K is the union of all 220 left and 221 right images of L." ink "note" ++
    label 656 369 "A seed in one disk outside K follows its single-disk cycle." slate "small" ++
    line ⟨656, 405⟩ ⟨1156, 405⟩ grid ++
    label 656 446 "Three thresholds at equal order n ≥ 111" ink "section" ++
    label 656 474 "Order of thresholds · schematic spacing" slate "small" ++
    line ⟨683, 521⟩ ⟨1128, 521⟩ "#9bb0bb" 1.5 ++
    dot ⟨683, 521⟩ 3 "#9bb0bb" ++
    dot ⟨803, 521⟩ 5 rust ++ dot ⟨962, 521⟩ 5 teal ++ dot ⟨1128, 521⟩ 5 ink ++
    label 683 505 "1" slate "mono" "middle" ++ label 803 505 "F" rust "mono" "middle" ++
    label 962 505 "U" teal "mono" "middle" ++ label 1128 505 "2 = T" ink "mono" "middle" ++
    label 803 552 "Some infinite" ink "small" "middle" ++ label 803 573 "orbit exists" slate "small" "middle" ++
    label 962 552 "Every overlap" ink "small" "middle" ++ label 962 573 "orbit infinite" slate "small" "middle" ++
    label 1128 552 "Every union" ink "small" "middle" ++ label 1128 573 "orbit infinite" slate "small" "middle" ++
    label 656 626 "In this equal-order range, U − F &gt; 3/n²." teal "small"
  return frame "03" "The overlap feeds the active core"
    "Mixed orders (220, 221) · radius 3/2 · the disk centers stay fixed"
    "A lens and its rotated copies"
    "The active core is the union of all rotated images of the lens for orders 220 and 221. A finite circle of points in the left disk and both fixed centers lie outside the core. A separate diagram schematically orders the three thresholds for large equal orders."
    field proof

def writePlate (name content : String) : IO Unit :=
  IO.FS.writeFile ("notes/figures/radii/" ++ name ++ ".svg") content

def main : IO Unit := do
  checkNecklace
  checkCover
  checkActiveCore
  IO.FS.createDirAll "notes/figures/radii"
  writePlate "01-necklace" necklacePlate
  writePlate "02-cover" coverPlate
  writePlate "03-active-core" activePlate
  IO.println "Checked 12 necklace vertices, 4 rim contacts, 12 certificate paths, and the 220-point finite cycle."

end RadiusPlates

def main := RadiusPlates.main

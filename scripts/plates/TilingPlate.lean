/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Tiling.MarkingExample
import TDCSG.Tiling.Rhombs

/-!
# Closed rhombs and the information lost by forgetting markings

Run with `--plate` to write the SVG and `--check` to replay the enumeration and compare
the file byte for byte. The finite permutation example is independent of the rhomb fan.
-/

open TDCSG.Tiling TDCSG.Tiling.Marking.ThreePoint DiscreteTiling
open scoped Pointwise

namespace TilingPlate

private def images : List (List ℕ) := [0, 1, 2, 3].permutations'

private def preserving : List (List ℕ) := images.filter fun p ↦ p[3]? == some 3

private def marks : List ℕ := (List.range 4).filter fun m ↦
  preserving.any fun p ↦ p.head? == some m

private def placements := [false, true].flatMap fun i ↦ marks.map fun m ↦ (i, m)

private def fan : List Rhombs.Shape :=
  [⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(2, 3), by decide⟩,
    ⟨(3, 4), by decide⟩, ⟨(0, 4), by decide⟩]

/-- A closed rhomb at a specified index has no independent marking. -/
theorem rhomb_count (t : PlacedTile Rhombs.palette) :
    Nat.card {u : PlacedTile Rhombs.palette // u.index = t.index ∧ (u : Set ℂ) = (t : Set ℂ)} = 1 :=
  (Marking.card_fibre t).trans Subgroup.index_top

/-- On one support and at one index it suffices to record the image of point zero. -/
theorem same_placement (i : Bool) (a b : K) :
    (⟨i, (a : Equiv.Perm (Fin 4))⟩ : PlacedTile tiles) = ⟨i, (b : Equiv.Perm (Fin 4))⟩ ↔
      a • (0 : Fin 4) = b • (0 : Fin 4) := by
  have h := Marking.placed_eq_iff tiles i 1 a b
  rw [one_mul, one_mul] at h
  refine h.trans ?_
  change (a : K ⧸ H) = b ↔ _
  rw [QuotientGroup.eq]
  rw [H, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, eq_comm]

/-- The six permutations fixing point three send zero to three possible marks. -/
theorem enumeration :
    images.length = 24 ∧ preserving.length = 6 ∧ marks = [0, 1, 2] ∧ placements.length = 6 ∧
      fan.length = 5 ∧ fan.Nodup := by
  decide +kernel

/-- Compare the enumeration with the index and support fibres of actual placed tiles. -/
theorem cross_check (i : Bool) :
    Nat.card {t : PlacedTile tiles // t.index = i ∧ (t : Set (Fin 4)) = carrier} = marks.length ∧
      Nat.card {t : PlacedTile tiles // (t : Set (Fin 4)) = carrier} = placements.length := by
  have hi := card_at_index i 1
  have hs := card_support 1
  rw [one_smul] at hi hs
  exact ⟨hi.trans (by decide +kernel), hs.trans enumeration.2.2.2.1.symm⟩

#print axioms rhomb_count
#print axioms same_placement
#print axioms enumeration
#print axioms cross_check

private def navy := "#0b1d31"
private def ink := "#193045"
private def ice := "#bfd2e3"
private def slate := "#476075"
private def mint := "#74e6dc"
private def amber := "#ffcf83"
private def teal := "#006c65"
private def ochre := "#98491c"
private def rule := "#bfd1dc"

private def text (x y : ℤ) (s color : String) (size : ℕ := 20)
    (weight : ℕ := 400) (anchor : String := "start") : String :=
  s!"<text x='{x}' y='{y}' fill='{color}' font-size='{size}' font-weight='{weight}' " ++
    s!"text-anchor='{anchor}'>{s}</text>\n"

private def mid (x y : ℤ) (s color : String) (size : ℕ := 20) (weight : ℕ := 400) : String :=
  text x y s color size weight "middle"

private def path (d stroke : String) (width : ℕ := 1) (fill : String := "none")
    (attrs : String := "") : String :=
  s!"<path d='{d}' stroke='{stroke}' stroke-width='{width}' fill='{fill}' {attrs}/>\n"

private def dot (x y : String) (r : ℕ) (fill stroke : String) (width : ℕ := 2) : String :=
  s!"<circle cx='{x}' cy='{y}' r='{r}' fill='{fill}' stroke='{stroke}' stroke-width='{width}'/>\n"

private def frame (body : String) : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' width='1600' height='940' " ++
  "viewBox='0 0 1600 940' font-family='Helvetica,Arial,sans-serif' " ++
  "role='img' aria-labelledby='title desc'>\n" ++
  "<title id='title'>Closed rhombs and marked placements</title>\n" ++
  "<desc id='desc'>Five closed unit rhombs share a base vertex. Each direction pair and " ++
  "support determine one placement. In a separate example, a mark on one of three points " ++
  "and a choice of index A or B give six placements on the same set. Forgetting the mark " ++
  "leaves two indices. Forgetting the index as well leaves one support.</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6.3 Astra -->\n" ++
  "<rect width='1600' height='940' fill='white'/>\n" ++
  s!"<rect width='760' height='940' fill='{navy}'/>\n" ++ body ++ "</svg>\n"

/- The five directions exp(2πij/5), rounded to millionths for drawing only.
The vertical coordinate is reversed on screen. One unit is 175 pixels. -/
private def direction : Fin 5 → ℤ × ℤ
  | 0 => (1000000, 0)
  | 1 => (309017, -951057)
  | 2 => (-809017, -587785)
  | 3 => (-809017, 587785)
  | 4 => (309017, 951057)

private def pixel (x : ℤ) : String :=
  let t := (x + 50000) / 100000
  s!"{t / 10}.{t % 10}"

private def xy (p : ℤ × ℤ) : String × String :=
  (pixel (380000000 + 175 * p.1), pixel (459000000 + 175 * p.2))

private def point (p : ℤ × ℤ) : String :=
  let (x, y) := xy p
  s!"{x} {y}"

private def rhomb (d : Rhombs.Shape) (highlight : Bool) : String :=
  let (i, j) := d.val
  let a := direction i
  let b := direction j
  let color := if i == 0 && j == 1 then "#64513d" else "#134352"
  path s!"M380 459 L{point a} L{point (a + b)} L{point b} Z"
    (if highlight then amber else mint) (if highlight then 3 else 2) color
    "stroke-linejoin='round'"

private def rhombKey (d : Rhombs.Shape) : String :=
  let (i, j) := d.val
  let c := direction i + direction j
  let (x, y) := xy c
  let accent := if i == 0 && j == 1 then amber else mint
  dot x y 5 accent navy ++
  mid (380 + (175 * c.1) / 2000000) (467 + (175 * c.2) / 2000000)
    s!"({i.val}, {j.val})" accent 23 700

private def vertex (i : Fin 5) : String :=
  let a := direction i
  let (x, y) := xy a
  dot x y 6 "white" navy ++
  mid (380 + 205 * a.1 / 1000000) (466 + 205 * a.2 / 1000000) s!"{i.val}" ice 20 700

private def left : String :=
  text 48 53 "FIVEFOLD GEOMETRY   /   ILLUSTRATION" mint 17 700 ++
  text 48 103 "Five closed unit rhombs" "white" 38 700 ++
  text 48 143 "Adjacent directions meet at 72° around the origin." ice 21 ++
  String.join (fan.reverse.map fun d ↦ rhomb d (d.val == (0, 1))) ++
  "<circle cx='380' cy='459' r='175' fill='none' stroke='#98b6c8' " ++
    "stroke-dasharray='3 6' opacity='.75'/>\n" ++
  String.join (fan.map rhombKey) ++
  String.join ((List.finRange 5).map vertex) ++
  dot "380" "459" 7 "white" navy ++
  path "M48 766H712" "#36536b" ++
  text 48 808 "ONE PLACEMENT AT A FIXED INDEX AND SUPPORT" mint 17 700 ++
  text 48 848 "Each pair names the directions of two unit edges." "white" 22 ++
  text 48 883 "For translations, the pair and the closed set fix the tile." ice 21

private def indexName (i : Bool) : String := if i then "B" else "A"

private def indexColor (i : Bool) : String := if i then ochre else teal

private def rowY (i : Bool) : ℤ := if i then 570 else 338

private def triple (x y : ℤ) (mark : Option ℕ) (color : String) : String :=
  String.join (marks.map fun m ↦
    let u := x + 56 * m
    let active := some m == mark
    let fill := if active then color else "white"
    let stroke := if active then color else "#a3bac9"
    dot (toString u) (toString y) 21 fill stroke ++
    mid u (y + 7) (toString m) (if active then "white" else ink) 20 700)

private def row (p : Bool × ℕ) : String :=
  let (i, m) := p
  let color := indexColor i
  let y := rowY i + 66 * ((m : ℤ) - 1)
  mid 842 (y + 7) (indexName i) color 22 700 ++
  triple 900 y (some m) color ++
  path s!"M1051 {y} C1108 {y} 1102 {rowY i} 1160 {rowY i}" color 2

private def toIndex (i : Bool) : String :=
  let y := rowY i
  let color := indexColor i
  path s!"M1151 {y-5} L1160 {y} L1151 {y+5}" color 2 ++
  dot "1201" (toString y) 26 color color ++
  mid 1201 (y + 8) (indexName i) "white" 23 700 ++
  path s!"M1246 {y} C1316 {y} 1286 454 1361 454" slate 2

private def right : String :=
  text 812 53 "SEPARATE EXAMPLE   /   A THREE-POINT TILE" teal 17 700 ++
  text 812 103 "Six placements, one support" ink 38 700 ++
  text 812 143 "Permute four points while preserving the set {0, 1, 2}." slate 21 ++
  path "M812 179H1548" rule ++
  mid 931 218 "Marked placements" ink 21 700 ++
  mid 1201 218 "Forget the mark" ink 21 700 ++
  mid 1446 218 "Keep only the set" ink 21 700 ++
  String.join (placements.map row) ++
  String.join ([false, true].map toIndex) ++
  path "M1352 449L1361 454L1352 459" slate 2 ++
  triple 1404 454 none slate ++
  mid 931 708 "3 marks × 2 indices" ink 22 700 ++
  mid 1201 708 "2 indices" ink 22 700 ++
  mid 1460 708 "1 support" ink 22 700 ++
  path "M812 766H1548" rule ++
  text 812 808 "COUNTING THE PLACEMENTS" teal 17 700 ++
  text 812 848 "Of 24 permutations, six fix point 3 and preserve the set." ink 21 ++
  text 812 880 "At a fixed index, two of these six give the same placement" ink 21 ++
  text 812 912 "exactly when they send point 0 to the same marked point." ink 21

/- Check squared lengths and the dot product using an absolute tolerance of 0.000002 before
rounding to the nearest tenth of a pixel. The sign of the determinant fixes orientation. -/
private def checkShape (d : Rhombs.Shape) : Bool :=
  let (x, y) := direction d.val.1
  let (u, v) := direction d.val.2
  let det := x * v - y * u
  (x * x + y * y - 1000000000000).natAbs ≤ 2000000 &&
    (u * u + v * v - 1000000000000).natAbs ≤ 2000000 &&
    (x * u + y * v - 309017000000).natAbs ≤ 2000000 &&
    (if d.val == (0, 4) then det > 0 else det < 0)

private def checkData : IO Unit := do
  unless images.length == 24 && preserving.length == 6 && marks == [0, 1, 2] &&
      placements.length == 6 && marks.all (fun m ↦
        (preserving.filter fun p ↦ p.head? == some m).length == 2) do
    throw (IO.userError "Three-point placement replay failed")
  unless fan.all checkShape && fan.map (fun d ↦ (d.val.1.val, d.val.2.val)) ==
      [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)] do
    throw (IO.userError "Fivefold fan replay failed")
  IO.println s!"{images.length} permutations, {preserving.length} preserve the support"
  IO.println s!"(index, marked point) = {placements}"

def render (check : Bool) : IO Unit := do
  checkData
  let file := "notes/figures/tiling/tiling-foundation.svg"
  let body := frame (left ++ right)
  if check then
    unless (← IO.FS.readBinFile file) == body.toUTF8 do
      throw (IO.userError s!"{file} differs from its replay")
  else
    IO.FS.createDirAll "notes/figures/tiling"
    IO.FS.writeFile file body

end TilingPlate

def main : List String → IO Unit
  | ["--plate"] => TilingPlate.render false
  | ["--check"] => TilingPlate.render true
  | _ => throw (IO.userError "Use TilingPlate.lean --plate or --check")

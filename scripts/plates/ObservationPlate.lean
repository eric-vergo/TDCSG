/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.LossCirculationData
import TDCSG.Physics.PairedLoss
import TDCSG.Smoothing.RegisteredPeriod

/-!
# Paired loss and registered period

Run `lake env lean --run scripts/plates/ObservationPlate.lean --plate` to draw both plates,
or use `--check` to verify the finite data and compare both SVG files byte for byte.
-/

namespace ObservationPlate

open TDCSG.Five TDCSG.Five.GoldenTransfer TDCSG.Physics.LossCirculation.Data
open TDCSG.Physics.HiddenLocation.Crop (origin)
open TDCSG.Physics.PairedLoss
open TDCSG.Smoothing TDCSG.Smoothing.DriftIndices TDCSG.Smoothing.DetunedLoss
open TDCSG.Walls.DeletedPulse

private def first := dropTick 14 (row 4 7 176 848)
private def second := dropTick 10 (row 8 7 176 2401)
private def disagreements (n : ℕ) := (List.range n).filter fun i ↦ first i != second i

/-- The plotted bits arise from the calibrated logistic flags, with a turn still made
at each omitted tick. This covers both the matched and independent phases. -/
theorem flags (u v : ℕ) :
    short (8 / 175) (u / 350) = row 4 7 176 u ∧
    long (8 / 175) (v / 350) = row 8 7 176 v := by
  have h := SlowResonance.logistic (w := 9 / 25) (d := 8 / 175) (by norm_num)
    (by norm_num) (by norm_num) (u / 350) (v / 350)
  rw [short, long, h.1, h.2, show (350 : ℝ) = 50 * ↑(7 : ℕ) by norm_num]
  exact ⟨realize (by decide) (by decide) (by norm_num) u,
    realize (by decide) (by decide) (by norm_num) v⟩

set_option maxRecDepth 4096 in
/-- The same pair gains a seventh disagreement when the schedule gains one tick. -/
theorem witness :
    disagreements 32 = [6, 18, 21, 24, 26, 29] ∧
    disagreements 33 = (disagreements 32).concat 32 ∧
    first 32 = false ∧ second 32 = true := by decide +kernel

#print axioms flags
#print axioms witness
#print axioms RegisteredPeriod.positive
#print axioms RegisteredPeriod.positive_periods
#print axioms positive_iff
#print axioms card_le_of_core_reflection

private def zero : ByteArray := ⟨Array.replicate 22 0⟩
private def one : ByteArray :=
  ⟨"0000111101001011110000".toList.toArray.map fun c ↦ if c == '1' then 1 else 0⟩

private def photographRows : IO (Array Row) := do
  let #[training, test] := walk #[67, 93] 18 | throw (IO.userError "Missing snapshot")
  let trainRows := rows training 8
  let ports := hardware training trainRows 5
  let crop := rows test 13
  let rs := physical .none (photograph test ports crop)
  let out := outputs .none rs
  unless trainRows.size == 191 && ports.size == 1391 && crop.size == 1069 &&
      rs.size == 1069 && (out.plus, out.minus, out.overlap) == (1069, 1069, 0) do
    throw (IO.userError "Unexpected training, crop or receiver counts")
  let g := graph .none rs
  unless g.checkOrder g.peel == some 10 do
    throw (IO.userError "Unexpected upper bound for the ordinary packing")
  return rs

private def prune (rs : Array Row) : IO (Array Row) := do
  let loss (r : Bool) (x : Fin rs.size) :=
    if r then rs[x].lostMinus.data else rs[x].lostPlus.data
  let mut active : Finset (Fin rs.size) := Finset.univ
  let mut sizes := #[active.card]
  for _ in [:4] do
    active := peel loss 9 active
    sizes := sizes.push active.card
  unless sizes == #[1069, 223, 47, 27, 27] do
    throw (IO.userError s!"Unexpected core sizes {sizes}")
  return ((List.finRange rs.size).filterMap fun i ↦
    if i ∈ active then some rs[i] else none).toArray

/-- Rounded coordinates in units of one tenth of a pixel, with 22 pixels per chart unit.
Use fixed rational approximations to the real and imaginary parts of fifth roots. -/
private def point (q : Cyc) : ℤ × ℤ :=
  let re := 1000000 * q.c0 + 309017 * q.c1 - 809017 * (q.c2 + q.c3)
  let im := 951057 * q.c1 + 587785 * (q.c2 - q.c3)
  ((220 * re + 500000) / 1000000, (-220 * im + 500000) / 1000000)

private structure Crop where
  sites : Array Cyc
  active : Array Cyc
  pairs : Array (Cyc × Cyc)
  a : Cyc
  u : Cyc

private def neg (q : Cyc) := origin - q

/-- Use the same twenty sites in both codes. Each inner array supports a uniform
unit vector. In the ordinary code we can pair opposite cells in any order. -/
private def supports (p : Crop) (reversed : Bool) : Array (Array Cyc) :=
  let pairs := p.pairs.map fun (x, y) ↦ #[x, y]
  if reversed then pairs.push #[p.a, neg p.a, p.u, neg p.u]
  else (pairs.push #[p.a, p.u]).push #[neg p.a, neg p.u]

/-- Count failures of scalar compression for all ordered pairs of route and loss
labels. For uniform columns, cross-multiplication clears both diagonal denominators. -/
private def violations (rs : Array Row) (columns : Array (Array Cyc))
    (rev : Bool) : ℕ := Id.run do
  let cols := columns.map fun col ↦ rs.filter fun r ↦ col.contains r.centre
  let flags := [(false, zero), (false, one), (true, zero), (true, one)]
  let image (f : Bool × ByteArray) (xs : Array Row) := xs.filterMap fun r ↦
    if f.1 then
      if r.lostMinus == f.2 then
        some (if rev then r.keptMinus.data.reverse else r.keptMinus.data)
      else none
    else if r.lostPlus == f.2 then some r.keptPlus.data else none
  let mut bad := 0
  for f in flags do
    for g in flags do
      let left := cols.map (image f)
      let right := cols.map (image g)
      let count (i j : ℕ) := left[i]!.countP right[j]!.contains
      let base := count 0 0
      for i in [:cols.size] do
        for j in [:cols.size] do
          let want := if i == j then base * cols[i]!.size else 0
          if count i j * cols[0]!.size != want then bad := bad + 1
  return bad

/-- For each route and loss, a logical column has half its support in that loss.
The ordinary receivers are disjoint. In the reversed packing the receiver images
agree termwise after reflection, which preserves each uniform support. -/
private def cropData : IO Crop := do
  let rs ← photographRows
  let cs ← prune rs
  let cell (l r : ByteArray) := (cs.filter fun x ↦
    x.lostPlus == l && x.lostMinus == r).map Row.centre
  let c00 := cell zero zero
  let c01 := cell zero one
  let c10 := cell one zero
  let c11 := cell one one
  let some a := c00.find? (· != origin) | throw (IO.userError "Missing diagonal pair")
  let u : Cyc := ⟨4, 6, 2, -2⟩
  unless #[c00.size, c01.size, c10.size, c11.size] == #[9, 8, 8, 2] &&
      c11 == #[neg u, u] && c00.contains (neg a) && c01.map neg == c10.reverse do
    throw (IO.userError "Unexpected erased cells or diagonal swap")
  let p : Crop := ⟨rs.map Row.centre, cs.map Row.centre, c01.map (fun q ↦ (q, neg q)), a, u⟩
  let bySite := rs.foldl (fun (m : Std.HashMap Cyc Row) r ↦ m.insert r.centre r) {}
  for r in rs do
    let some s := bySite.get? (neg r.centre) | throw (IO.userError "Missing reflected row")
    unless s.keptPlus.data == r.keptMinus.data.reverse do
      throw (IO.userError "Reversed receiver mismatch")
    if p.active.contains r.centre then
      unless p.active.contains s.centre && r.lostPlus == s.lostMinus &&
          r.lostMinus == s.lostPlus do
        throw (IO.userError "Loss transpose mismatch")
  for reversed in [false, true] do
    let columns := supports p reversed
    let used := columns.flatten
    unless columns.size == (if reversed then 9 else 10) && used.size == 20 &&
        used.toList.eraseDups.length == 20 && used.all p.active.contains do
      throw (IO.userError "Invalid logical supports")
    for col in columns do
      let selected := cs.filter fun r ↦ col.contains r.centre
      unless (selected.countP (·.lostPlus == one)) * 2 == col.size &&
          (selected.countP (·.lostMinus == one)) * 2 == col.size &&
          (!reversed || col.all fun q ↦ col.contains (neg q)) do
        throw (IO.userError "Unbalanced or misaligned logical column")
  let bad := [violations cs (supports p false) false, violations cs (supports p false) true,
    violations cs (supports p true) true]
  unless bad == [0, 16, 0] do throw (IO.userError "Unexpected scalar compression count")
  IO.println s!"Gram-entry violations {bad}"
  return p

private def navy := "#0b1d31"
private def ink := "#193045"
private def ice := "#bfd2e3"
private def mint := "#74e6dc"
private def amber := "#ffcc78"
private def teal := "#006c65"
private def ochre := "#934c0b"
private def rule := "#b8cbd5"

private def label (x y : ℤ) (value color : String) (size : ℕ := 20)
    (weight : ℕ := 400) (anchor : String := "start") : String :=
  s!"<text x='{x}' y='{y}' fill='{color}' font-size='{size}' font-weight='{weight}' " ++
    s!"text-anchor='{anchor}'>{value}</text>\n"

private def path (d stroke : String) (width : ℕ := 1) (fill : String := "none")
    (attrs : String := "") : String :=
  s!"<path d='{d}' stroke='{stroke}' stroke-width='{width}' fill='{fill}' {attrs}/>\n"

private def rect (x y w h : ℤ) (fill : String) (attrs : String := "") : String :=
  s!"<rect x='{x}' y='{y}' width='{w}' height='{h}' fill='{fill}' {attrs}/>\n"

private def circle (x y radius : ℤ) (fill : String) (attrs : String := "") : String :=
  s!"<circle cx='{x}' cy='{y}' r='{radius}' fill='{fill}' {attrs}/>\n"

private def diamond (x y r : ℤ) (fill : String) : String :=
  path s!"M{x} {y-r}l{r} {r}l{-r} {r}l{-r} {-r}Z" "none" 0 fill

private def frame (title desc body : String) : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' width='1600' height='940' " ++
  "viewBox='0 0 1600 940' font-family='Helvetica,Arial,sans-serif' " ++
  "role='img' aria-labelledby='title desc'>\n" ++
  s!"<title id='title'>{title}</title>\n<desc id='desc'>{desc}</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6.3 Astra -->\n" ++
  rect 0 0 1600 940 "white" ++ rect 0 0 760 940 navy ++ body ++ "</svg>\n"

private def header (light : Bool) (tag title subtitle : String) : String :=
  let x := if light then 812 else 48
  label x 52 tag (if light then teal else mint) 17 700 ++
  label x 100 title (if light then ink else "white") 38 700 ++
  label x 140 subtitle (if light then ink else ice) 21

/-- Plot every centre exactly once at the main scale. The inset repeats the central
neighbourhood with smaller symbols relative to the chart spacing. -/
private def site (p : Crop) (inset : Bool) (q : Cyc) : String :=
  let (x, y) := point q
  let k := if inset then 3 else 1
  let x := k * x
  let y := k * y
  let attrs := s!"data-q='{address q}'"
  if q == p.u || q == neg p.u then
    s!"<g {attrs}>" ++ diamond x y 63 amber ++ "</g>\n"
  else if q == p.a || q == neg p.a then
    let r := if inset then 51 else 25
    rect (x-r) (y-r) (2*r) (2*r) amber attrs
  else if p.pairs.any (fun (a, b) ↦ q == a || q == b) then circle x y 49 mint attrs
  else if p.active.contains q then circle x y (if inset then 42 else 19) "white" attrs
  else circle x y (if inset then 27 else 17) "#799bb3" attrs

private def field (p : Crop) : String :=
  header false "FIVEFOLD INTERIOR ORBIT   /   DEPTH 93" "The 27-row core"
    "Chart radius 13   ·   Bare words   1,069 → 223 → 47 → 27" ++
  circle 380 456 286 "none" "stroke='#45637a' stroke-dasharray='3 5'" ++
  "<g transform='translate(380 456) scale(.1)'>\n" ++
  String.join (p.sites.toList.map (site p false)) ++ "</g>\n" ++
  circle 380 456 20 "none" "stroke='#9fb8cb' stroke-dasharray='2 3'" ++
  circle 100 220 60 "#122e46" "stroke='#9fb8cb'" ++
  "<g transform='translate(100 220) scale(.1)'>\n" ++
  String.join ((p.sites.toList.filter (fun q ↦
    let (x, y) := point q
    x*x + y*y ≤ 200*200)).map (site p true)) ++ "</g>\n" ++
  label 100 306 "Centre ×3" ice 17 700 "middle" ++
  circle 55 781 6 mint ++ label 73 788 "8 reflected pairs" mint 20 700 ++
  rect 365 775 12 12 amber ++ label 389 788 "2 chosen rows in 00" amber 20 700 ++
  circle 55 821 5 "white" ++ label 73 828 "7 other rows in 00" "white" 20 700 ++
  diamond 371 821 8 amber ++ label 389 828 "±u = ±(4, 6, 2, −2) in 11" amber 20 700 ++
  path "M48 852H712" "#38526b" ++
  label 48 886 "Start at zero with r² = 3 + φ + 1/100. The faint dots are pruned." ice 18 ++
  label 48 913 "Addresses are exact. The magnified chart is drawn to rounded coordinates." ice 17

private def lossTable : String :=
  label 812 196 "Rows by erased word" ink 22 700 ++
  label 990 230 "− route" ink 18 700 "middle" ++
  label 945 257 "0" ink 18 700 "middle" ++ label 1035 257 "1" ink 18 700 "middle" ++
  label 812 335 "+ route" ink 18 700 ++
  label 882 303 "0" ink 18 700 "middle" ++ label 882 369 "1" ink 18 700 "middle" ++
  rect 900 267 88 64 "#edf2f6" ++ rect 991 267 88 64 "#daf2ef" ++
  rect 900 334 88 64 "#daf2ef" ++ rect 991 334 88 64 "#ffebcf" ++
  label 944 311 "9" ink 34 700 "middle" ++ label 1035 311 "8" teal 34 700 "middle" ++
  label 944 378 "8" teal 34 700 "middle" ++ label 1035 378 "2" ochre 34 700 "middle" ++
  label 812 438 "0 is the all-zero word." ink 18 ++
  label 812 463 "1 is the other 22-bit word." ink 18

private def supportDiagram (p : Crop) (rev : Bool) (y : ℤ) : String := Id.run do
  let cols := supports p rev
  let mut out := label 1125 y (if rev then "Reversed minus string" else "Ordinary packing")
    ink 21 700 ++ label 1544 y s!"{cols.size} vectors" (if rev then ochre else teal) 19 700 "end"
  for col in cols, i in [:cols.size] do
    let x : ℤ := 1143 + 41*i
    let y := y + 20
    out := out ++ rect (x-16) y (if col.size == 4 then 73 else 32) 64
      (if i < 8 then "#daf2ef" else "#ffebcf") "rx='15'"
    for q in col, j in [:col.size] do
      let u := x + (if col.size == 4 then 41*(j%2) else 0)
      let v := y + 18 + (if col.size == 4 then 28*(j/2) else 28*j)
      out := out ++ s!"<g data-q='{address q}'>" ++
        (if i < 8 then circle u v 7 teal
         else if q == p.a || q == neg p.a then rect (u-6) (v-6) 12 12 ochre
         else diamond u v 9 ochre) ++ "</g>\n"
  return out

private def packing (p : Crop) : String :=
  header true "EXACT RECOVERY   /   TWO NONZERO ROUTES" "Why reversal costs one dimension"
    "For dimension 10, repeatedly drop rows in either loss group of size below 10." ++
  lossTable ++ supportDiagram p false 196 ++ supportDiagram p true 350 ++
  label 1125 308 "Alternate code · reversal fails 16 Gram checks." ink 18 ++
  label 1125 463 "Keep eight pairs. Combine the four gold rows" ink 18 ++
  label 1125 487 "into a single uniform vector." ink 18 ++
  path "M812 502H1548" rule ++
  label 812 549 "The swap in cell 11" ink 26 700 ++
  label 812 587 "F and G are the + and − maps for loss 1, with route amplitudes removed." ink ++
  label 812 616 "After reversal, G at −q writes the same receiver basis vector as F at q." ink ++
  rect 812 643 736 116 "#eff4f7" ++
  label 838 681 "Input rows" ink 18 700 ++
  label 1025 681 "F" ink 20 700 "middle" ++ label 1130 681 "G" ink 20 700 "middle" ++
  label 1280 681 "F + G" teal 20 700 "middle" ++ label 1450 681 "F − G" ochre 20 700 "middle" ++
  diamond 845 724 8 ochre ++ label 864 731 "u, −u" ink 22 700 ++
  label 1025 731 "a, b" ink 22 400 "middle" ++ label 1130 731 "b, a" ink 22 400 "middle" ++
  label 1280 731 "a+b, a+b" teal 22 700 "middle" ++
  label 1450 731 "a−b, b−a" ochre 22 700 "middle" ++
  label 812 802 "On the 27-row core, each signed sum has rank at most 8 + 1 = 9." ink 23 700 ++
  label 812 838 "Each teal pair contributes one direction. The two gold diamonds" ink ++
  label 812 866 "also give only one, since the columns agree up to sign. At dimension 10" ink ++
  label 812 894 "exact recovery forces both sums to vanish on the code. Only 00 remains." ink

private def pairedLoss (p : Crop) := frame "Why reversing one receiver string costs one dimension"
  ("The depth-93 chart contains 1,069 bare rows. Iterated pruning leaves cells of " ++
    "sizes 9, 8, 8, 2. Sixteen teal sites in reflected pairs and four gold sites support " ++
    "ten uniform vectors in the ordinary packing and nine after reversing the minus " ++
    "string. On the pruned 27-row core, each signed combination of the two nonzero-loss " ++
    "maps has rank at most nine.")
  (field p ++ packing p)

/-- At matched angle zero, site j lies j/175 turns past the closed gate's rise.
Check the full order and both gate endpoints, before rounding any coordinates. -/
private def checkPeriods : IO Unit := do
  let ticks := List.range 175
  for (p, stride) in [(4, 44), (8, 22)] do
    let sites := ticks.map (fun i ↦ (stride * i) % 175)
    let hits := ticks.map (row p 7 176 0)
    unless sites.mergeSort == ticks && hits.count true == 64 &&
        hits == sites.map (fun j ↦ decide (j ≤ 63)) do
      throw (IO.userError "Unexpected phase permutation or gate occupancy")
  unless ticks.all (fun i ↦ row 4 7 176 0 i == row 8 7 176 0 ((2*i) % 175)) do
    throw (IO.userError "Matched doubling failed")

private def common (i : ℕ) := if i < 24 then second i else first i

/-- The displayed common record uses exactly three substitutions on either row. -/
theorem shared :
    ((List.range 32).filter fun i ↦ first i != common i) = [6, 18, 21] ∧
    ((List.range 32).filter fun i ↦ second i != common i) = [24, 26, 29] := by
  decide +kernel

#print axioms shared

/-- The logistic seed is rotated by minus half the gate width at phase zero. -/
private def orbitPoint (r j : ℕ) : ℤ × ℤ :=
  let θ := 6.283185307179586 * (j.toFloat / 175 - 0.18)
  let round (x : Float) := ((500 + r.toFloat * x).round.toUInt64.toNat : ℤ) - 500
  (380 + round θ.cos, 415 - round θ.sin)

private def arc (r j : ℕ) (color tag : String) : String :=
  let (x, y) := orbitPoint r 0
  let (a, b) := orbitPoint r j
  s!"<defs><marker id='{tag}' markerWidth='11' markerHeight='11' refX='9' refY='5.5' " ++
    "markerUnits='userSpaceOnUse' orient='auto'>" ++
    s!"<path d='M0 0L11 5.5L0 11Z' fill='{color}'/></marker></defs>\n" ++
  path s!"M{x} {y}A{r} {r} 0 0 0 {a} {b}" color 3 "none" s!"marker-end='url(#{tag})'"

private def orbit : String := Id.run do
  let mut out := ""
  for j in [0, 22, 44, 63] do
    let (x, y) := orbitPoint 118 j
    let (a, b) := orbitPoint 211 j
    out := out ++ path s!"M{x} {y}L{a} {b}" "#516d83" 1 "none" "stroke-dasharray='4 4'"
  for j in [:175] do
    let (x, y) := orbitPoint 221 j
    let hit := decide (j ≤ 63)
    out := out ++ circle x y (if hit then 3 else 2) (if hit then mint else "#97aec3")
      s!"data-j='{j}'"
  return out ++ arc 184 44 mint "order3" ++ arc 143 22 amber "order6" ++
    label 510 212 "63" mint 19 700 ++ label 510 636 "0   Start" mint 19 700 ++
    label 604 322 "+44" mint 21 700 ++ label 614 502 "+22" amber 21 700 ++
    label 227 357 "Order 3" mint 21 700 ++ label 227 391 "44 / 175 turn" "white" 25 700 ++
    label 227 460 "Order 6" amber 21 700 ++ label 227 494 "22 / 175 turn" "white" 25 700 ++
    label 380 680 "Closed gate of width 9/25 · sites 0 to 63 · 64 hits" mint 20 700 "middle"

private def sample (p : ℕ) (name color : String) (y : ℤ) : String :=
  label 48 (y+6) name color 19 700 ++
  String.join ((List.range 16).map fun i ↦
    let hit := row p 7 176 0 i
    let x : ℤ := 170 + 34*i
    rect (x-14) (y-15) 28 30 (if hit then color else "#203c55") "rx='3'" ++
    label x (y+7) (if hit then "1" else "0") (if hit then navy else ice) 19 700 "middle")

private def periodField : String :=
  header false "MATCHED ANGLES   /   δ = 8/175" "One circle, two tick orders"
    "Both flags have least period 175. Start at the rise of the gate." ++
  orbit ++ label 48 727 "Tick" ice 17 700 ++
  String.join ((List.range 16).map fun i ↦
    label (170 + 34*i) 727 (toString i) ice 16 400 "middle") ++
  sample 4 "Order 3" mint 756 ++ sample 8 "Order 6" amber 795 ++
  path "M48 834H712" "#38526b" ++
  label 48 870 "Order 3 at tick i equals order 6 at tick 2i, taken modulo 175." ice 20 ++
  label 48 902 "Doubling permutes the ticks, so the unordered full periods agree." ice 20

private def digit (x y : ℤ) (hit emphasis : Bool) : String :=
  label x y (if hit then "1" else "0") (if emphasis then ochre else ink)
    22 (if emphasis || hit then 700 else 400) "middle"

private def strip (start : ℕ) (y : ℤ) : String := Id.run do
  let mut out := label 812 y "Survivor" ink 17 700 ++ label 812 (y+41) "Order 3" ink 19 700 ++
    label 812 (y+80) "Order 6" ink 19 700 ++ label 812 (y+119) "Shared" teal 19 700
  for j in [:16] do
    let i := start + j
    let x : ℤ := 934 + 37*j
    let diff := first i != second i
    out := out ++ label x y (toString i) (if diff then ochre else ink) 17 700 "middle" ++
      rect (x-17) (y+14) 34 78 (if diff then "#ffebcf" else "#eff4f7") "rx='4'" ++
      digit x (y+41) (first i) diff ++ digit x (y+80) (second i) diff ++
      label x (y+119) (if common i then "1" else "0") teal 22 700 "middle"
  return out

private def separation : String :=
  header true "INDEPENDENT PHASES   /   ONE LOST READING EACH" "The first separating tick"
    "The disk still turns at the lost tick. Each candidate may flip three surviving bits." ++
  label 812 196 "33 scheduled ticks leave 32 readings" ink 25 700 ++
  label 812 236 "Order 3 starts at 848/350 ticks and loses tick 14." ink ++
  label 812 266 "Order 6 starts at 2401/350 ticks and loses tick 10. Count from zero." ink ++
  strip 0 322 ++ strip 16 510 ++
  label 812 681 "The six gold columns disagree. Changing the first three in order 3 and" ink ++
  label 812 710 "the last three in order 6 gives the same record, shown in teal." ink ++
  path "M812 745H1548" rule ++
  label 812 792 "34 scheduled ticks leave 33 readings" ink 25 700 ++
  label 812 833 "At survivor 32 the same pair reads 0 and 1, a seventh mismatch." ink ++
  label 812 868 "Every phase pair and every choice of lost ticks now gives at least" ink ++
  label 812 898 "seven mismatches. Two budgets of three cannot cover them." ink 20 700

private def registeredPeriod := frame "A common least period and a separating tick"
  ("At drift 8/175 the two matched rotations traverse 175 equally spaced sites in " ++
    "steps of 44 and 22. With independent starting phases and one unlocated loss " ++
    "each, 33 scheduled ticks admit a shared record after three changes per candidate. " ++
    "At 34 scheduled ticks all pairs disagree at least seven times before substitution.")
  (periodField ++ separation)

def render (check : Bool) : IO Unit := do
  let p ← cropData
  checkPeriods
  for (name, body) in [("paired-loss", pairedLoss p), ("registered-period", registeredPeriod)] do
    let file := s!"notes/figures/physics/{name}.svg"
    if check then
      unless (← IO.FS.readBinFile file) == body.toUTF8 do
        throw (IO.userError s!"{file} differs from its replay")
    else
      IO.FS.writeFile file body

end ObservationPlate

def main : List String → IO Unit
  | ["--plate"] => ObservationPlate.render false
  | ["--check"] => ObservationPlate.render true
  | _ => throw (IO.userError "Use ObservationPlate.lean --plate or --check")

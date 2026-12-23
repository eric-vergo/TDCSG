/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
import TDCSG.Walls.FiniteCut
import TDCSG.CriticalRadius.Five.Cyclotomic
import TDCSG.Continuation.ExceptionalReading

/-!
# Fivefold necklace exit and exceptional crossings

Run `lake env lean --run scripts/plates/SeparationPlate.lean --plate` to draw both plates.
The `--check` mode replays the finite data and compares the SVGs byte for byte.
-/

namespace SeparationPlate

open TDCSG TDCSG.Five TDCSG.Five.Cyc TDCSG.CriticalRadius TDCSG.Supercritical
open TDCSG.Continuation TDCSG.Continuation.ExceptionalReading TDCSG.Walls.FiniteCut
open scoped ENNReal Function

/-- The upper lens corner in the fifth-root basis. -/
private def corner : Cyc := ⟨1, 2, 0, 2⟩

private def leftSites : List Cyc := (List.range 5).map fun k ↦ (pentagon.step .a)^[k] corner

private def rightSites : List Cyc := leftSites.map ((-1 : ℤ) • ·)

private def sites : List Cyc := (leftSites ++ rightSites).eraseDups

private def contact : Cyc := pentagon.step .b corner

private def exitSite : Cyc := pentagon.step .a contact

private theorem embed_corner : corner.embed = necklacePoint 5 := by
  have h := Necklace.necklacePoint_first (n := 5) le_rfl
  change leftCenter + Complex.exp (-(2 * Real.pi * Complex.I / (5 : ℕ))) *
    (necklacePoint 5 - leftCenter) = -necklacePoint 5 at h
  norm_num only [leftCenter, Nat.cast_ofNat, exp_rotationAngle_five] at h
  have hq : zeta * (1 - necklacePoint 5) = 1 + necklacePoint 5 := by
    linear_combination -zeta * h + (necklacePoint 5 + 1) * zeta_pow_five
  have hn : zeta + 1 ≠ 0 := by
    intro he
    have hp := zeta_pow_five
    rw [eq_neg_of_add_eq_zero_left he] at hp
    norm_num at hp
  norm_num [corner, embed]
  apply mul_left_cancel₀ hn
  linear_combination 2 * one_add_zeta_add + hq

private theorem embed_left_iterate (k : ℕ) :
    embed ((pentagon.step .a)^[k] corner) = (rotation 5 leftCenter)^[k] (necklacePoint 5) := by
  induction k with
  | zero => exact embed_corner
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      pentagon_isSound.embed_step, ih]
    rfl

private theorem mem_leftSites (p : ℂ) :
    p ∈ leftSites.map embed ↔ p ∈ necklaceLeft 5 := by
  simp only [leftSites, List.map_map, List.mem_map, Function.comp_apply, List.mem_range,
    embed_left_iterate, necklaceLeft, Set.mem_range]
  exact ⟨fun ⟨k, hk, hp⟩ ↦ ⟨⟨k, hk⟩, hp⟩, fun ⟨k, hp⟩ ↦ ⟨k, k.isLt, hp⟩⟩

private theorem mem_rightSites (p : ℂ) :
    p ∈ rightSites.map embed ↔ p ∈ Neg.neg '' necklaceLeft 5 := by
  simp only [rightSites, List.map_map, List.mem_map, Function.comp_apply, embed_smul]
  constructor
  · rintro ⟨q, hq, hp⟩
    refine ⟨q.embed, (mem_leftSites _).mp (List.mem_map_of_mem hq), ?_⟩
    simpa using hp
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ((mem_leftSites _).mpr hz)
    exact ⟨q, hq, by simp⟩

/-- The plotted vertices are the entire strict orbit of the contact. -/
theorem sites_eq :
    {p | p ∈ sites.map embed} = strictOrbit 5 (necklaceRadius 5) fiveContact := by
  rw [five_strictOrbit_necklace fiveContact_mem, fiveNecklace]
  ext p
  simp only [Set.mem_ofPred_eq, sites, List.mem_map, List.mem_eraseDups]
  rw [← List.mem_map, List.map_append, List.mem_append, mem_leftSites, mem_rightSites, Set.mem_union]

/-- The marked exit follows a right turn from the upper corner. -/
theorem exit_coordinates :
    contact.embed = fiveContact ∧ exitSite.embed = Letter.glob 5 .a fiveContact := by
  have hc : contact.embed = fiveContact := by
    rw [contact, pentagon_isSound.embed_step, embed_corner, fiveContact]
  exact ⟨hc, by rw [exitSite, pentagon_isSound.embed_step, hc]⟩

/-- The five-vertex polygons share two vertices, and the exit leaves their union. -/
theorem site_data :
    leftSites.length = 5 ∧ rightSites.length = 5 ∧
      leftSites.filter rightSites.contains = [corner, (-1 : ℤ) • corner] ∧
      sites.length = 8 ∧ contact ∈ rightSites ∧ exitSite ∉ sites := by
  decide +kernel

/-- The marked turn attains its exact price, and the directed lower bound needs eight sites. -/
theorem necklace_price :
    let S := necklaceRadius 5
    let z := Letter.glob 5 .a fiveContact
    (disks 5).run [.a] fiveContact = z ∧ (disks 5).price [.a] fiveContact = S ∧
      (disks 5).endpoint fiveContact z = ENNReal.ofReal S ∧
      (∀ N, Within 5 S fiveContact z N ↔ 8 ≤ N) ∧ ¬ Fence 5 S z fiveContact := by
  obtain ⟨h, hN, hf⟩ := necklace_exit
  refine ⟨rfl, ?_, h, hN, hf⟩
  change max (dist fiveContact leftCenter) 0 = _
  rw [max_eq_left dist_nonneg, five_exit_radius.1]

theorem necklace_budget {N : ℕ} : Certified 5 (necklaceRadius 5) N ↔ 8 ≤ N :=
  certified_five_iff

theorem budget_above_necklace {r : ℝ} (hr : necklaceRadius 5 < r) : Certified 5 r 1 :=
  certified_of_superRadius_lt five_admissible (superRadius_five_eq_necklaceRadius ▸ hr)

/-- The inclusion–exclusion formula, also evaluated over ℚ for the drawing. -/
def differenceFormula {K : Type*} [DivisionRing K] (r : K) : K :=
  let M (k : ℕ) := r ^ k / (1 - r ^ k)
  M 2 + M 11 - M 22 - M 3 - M 5 - M 7 + M 15 + M 21 + M 35 - M 105

/-- Every evaluation in the drawing takes place in exact rational arithmetic. -/
theorem ratCast_differenceFormula (r : ℚ) :
    (↑(differenceFormula r) : ℝ) = differenceFormula (r : ℝ) := by
  simp only [differenceFormula, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_one]

/-- Exact signs of the formula at the four displayed endpoints. -/
theorem bracket_signs :
    (0 : ℚ) < differenceFormula (88 / 100) ∧ differenceFormula (90 / 100 : ℚ) < 0 ∧
      differenceFormula (97 / 100 : ℚ) < 0 ∧ 0 < differenceFormula (98 / 100 : ℚ) := by
  decide +kernel

#print axioms sites_eq
#print axioms exit_coordinates
#print axioms site_data
#print axioms necklace_price
#print axioms necklace_budget
#print axioms budget_above_necklace
#print axioms ratCast_differenceFormula
#print axioms bracket_signs

private def navy := "#0b1d31"
private def ink := "#193045"
private def ice := "#bfd2e3"
private def mint := "#74e6dc"
private def blue := "#a4c6ff"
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

private def arrow (name color : String) : String :=
  s!"<defs><marker id='{name}' viewBox='0 0 10 10' refX='8' refY='5' " ++
    "markerWidth='7' markerHeight='7' orient='auto-start-reverse'>" ++
    path "M0 0L10 5L0 10Z" "none" 0 color ++ "</marker></defs>\n"

private def frame (title desc body : String) : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' width='1600' height='940' " ++
  "viewBox='0 0 1600 940' font-family='Helvetica,Arial,sans-serif' " ++
  "role='img' aria-labelledby='title desc'>\n" ++
  s!"<title id='title'>{title}</title>\n<desc id='desc'>{desc}</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6 -->\n" ++
  rect 0 0 1600 940 "white" ++ rect 0 0 760 940 navy ++ body ++ "</svg>\n"

private def header (light : Bool) (tag title subtitle : String) : String :=
  let x := if light then 812 else 48
  label x 52 tag (if light then teal else mint) 17 700 ++
  label x 100 title (if light then ink else "white") 38 700 ++
  label x 140 subtitle (if light then ink else ice) 21

/-- Convert exact addresses to pixels using the same fifth-root projection as OpeningPlate. -/
private def project (q : Cyc) : ℤ × ℤ :=
  let re := 1000000 * q.c0 + 309017 * q.c1 - 809017 * (q.c2 + q.c3)
  let im := 951057 * q.c1 + 587785 * (q.c2 - q.c3)
  (380 + (97 * re + 500000) / 1000000, 463 + (-97 * im + 500000) / 1000000)

private def plotPolygon (qs : List Cyc) (stroke fill : String) : String :=
  let points := String.intercalate " " (qs.map fun q ↦
    let (x, y) := project q
    s!"{x},{y}")
  s!"<polygon points='{points}' stroke='{stroke}' stroke-width='2' fill='{fill}' " ++
    "fill-opacity='.75' stroke-linejoin='round'/>\n"

private def necklaceGeometry : String :=
  let (qx, qy) := project corner
  let (lx, ly) := project ((-1 : ℤ) • corner)
  let (cx, cy) := project contact
  let (zx, zy) := project exitSite
  header false "FIVEFOLD DISK ROTATIONS" "The fivefold necklace"
    "The two pentagons share the side from −q to q." ++
  arrow "exit-tip" amber ++ arrow "right-tip" blue ++
  circle 283 463 258 "#102940" "stroke='#54748d' stroke-width='1.5'" ++
  circle 477 463 258 "#182e43" "opacity='.58'" ++
  circle 477 463 258 "none" "stroke='#537087' stroke-width='1.5'" ++
  path "M27 463H733M380 202V723" "#496177" 1 "none" "stroke-dasharray='4 6'" ++
  plotPolygon leftSites mint "#145057" ++
  plotPolygon rightSites blue "#304964" ++
  path s!"M{qx} {qy}L{lx} {ly}" ice 2 "none" "stroke-dasharray='3 6'" ++
  path s!"M283 463L{cx} {cy}M283 463L{zx} {zy}" "#8b7863" 1 "none"
    "stroke-dasharray='4 6'" ++
  path s!"M{qx} {qy}A120 120 0 0 1 {cx-7} {cy-2}" blue 2 "none"
    "stroke-dasharray='4 5' marker-end='url(#right-tip)'" ++
  path s!"M{cx} {cy}A258 258 0 0 1 {zx+7} {zy-8}" amber 3 "none"
    "marker-end='url(#exit-tip)'" ++
  String.join (sites.map fun q ↦
    let (x, y) := project q
    let shared := leftSites.contains q && rightSites.contains q
    circle x y 5 (if shared then "white" else if leftSites.contains q then mint else blue)) ++
  circle 283 463 3 ice ++ circle 477 463 3 ice ++
  label 283 491 "−1" ice 17 700 "middle" ++ label 477 491 "+1" ice 17 700 "middle" ++
  label (qx-12) (qy-20) "q" "white" 20 700 "end" ++ label (lx-12) (ly+27) "−q" "white" 20 700 "end" ++
  label 428 330 "Right turn B" blue 18 700 "middle" ++
  diamond cx cy 8 amber ++
  path s!"M{cx+8} {cy-5}l28 -41h23" amber ++
  label (cx+67) (cy-41) "Rim contact x" amber 20 700 ++
  label 572 529 "Left turn A" amber 20 700 ++
  circle zx zy 7 navy "stroke='#ffcc78' stroke-width='3'" ++
  path s!"M{zx+7} {zy+4}l21 28h19" amber ++
  label (zx+56) (zy+39) "Exit z" amber 20 700 ++
  path "M48 768H712" "#45647b" ++
  label 48 815 "S = 2√(4 − √5)" "white" 25 700 ++
  label 303 815 "q = i tan(π/5)" ice 23 ++
  path "M48 861h24" mint 3 ++ label 83 868 "Left pentagon" ice 19 ++
  path "M268 861h24" blue 3 ++ label 303 868 "Right pentagon" ice 19 ++
  circle 494 861 5 "white" ++ label 508 868 "Shared corners" ice 19

private def necklaceCertificate : String :=
  header true "EXACT ENDPOINT PRICE" "One turn, eight sites"
    "A closed left turn attains price S from x to z." ++
  arrow "certificate-tip" ochre ++
  rect 812 196 736 248 "#f6f9fa" "rx='8' stroke='#d7e4e8'" ++
  label 839 239 "AT PRICE S" teal 17 700 ++
  String.join ((List.range 8).map fun i ↦ circle (894 + 27 * (i % 4 : ℕ))
    (318 + 27 * (i / 4 : ℕ)) 7 teal) ++
  path "M1050 332H1324" ochre 2 "none" "marker-end='url(#certificate-tip)'" ++
  diamond 1186 332 6 ochre ++
  label 1186 306 "Closed rim turn A" ochre 20 700 "middle" ++
  circle 1416 332 31 "none" "stroke='#86a1a6' stroke-width='1.4' stroke-dasharray='3 4'" ++
  circle 1416 332 20 "none" "stroke='#86a1a6' stroke-width='1.4' stroke-dasharray='3 4'" ++
  circle 1416 332 7 "white" "stroke='#934c0b' stroke-width='2'" ++
  label 935 401 "Source x" ink 20 700 "middle" ++
  label 1416 401 "Target z" ink 20 700 "middle" ++
  label 812 499 "FROM x" teal 17 700 ++
  label 812 553 "8 sites" ink 41 700 ++
  label 812 593 "Every finite lower certificate contains" ink 20 ++
  label 812 623 "the entire strict orbit of x." ink 20 ++
  path "M1171 479V643" rule ++
  label 1201 499 "FROM z" ochre 17 700 ++
  label 1201 553 "No finite certificate" ink 31 700 ++
  label 1201 593 "The strict orbit from z is dense" ink 20 ++
  label 1201 623 "in the closed union." ink 20 ++
  path "M812 690H1548" rule ++
  label 812 736 "UNIVERSAL BUDGET FOR PAIRS OF PRICE r" teal 17 700 ++
  label 812 787 "r = S" ink 24 700 ++
  label 962 787 "8 sites always suffice, and some pair needs all 8." ink 21 ++
  label 812 841 "r &gt; S" ink 24 700 ++
  label 962 841 "1 site always suffices." ink 21 ++
  label 812 891 "The budget uses the cheaper of the two orientations." ink 19

private def necklacePlate : String :=
  frame "The fivefold necklace exit and its certificate"
    ("Two pentagons share upper and lower corners and make the eight-site strict orbit. " ++
      "A clockwise left turn on the rim exits that orbit at exact price S. The source requires " ++
      "all eight sites to certify the lower bound. The target has a dense strict orbit. " ++
      "At larger prices a one-site certificate suffices for every pair.")
    (necklaceGeometry ++ necklaceCertificate)

private def firstBracket : ℕ × ℕ := (88, 90)
private def secondBracket : ℕ × ℕ := (97, 98)

private def round (q : ℚ) : ℤ := (q + 1 / 2).floor

/-- Weights in thousandths on an affine scale. -/
private def plotX (k : ℕ) : ℤ := 105 + (600 * ((k : ℤ) - 850) + 67) / 135

private def plotY (v : ℚ) : ℤ := 457 - round (1990 * v)

private def weight (k : ℕ) : String := s!"0.{k}"

private def gridRow (v : ℚ) (value : String) : String :=
  let y := plotY v
  path s!"M105 {y}H705" (if v = 0 then ice else "#35536b") 1 "none"
    (if v = 0 then "stroke-dasharray='5 4'" else "") ++ label 92 (y+6) value ice 16 400 "end"

private def plotBand (b : ℕ × ℕ) (fill : String) : String :=
  let x := plotX (10 * b.1)
  let w := plotX (10 * b.2) - x
  rect x 220 w 437 fill "opacity='.25'"

private def readingPlot : String := Id.run do
  let mut line := ""
  for i in [:136] do
    let k := i + 850
    let x := plotX k
    let y := plotY (differenceFormula ((k : ℚ) / 1000))
    line := line ++ (if i = 0 then "M" else "L") ++ s!"{x} {y}"
  let mut marks := ""
  for k in [85, 88, 90, 93, 95, 97, 98] do
    let x := plotX (10 * k)
    marks := marks ++ path s!"M{x} 657v8" ice ++
      label x 693 (weight k) ice 16 400 "middle"
  for (b, fill) in [(firstBracket, amber), (secondBracket, blue)] do
    for k in [b.1, b.2] do
      let x := plotX (10 * k)
      let value := differenceFormula ((k : ℚ) / 100)
      let y := plotY value
      marks := marks ++ circle x y 6 fill "stroke='#0b1d31' stroke-width='2'" ++
        label (x + (if k = secondBracket.2 then -17 else 0))
          (if 0 < value then y-18 else y+30) (if 0 < value then "+" else "−") fill 23 700 "middle"
  return header false "PRINCIPAL CHARACTER READINGS" "Levels 105 and 22"
    "The two readings exchange order in two disjoint brackets." ++
    label 105 198 "Δ(r) = P₁₀₅(r) − P₂₂(r)" ice 22 700 ++
    rect 105 220 600 437 "#122b40" ++ plotBand firstBracket "#b98c53" ++
    plotBand secondBracket "#5d83b9" ++
    gridRow (1/10) "+0.10" ++ gridRow (1/20) "+0.05" ++ gridRow 0 "0" ++
    gridRow (-1/20) "−0.05" ++ gridRow (-1/10) "−0.10" ++
    path "M105 220V657H705" "#7791a4" ++
    path line mint 3 "none" "stroke-linejoin='round' stroke-linecap='round'" ++
    marks ++ label 705 731 "weight r" ice 18 700 "end" ++
    path "M48 768H712" "#45647b" ++
    rect 48 804 15 15 amber "rx='3'" ++ label 78 818 "First bracket" ice 20 ++
    rect 284 804 15 15 blue "rx='3'" ++ label 314 818 "Second bracket" ice 20 ++
    label 48 873 "Curve drawn from exact rational samples." ice 20

private def bracketCard (x : ℤ) (b : ℕ × ℕ) (title fill edge : String)
    (signs : String × String) (variableName : String) : String :=
  let a := x + 60
  let z := x + 294
  rect x 399 354 241 fill "rx='8'" ++
  label (x+27) 439 title edge 17 700 ++
  label a 497 signs.1 edge 37 700 "middle" ++
  label z 497 signs.2 edge 37 700 "middle" ++
  path s!"M{a} 525H{z}" edge 2 ++
  circle a 525 6 fill s!"stroke='{edge}' stroke-width='2'" ++
  circle z 525 6 fill s!"stroke='{edge}' stroke-width='2'" ++
  label a 562 (weight b.1) ink 21 700 "middle" ++
  label z 562 (weight b.2) ink 21 700 "middle" ++
  label (x+177) 610 s!"∃ {variableName} ∈ ({weight b.1}, {weight b.2})" ink 24 700 "middle"

private def readingCertificate : String :=
  header true "EXACT SIGN CERTIFICATES" "Two distinct ties"
    "Each sign reversal yields an interior zero of Δ." ++
  rect 812 192 736 166 "#f6f9fa" "rx='8' stroke='#d7e4e8'" ++
  label 839 239 ("M<tspan baseline-shift='sub' font-size='70%'>k</tspan>(r) = " ++
    "r<tspan baseline-shift='super' font-size='70%'>k</tspan> / " ++
    "(1 − r<tspan baseline-shift='super' font-size='70%'>k</tspan>)") teal 25 700 ++
  label 839 285 "Δ(r) = M₂ + M₁₁ − M₂₂ − M₃ − M₅ − M₇" ink 25 ++
  label 916 322 "+ M₁₅ + M₂₁ + M₃₅ − M₁₀₅" ink 25 ++
  bracketCard 812 firstBracket "FIRST CROSSING BRACKET" "#fff4e6" ochre ("+", "−") "u" ++
  bracketCard 1194 secondBracket "SECOND CROSSING BRACKET" "#eaf1fc" "#345988" ("−", "+") "v" ++
  path "M812 690H1548" rule ++
  label 812 739 "WHAT THE BRACKETS PROVE" teal 17 700 ++
  label 812 794 "P₁₀₅(u) = P₂₂(u)    and    P₁₀₅(v) = P₂₂(v)" ink 27 700 ++
  label 812 846 "Both weights are algebraic irrational numbers." ink 21

private def crossingsPlate : String :=
  frame "Two crossing brackets for principal readings at levels 105 and 22"
    ("The difference is shown by rational samples of an exact inclusion–exclusion formula. " ++
      "It has signs plus and minus at 0.88 and 0.90, and minus and plus at 0.97 and 0.98. " ++
      "Each open interval contains a tie, and the two weights are algebraic irrational.")
    (readingPlot ++ readingCertificate)

private def checkData : IO Unit := do
  let shared := leftSites.filter rightSites.contains
  unless (leftSites.length, rightSites.length, shared.length, sites.length) == (5, 5, 2, 8) &&
      rightSites.contains contact && !sites.contains exitSite do
    throw (IO.userError "Fivefold necklace replay failed")
  let signs (b : ℕ × ℕ) :=
    (compare (differenceFormula ((b.1 : ℚ) / 100)) 0,
      compare (differenceFormula ((b.2 : ℚ) / 100)) 0)
  unless signs firstBracket == (.gt, .lt) && signs secondBracket == (.lt, .gt) &&
      firstBracket.2 < secondBracket.1 do
    throw (IO.userError "Reading sign replay failed")
  IO.println "Two pentagons, 2 shared corners, 8 strict sites, 2 disjoint reading brackets"

def render (check : Bool) : IO Unit := do
  checkData
  let plates := [("fivefold-necklace-exit", necklacePlate), ("exceptional-crossings", crossingsPlate)]
  for (name, body) in plates do
    let file := s!"notes/figures/physics/{name}.svg"
    if check then
      unless (← IO.FS.readBinFile file) == body.toUTF8 do
        throw (IO.userError s!"{file} differs from its replay")
    else
      IO.FS.writeFile file body

end SeparationPlate

def main : List String → IO Unit
  | ["--plate"] => SeparationPlate.render false
  | ["--check"] => SeparationPlate.render true
  | _ => throw (IO.userError "Use SeparationPlate.lean --plate or --check")

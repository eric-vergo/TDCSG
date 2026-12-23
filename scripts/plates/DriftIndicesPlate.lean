/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
import TDCSG.Smoothing.DriftIndices

/-!
# Physical and indexed views of the signed cutoff

Run `lake env lean --run scripts/plates/DriftIndicesPlate.lean [--check]`.
-/

open TDCSG.Smoothing.DriftIndices TDCSG.Smoothing.SlowResonance

namespace DriftIndicesPlate

private def aperture : ℚ := 9 / 25
private def budget : ℕ := 3
private def terminal : ℕ := 8 * budget + 6

private def drift (slow : Bool) : ℚ := if slow then -1 / 100 else 1 / 100

private def separation (slow : Bool) : ℕ := terminal + if slow then 2 else 1

private def threePhase (d : ℚ) : ℚ := 2 - (terminal - 1 / 2 : ℚ) * min d 0 / 8

private def sixPhase (d : ℚ) : ℚ := 347 / 50 - terminal * d / 16

/-- Angle in turns counted from the entry rim, before reduction modulo one. -/
private def phaseAt (d x p : ℚ) (i : ℕ) : ℚ := (x + i * (1 + d / 8)) / p

private def inDisk (d x : ℚ) (p i : ℕ) : Bool :=
  decide (Int.fract (phaseAt d x p i) ≤ aperture)

private theorem inDisk_eq_signal (d x : ℚ) (p i : ℕ) :
    inDisk d x p i = signal (aperture : ℝ) (x : ℝ) (d : ℝ) p i := by
  unfold inDisk phaseAt signal bit
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact_mod_cast (Iff.rfl :
    Int.fract ((x + i * (1 + d / 8)) / p) ≤ aperture ↔
      Int.fract ((x + i * (1 + d / 8)) / p) ≤ aperture)

private theorem threePhase_cast (d : ℚ) :
    (threePhase d : ℝ) = earlyRise terminal (d : ℝ) := by
  unfold threePhase earlyRise
  rcases le_total d 0 with h | h
  · rw [min_eq_left h, min_eq_left (by exact_mod_cast h)]
    push_cast
    rfl
  · rw [min_eq_right h, min_eq_right (by exact_mod_cast h)]
    push_cast
    rfl

private theorem sixPhase_cast (d : ℚ) :
    (sixPhase d : ℝ) = middleOffset terminal (d : ℝ) := by
  unfold sixPhase middleOffset
  push_cast
  rfl

private def three (slow : Bool) (i : ℕ) : Bool :=
  inDisk (drift slow) (threePhase (drift slow)) 4 i

private def six (slow : Bool) (i : ℕ) : Bool :=
  inDisk (drift slow) (sixPhase (drift slow)) 8 i

/-- The rational raster logic uses the same flags as the physical logistic turns. -/
private theorem flags_eq_logistic (slow : Bool) (i : ℕ) :
    three slow i = short (drift slow : ℝ) (earlyRise terminal (drift slow : ℝ)) i ∧
    six slow i = long (drift slow : ℝ) (middleOffset terminal (drift slow : ℝ)) i := by
  have hd : |(drift slow : ℝ)| ≤ 1 := by cases slow <;> norm_num [drift]
  have h := logistic (w := (aperture : ℝ)) (d := (drift slow : ℝ))
    (by norm_num [aperture]) (by norm_num [aperture]) hd
    (earlyRise terminal (drift slow : ℝ)) (middleOffset terminal (drift slow : ℝ))
  unfold three six short long
  rw [inDisk_eq_signal, inDisk_eq_signal, threePhase_cast, sixPhase_cast]
  norm_num [aperture] at h ⊢
  exact ⟨(congrFun h.1 i).symm, (congrFun h.2 i).symm⟩

/-- The printed lengths apply even when the receiver knows neither starting phase. -/
private theorem separation_spec (slow : Bool) (L : ℕ) :
    ambiguous (aperture : ℝ) (drift slow : ℝ) L budget ↔ L < separation slow := by
  have h := signed_cutoff (L := L) (t := budget) (d := (drift slow : ℝ))
    (by cases slow <;> norm_num [drift, budget])
  cases slow <;> norm_num [aperture, drift, budget, separation, terminal] at h ⊢ <;> exact h

private def mismatches (slow : Bool) (length : ℕ) : List ℕ :=
  (List.range length).filter fun i ↦ three slow i != six slow i

private theorem indexed_control :
    mismatches false (terminal + 1) = [6, 7, 14, 15, 22, 23, 30] ∧
    mismatches true (terminal + 1) = [6, 7, 14, 15, 22, 23] ∧
    mismatches true (terminal + 2) = [6, 7, 14, 15, 22, 23, 31] := by
  decide +kernel


private def navy := "#091c30"
private def ice := "#bfd7e6"
private def aqua := "#65dfd7"
private def gold := "#ffd283"
private def violet := "#b7bdfa"
private def ink := "#142c3c"
private def teal := "#087571"
private def purple := "#5659a6"
private def umber := "#a44822"
private def rule := "#c7d9df"

private def label (x y size : ℕ) (body color : String) (weight : ℕ := 400)
    (anchor : String := "start") : String :=
  s!"<text x='{x}' y='{y}' fill='{color}' font-size='{size}' font-weight='{weight}' " ++
    s!"text-anchor='{anchor}'>{body}</text>\n"

private def rect (x y w h radius : ℕ) (fill : String) : String :=
  s!"<rect x='{x}' y='{y}' width='{w}' height='{h}' rx='{radius}' fill='{fill}'/>\n"

private def circle (x y radius : Float) (fill stroke : String) (width : Float := 1) : String :=
  s!"<circle cx='{x}' cy='{y}' r='{radius}' fill='{fill}' stroke='{stroke}' " ++
    s!"stroke-width='{width}'/>\n"

private def line (x y u v : Float) (color : String) (width : Float := 1.4) : String :=
  s!"<line x1='{x}' y1='{y}' x2='{u}' y2='{v}' stroke='{color}' stroke-width='{width}'/>\n"

private def titled (title glyph : String) : String := s!"<g><title>{title}</title>\n{glyph}</g>\n"

private def ratLabel (q : ℚ) : String := (toString q).replace "-" "−"

private def signedLabel (q : ℚ) : String :=
  (if 0 < q then "+" else "") ++ ratLabel q

private def scale : Float := 102
private def tau : Float := 6.283185307179586

private def asFloat (q : ℚ) : Float := q.num.toFloat / q.den.toFloat

private def orbitRadius : Float := scale * 2 * Float.cos (tau * asFloat aperture / 2)

private def point (cx cy : Float) (phase : ℚ) : Float × Float :=
  let theta := tau * asFloat (phase - aperture / 2)
  (cx + orbitRadius * Float.cos theta, cy - orbitRadius * Float.sin theta)

private def physicalMap (slow : Bool) (left : ℕ) : String := Id.run do
  let d := drift slow
  let cx := (left + 75).toFloat
  let cy := 326.0
  let dx := cx + scale
  let (entryX, entryY) := point cx cy 0
  let (exitX, exitY) := point cx cy aperture
  let mut s := label left 180 19 (s!"d = {signedLabel d}") gold 700 ++
    label left 205 16 (s!"{ratLabel (1 + d / 8)} of resonant speed") ice ++
    circle dx cy scale "#132c40" "#496b81" 1.3 ++
    line (cx - orbitRadius) cy (dx + scale) cy "#304b61" 1 ++
    circle cx cy orbitRadius "none" "#849eaf" 1.4 ++
    s!"<path d='M {entryX} {entryY} A {orbitRadius} {orbitRadius} 0 0 0 {exitX} {exitY}' " ++
    s!"fill='none' stroke='{gold}' stroke-width='3'/>\n" ++
    circle cx cy 2.8 ice "none" ++ circle dx cy 2.8 ice "none" ++
    label (left + 75) 348 15 "0" ice 500 "middle" ++
    label (left + 177) 348 15 "1" ice 500 "middle"
  for (order, phase, period, color, active) in
      [(6, sixPhase d, (8 : ℚ), violet, six slow), (3, threePhase d, (4 : ℚ), aqua, three slow)] do
    for i in [:terminal + 2] do
      if i == terminal then continue
      let a := phaseAt d phase period i
      let (x, y) := point cx cy (Int.fract a)
      s := s ++ circle x y 1.65 (if active i then color else navy) color 0.85
    let a := phaseAt d phase period terminal
    let (x, y) := point cx cy (Int.fract a)
    let marker := circle x y 6.4 navy color 1.5 ++
      (if active terminal then circle x y 3.6 color "none" else "")
    s := s ++ titled (s!"Order {order}, tick {terminal}. Phase {ratLabel (Int.fract a)} " ++
      s!"turns from entry, modulo one.") marker
  return s

private def shortGap (slow : Bool) : ℚ :=
  let d := drift slow
  let a := phaseAt d (threePhase d) 4 terminal
  a - ⌊a + 1 / 2⌋

private theorem gap_control : shortGap true = -1 / 6400 ∧ shortGap false = 3 / 320 := by
  decide +kernel

/-- The horizontal scale is angle from the entry rim, with its sign preserved. -/
private def rimDetail : String := Id.run do
  let project := fun (a : ℚ) ↦ 133 + 8 * asFloat (6400 * a)
  let entry := project 0
  let slow := project (shortGap true)
  let fast := project (shortGap false)
  return rect 44 510 612 186 10 "#132c40" ++
    label 65 548 22 (s!"Order 3 at tick {terminal}") "#ffffff" 700 ++
    label 65 576 17 "Signed arc position from the entry rim" ice ++
    line 79 624 entry 624 "#849eaf" 2 ++
    line entry 624 628 624 gold 2.5 ++
    line entry 604 entry 632 "#d4e6ef" 1.3 ++
    label 133 601 14 "Rim" ice 600 "middle" ++
    circle slow 624 5.5 "#132c40" aqua 2 ++
    circle fast 624 6 aqua "#132c40" 1.1 ++
    line slow 633 slow 642 aqua 1.1 ++
    line fast 633 fast 642 aqua 1.1 ++
    label 65 667 17 (s!"{signedLabel (shortGap true)} turn · outside") aqua 600 ++
    label 635 667 17 (s!"{signedLabel (shortGap false)} turns · inside") aqua 600 "end"

private def physical : String :=
  label 44 55 17 "CALIBRATED LOGISTIC TURNS" aqua 700 ++
  label 44 106 36 "One tick crosses the rim" "#ffffff" 700 ++
  label 44 145 19 "The same orbit circle meets the closed unit disk." ice ++
  physicalMap false 44 ++ physicalMap true 368 ++
  circle 51 465 5 aqua "none" ++ label 64 471 17 "Order 3" ice ++
  circle 158 465 5 violet "none" ++ label 171 471 17 "Order 6" ice ++
  line 266 465 288 465 gold 3 ++ label 300 471 17 "Observed arc" ice ++
  circle 444 465 6 "none" ice 1.4 ++ label 458 471 17 (s!"Tick {terminal}") ice ++
  rimDetail ++
  label 44 738 17 (s!"Arc width w = {ratLabel aperture} of a turn. Orbit radius r = 2 cos(πw).") ice

private def tickX (i : ℕ) : ℕ := 861 + 17 * i

private def mismatchMarker (x y : ℕ) : String :=
  s!"<path d='M {x} {y-6} l 6 6 l -6 6 l -6 -6 Z' fill='{umber}'/>\n"

private def diagramRow (slow : Bool) (y : ℕ) : String := Id.run do
  let count := (mismatches slow (terminal + 1)).length
  let ticks := String.intercalate ", " ((mismatches slow (terminal + 1)).map toString)
  let mut s := rect 737 y 666 149 10 "#f3f7f8" ++
    label 750 (y + 27) 18 (s!"d = {signedLabel (drift slow)}") ink 700
  for b in [:budget + 1] do
    let x := tickX (8 * b) - 8
    s := s ++ rect x (y + 34) 135 77 4 (if b % 2 == 0 then "#e7eff2" else "#edf3f5")
  s := s ++ rect (tickX terminal - 8) (y + 34) 16 77 3 "#fce7d9" ++
    rect (tickX (terminal + 1) - 8) (y + 34) 16 77 3 "#e4e5f5" ++
    label 750 (y + 53) 16 "Order 3" teal 600 ++
    label 750 (y + 78) 16 "Order 6" purple 600 ++
    label 750 (y + 103) 16 "Mismatch" umber 600
  for i in [:terminal + 2] do
    let x := tickX i
    let top := three slow i
    let bottom := six slow i
    let tickTitle := s!"Tick {i}. Order 3 = {if top then 1 else 0}. " ++
      s!"Order 6 = {if bottom then 1 else 0}."
    let topGlyph := if i == terminal && !top then
        circle x.toFloat (y + 48).toFloat 5.0 "none" umber 1.8
      else if top then rect (x - 5) (y + 43) 10 10 2 teal
      else circle x.toFloat (y + 48).toFloat 1.85 "#9aaeba" "none"
    let bottomGlyph := if bottom then rect (x - 5) (y + 68) 10 10 2 purple
      else circle x.toFloat (y + 73).toFloat 1.85 "#9aaeba" "none"
    let diff := if top != bottom then mismatchMarker x (y + 98) else ""
    s := s ++ titled tickTitle (topGlyph ++ bottomGlyph ++ diff)
  return s ++
    label 750 (y + 133) 17 (s!"{count} mismatches through tick {terminal}") ink 600 ++
    label 1057 (y + 133) 17 ticks umber 600

private def lengthCard (slow : Bool) (x : ℕ) : String :=
  let length := separation slow
  let total := (mismatches slow length).length
  rect x 565 324 98 10 (if slow then "#eeeffa" else "#e6f3f1") ++
  label (x + 16) 592 16 (s!"d = {signedLabel (drift slow)}") (if slow then purple else teal) 700 ++
  label (x + 16) 633 32 (s!"{length} ticks") ink 700 ++
  label (x + 308) 631 16 (s!"{total} mismatches") ink 600 "end"

private def proof : String := Id.run do
  let mut s := label 737 55 17 "PROOF DIAGRAM    /    INDEXED FLAGS" teal 700 ++
    label 737 106 36 "The first separating length" ink 700 ++
    label 737 145 19 (s!"Each candidate allows {budget} substitutions and an unknown phase.") ink ++
    label 750 190 15 "Tick" teal 700
  for i in [:terminal + 2] do
    let color := if i == terminal then umber else if terminal < i then purple else ink
    s := s ++ label (tickX i) 190 13 (toString i) color 700 "middle"
  return s ++ diagramRow false 202 ++ diagramRow true 365 ++
    label 737 546 17 (s!"A common record needs at most {2 * budget} mismatches.") ink 600 ++
    lengthCard false 737 ++ lengthCard true 1079 ++
    line 737 686 1403 686 rule ++
    label 737 714 18 "Peeling three full blocks forces six mismatches for any phases." ink ++
    label 737 743 18 "The remaining ticks force the seventh at each stated cutoff." ink

def svg : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 1440 778' width='1440' height='778' " ++
  "font-family='Helvetica,Arial,sans-serif' role='img' aria-labelledby='title desc'>\n" ++
  "<title id='title'>One extra tick for a slowdown</title>\n" ++
  "<desc id='desc'>The calibrated three- and sixfold orbit sites at drift plus and " ++
  "minus one hundredth. A slowdown drops the order-three hit at tick 30. With three " ++
  "substitutions per candidate, the first separating lengths are 31 at positive drift " ++
  "and 32 at negative drift.</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6 -->\n" ++
  rect 0 0 1440 778 0 "#ffffff" ++ rect 0 0 700 778 0 navy ++ physical ++ proof ++ "</svg>\n"

end DriftIndicesPlate

def main (args : List String) : IO Unit := do
  let path := "notes/figures/smoothing/signed-cutoff.svg"
  let plate := DriftIndicesPlate.svg
  match args with
  | [] => IO.FS.writeFile path plate
  | ["--check"] =>
    unless (← IO.FS.readFile path) == plate do
      throw (IO.userError "Regenerate signed-cutoff.svg with scripts/plates/DriftIndicesPlate.lean")
    IO.println "Signed cutoff plate matches."
  | _ => throw (IO.userError "Use DriftIndicesPlate.lean [--check]")

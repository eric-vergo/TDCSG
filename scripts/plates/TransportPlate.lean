/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.CriticalRadius.SturmianRealizationCost

/-!
# Golden returns and their endpoint cost test

Run `lake env lean --run scripts/plates/TransportPlate.lean --plate` to draw the plate,
or pass `--check` to compare it to the checked-in SVG.
-/

namespace TransportPlate

open TDCSG TDCSG.Continuation TDCSG.CriticalRadius TDCSG.CriticalRadius.Sturmian
open TDCSG.Physics.Fibonacci TDCSG.Suspension

private def crossings (i : Fin 7) : ℤ := ![0, 0, 1, 1, 2, 3, 3] i

private theorem alpha_bounds : 6180339 / 10000000 < alpha ∧ alpha < 6180340 / 10000000 := by
  have h : alpha ^ 2 + alpha = 1 := by
    rw [alpha_eq_sub_one]
    nlinarith [Real.goldenRatio_sq]
  constructor
  · by_contra! e
    nlinarith [mul_nonneg (sub_nonneg.mpr e) alpha_mem_Ioo.1.le]
  · by_contra! e
    nlinarith [mul_nonneg (sub_nonneg.mpr e) alpha_mem_Ioo.1.le]

private theorem floor_eq (i : Fin 7) :
    ⌊seed false + (i.val : ℝ) * alpha⌋ = crossings i := by
  rw [Int.floor_eq_iff]
  fin_cases i <;> norm_num [seed, crossings] <;> constructor <;>
    linarith [alpha_bounds.1, alpha_bounds.2]

/-- The horizontal coordinates of every plotted return are tied to one exact phase. -/
theorem phase_exact (i : Fin 7) :
    Int.fract (seed false + (i.val : ℝ) * alpha) =
      1 / 10 + (i.val : ℝ) * alpha - (crossings i : ℝ) := by
  rw [Int.fract, floor_eq]
  simp [seed]

private theorem chord_iterate (i : ℕ) :
    fiveChord.next^[i] (fiveChord.phase (seed false)) =
      fiveChord.phase (Int.fract (seed false + (i : ℝ) * alpha)) := by
  induction i with
  | zero => simp [Int.fract_eq_self.mpr (seed_mem false)]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih,
      fiveChord.next_phase ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      fiveChord_tau, Int.fract_fract_add]
    push_cast
    congr 2
    ring

/-- Applying the concatenated disk word reaches the physical site at each plotted phase. -/
theorem chord_returns (i : Fin 7) :
    applyWord 5 (criticalRadius 5) (fiveChord.path (fiveChord.phase (seed false)) i.val)
      (fiveChord.point (fiveChord.phase (seed false))) =
      fiveChord.point (fiveChord.phase (1 / 10 + (i.val : ℝ) * alpha - (crossings i : ℝ))) := by
  rw [fiveChord.path_apply (fiveChord.phase_mem (seed_mem false)), chord_iterate, phase_exact]

private def returnLength (i : Fin 6) : ℤ :=
  5 + crossings i.succ - crossings i.castSucc

/-- The plotted transitions encode lengths of actual fivefold disk words. -/
theorem return_lengths (i : Fin 6) :
    ((fiveChord.word (fiveChord.next^[i.val] (fiveChord.phase (seed false)))).length : ℤ) =
      returnLength i := by
  rw [return_length (seed_mem false), lower, Int.cast_natCast, returnLength]
  have h₁ := floor_eq i.succ
  rw [Fin.val_succ, Nat.cast_add, Nat.cast_one] at h₁
  rw [h₁, ← Fin.val_castSucc i, floor_eq]
  omega

/-- All intermediate disk tests of the six displayed returns hold at the critical radius. -/
theorem prefix_valid :
    WordValid 5 (criticalRadius 5) (fiveChord.path (fiveChord.phase (seed false)) 6)
      (fiveChord.point (fiveChord.phase (seed false)))
      (fiveChord.point (fiveChord.phase (seed false))) :=
  path_valid (seed_mem false) 6

/-- For the illustrated golden slope and any fixed words, the four displayed costs
are necessary and sufficient for legality along one infinite selected itinerary. -/
theorem endpoint_tests {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (w : Bool → List Letter) (c h : ℂ) :
    let m := c + (1 - alpha) • h
    (wordCost n (w false) c ≤ r ∧ wordCost n (w false) m ≤ r) ∧
      (wordCost n (w true) m ≤ r ∧ wordCost n (w true) (c + h) ≤ r) ↔
    ∀ i, WordValid n r (w (bit alpha (seed false) i))
      (c + site h alpha (seed false) i) (c + site h alpha (seed false) i) := by
  simpa only [selectedCost, max_le_iff] using
    selectedCost_le_iff (n := n) alpha_irrational alpha_mem_Ioo.1 alpha_mem_Ioo.2 hr
      (seed false) w c h

/-- The seam chooses the wrapping word. The nonwrapping word is tested there by closure. -/
theorem seam_selects_wrap : bit alpha (1 - alpha) 0 = true := by
  rw [bit_eq_true alpha_mem_Ioo.1 alpha_mem_Ioo.2]
  simp [Int.fract_eq_self.mpr
    ⟨sub_nonneg.mpr alpha_mem_Ioo.2.le, sub_lt_self 1 alpha_mem_Ioo.1⟩]

#print axioms phase_exact
#print axioms chord_returns
#print axioms return_lengths
#print axioms prefix_valid
#print axioms endpoint_tests
#print axioms seam_selects_wrap

private def navy := "#0b1d31"
private def ink := "#193045"
private def ice := "#bfd2e3"
private def mint := "#74e6dc"
private def amber := "#ffcc78"
private def teal := "#006c65"
private def ochre := "#8e5119"

private def label (x y : ℤ) (value color : String) (size : ℕ := 18)
    (weight : ℕ := 400) (anchor : String := "start") : String :=
  s!"<text x='{x}' y='{y}' fill='{color}' font-size='{size}' font-weight='{weight}' " ++
    s!"text-anchor='{anchor}'>{value}</text>\n"

private def line (x y u v : ℤ) (color : String) (width : ℕ := 1)
    (attrs : String := "") : String :=
  s!"<path d='M{x} {y}L{u} {v}' fill='none' stroke='{color}' stroke-width='{width}' {attrs}/>\n"

private def circle (x y radius : ℤ) (color outline : String) : String :=
  s!"<circle cx='{x}' cy='{y}' r='{radius}' fill='{color}' stroke='{outline}' stroke-width='2'/>\n"

private def rect (x y w h : ℤ) (fill : String) (attrs : String := "") : String :=
  s!"<rect x='{x}' y='{y}' width='{w}' height='{h}' fill='{fill}' {attrs}/>\n"

/-- The drawing rounds affine phase coordinates to the nearest pixel using
`a ≈ 618034 / 1000000`. The exact coordinates and error bound are above. -/
private def phaseX (left right phase : ℤ) : ℤ :=
  left + ((right - left) * phase + 500000) / 1000000

private def seamPhase : ℤ := 381966

private def returnX (i : Fin 7) : ℤ :=
  phaseX 106 656 (100000 + (i.val : ℤ) * 618034 - crossings i * 1000000)

private def returnY (i : Fin 7) : ℤ := 213 + 58 * i.val

private def stepEdge (i : Fin 6) : String :=
  let x := returnX i.castSucc
  let y := returnY i.castSucc
  let u := returnX i.succ
  let v := returnY i.succ
  let len := returnLength i
  let color := if len == 5 then mint else amber
  let arrow := if len == 5 then "forward" else "wrap"
  let centerX := (x + u) / 2
  let centerY := (y + v) / 2
  line (x + (u - x) / 35) (y + 2) (u - (u - x) / 17) (v - 3) color 2
    s!"marker-end='url(#{arrow})'" ++
  rect (centerX - 16) (centerY - 12) 32 24 navy
    s!"rx='12' stroke='{color}' stroke-opacity='.68'" ++
  label centerX (centerY + 6) (toString len) color 16 700 "middle"

private def darkPanel : String :=
  let seam := phaseX 106 656 seamPhase
  rect 0 0 710 808 navy ++
  label 47 57 "FIVEFOLD CHORD" mint 17 700 ++
  label 46 105 "Golden return track" "white" 38 700 ++
  label 47 145 "Seven sites at phases tᵢ = {1/10 + ia}, a = 1/φ." ice 21 ++
  rect 106 185 (seam - 106) 393 mint "fill-opacity='.055'" ++
  rect seam 185 (656 - seam) 393 amber "fill-opacity='.055'" ++
  label 79 176 "i" ice 15 700 "middle" ++
  String.join ((List.finRange 7).map fun i ↦
    line 106 (returnY i) 656 (returnY i) "#355168" ++
    label 79 (returnY i + 6) (toString i.val) ice 16 400 "middle") ++
  line 106 185 106 578 "#618095" ++
  line seam 185 seam 578 "#8096a8" 1 "stroke-dasharray='4 5'" ++
  line 656 185 656 578 "#618095" ++
  line 106 578 656 578 "#7893a7" ++
  String.join ((List.finRange 6).map stepEdge) ++
  String.join ((List.finRange 7).map fun i ↦ circle (returnX i) (returnY i) 6 "white" navy) ++
  label 106 605 "0" ice 18 400 "middle" ++
  label seam 605 "1 − a" ice 18 400 "middle" ++
  label 656 605 "1" ice 18 400 "middle" ++
  label 381 634 "Normalized return phase" ice 18 700 "middle" ++
  line 48 681 77 681 mint 2 "marker-end='url(#forward)'" ++
  label 91 687 "No wrap · 5 letters" mint 18 700 ++
  line 355 681 384 681 amber 2 "marker-end='url(#wrap)'" ++
  label 399 687 "Wrap · 6 letters" amber 18 700 ++
  line 47 718 656 718 "#375369" ++
  label 47 752 "Arrows join successive returns. Disk paths between sites are omitted." ice 17 ++
  label 47 776 "The chord uses three disk words to produce the two lengths." ice 17

private def lightPanel : String :=
  let left := 763
  let right := 1396
  let seam := phaseX left right seamPhase
  label left 57 "TWO FIXED WORDS" teal 17 700 ++
  label left 105 "Four costs certify the track" ink 38 700 ++
  label left 145 "The words translate by ah and (a − 1)h, with h ≠ 0." ink 21 ++
  label left 191 "t = 0" ink 17 400 ++
  label seam 191 "t = 1 − a" ink 17 400 "middle" ++
  label right 191 "t = 1" ink 17 400 "end" ++
  line left 207 right 207 "#a4b8c4" ++
  line left 202 left 212 "#647b8d" ++
  line seam 202 seam 212 "#647b8d" ++
  line right 202 right 212 "#647b8d" ++
  label left 235 "c" ink 20 700 ++
  label seam 235 "m = c + (1 − a)h" ink 20 700 "middle" ++
  label right 235 "c + h" ink 20 700 "end" ++
  line seam 250 seam 440 "#9aafbd" 1 "stroke-dasharray='4 4'" ++
  label left 274 "Choose w₀ on [0, 1 − a)" teal 19 700 ++
  line left 299 seam 299 teal 4 "stroke-linecap='round'" ++
  circle left 299 6 teal teal ++
  circle seam 299 6 teal teal ++
  label left 330 "C₀(c)" teal 21 700 ++
  label seam 330 "C₀(m)" teal 21 700 "middle" ++
  label right 372 "Choose w₁ on [1 − a, 1)" ochre 19 700 "end" ++
  line seam 397 right 397 ochre 4 "stroke-linecap='round'" ++
  circle seam 397 6 ochre ochre ++
  circle right 397 6 ochre ochre ++
  label seam 428 "C₁(m)" ochre 21 700 "middle" ++
  label right 428 "C₁(c + h)" ochre 21 700 "end" ++
  rect left 455 (right - left) 44 "#eef4f7" "rx='5'" ++
  label (left + 16) 483 "At m the orbit chooses w₁. The closed test needs both costs." ink 18 700 ++
  label left 544 "One legal infinite track  →  four costs ≤ r" ink 22 700 ++
  label left 574 "Irrational returns are dense on each branch. Continuity" ink 19 ++
  label left 598 "extends the cost bound to both endpoints of each branch." ink 19 ++
  label left 647 "Four costs ≤ r  →  every starting phase works" ink 22 700 ++
  label left 677 "A word’s disk tests give a convex validity set. The endpoints" ink 19 ++
  label left 701 "therefore give legality along the whole branch segment." ink 19 ++
  line left 718 right 718 "#c2d0d9" ++
  label left 752 "Each C is the largest distance before a letter to its required centre." ink 17 ++
  label left 776 "All four markers are closed-disk tests at the common radius r." ink 17

private def plate : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' width='1442' height='808' " ++
  "viewBox='0 0 1442 808' font-family='Helvetica,Arial,sans-serif' " ++
  "role='img' aria-labelledby='title desc'>\n" ++
  "<title id='title'>Golden returns and the four endpoint costs</title>\n" ++
  "<desc id='desc'>Left, the order-five chord at intercept one tenth. The six displayed " ++
  "transitions have lengths five, six, five, six, six, five. Only the normalized return " ++
  "coordinates are drawn. Right, the two fixed words act on separate half-open branches. " ++
  "The four closed endpoint tests include both words at the seam. Density forces the tests " ++
  "from any one legal infinite track. Convexity gives legality for every phase.</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6.2 Sol -->\n" ++
  "<defs>\n" ++
  "<marker id='forward' markerWidth='9' markerHeight='9' refX='8' refY='4.5' " ++
  s!"orient='auto' markerUnits='userSpaceOnUse'><path d='M0 0L9 4.5L0 9Z' fill='{mint}'/>" ++
  "</marker>\n" ++
  "<marker id='wrap' markerWidth='9' markerHeight='9' refX='8' refY='4.5' " ++
  s!"orient='auto' markerUnits='userSpaceOnUse'><path d='M0 0L9 4.5L0 9Z' fill='{amber}'/>" ++
  "</marker>\n</defs>\n" ++
  rect 0 0 1442 808 "white" ++ darkPanel ++ lightPanel ++ "</svg>\n"

def render (check : Bool) : IO Unit := do
  let path := "notes/figures/physics/transport.svg"
  if check then
    unless (← IO.FS.readBinFile path) == plate.toUTF8 do
      throw (IO.userError "Transport plate differs from its replay")
  else
    IO.FS.writeFile path plate

end TransportPlate

def main : List String → IO Unit
  | ["--plate"] => TransportPlate.render false
  | ["--check"] => TransportPlate.render true
  | _ => throw (IO.userError "Use TransportPlate.lean --plate or --check")

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # The sharp width of a distinct-row affine menu on the finite fivefold orbit -/

open TDCSG TDCSG.Five TDCSG.Tensor
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Tensor.CrossingPower.CutSynthesis.FiniteSwitch
open TDCSG.Tiling.PatternSynthesis
open scoped goldenRatio

namespace MovablePlate

private abbrev initial : Word 16 := fun _ ↦ false

private noncomputable def sites : Fin 16 × Site → ℂ :=
  (Cyc.embed ∘ linkSite) ∘ linkLabel (twice 16) initial

private def orbitPoints : List Cyc := symmetric representatives

private def linkEndpoints : List Cyc :=
  (List.finRange 32).flatMap fun i ↦ [linkSite (i, false), linkSite (i, true)]

/-- The exact orbit and the endpoint bank have the displayed sizes. -/
theorem displayed_counts :
    (orbit 5 5 radius radius 0).encard = 71 ∧
    orbitPoints.length = 71 ∧ linkEndpoints.length = 64 ∧
    (orbitPoints.filter (· ∉ linkEndpoints)).length = 7 ∧
    (Set.range sites).encard = 64 := by
  refine ⟨at_switch, by decide, by decide, by decide +kernel, ?_⟩
  have hi : Function.Injective sites :=
    sweep.injective.comp (linkLabel (twice 16) initial).injective
  rw [hi.encard_range, ENat.card_eq_coe_fintype_card]
  rfl

/-- The displayed bank has an exact stable affine menu of thirty-two distinct rows. -/
theorem displayed_menu :
    (∀ x, sites x ∈ orbit 5 5 radius radius 0) ∧
    MovableTable sites (row (m := 16)) ∧ Function.Injective (row (m := 16)) := by
  refine ⟨fun _ ↦ linkSite_mem _, ?_, row_injective 16⟩
  simpa only [sites, twice_walk] using sweep.movable (by decide : 0 < 16) (twice 16) initial

/-- The affine upper bound applies even when a witness passes through a selected site. -/
theorem affine_upper {m : ℕ} {z : Fin m × Site → ℂ} {T : Fin (2 * m) → Word m}
    (hm : 0 < m) (hz : Function.Injective z) (ho : ∀ x, z x ∈ orbit 5 5 radius radius 0)
    (hT : Function.Injective T) (hcut : ∀ k, Realizable z (T k)) : m ≤ 16 :=
  movable_bound hm hz ho hT hcut

/-- A seventeen-copy walk escapes the bound by revisiting rows. -/
theorem seventeen_repeats :
    ∃ (z : Fin 17 × Site → ℂ) (T : Fin 34 → Word 17),
      (∀ x, z x ∈ orbit 5 5 radius radius 0) ∧ MovableTable z T ∧
      (Set.range T).encard = 18 := by
  let v : Word 17 := fun _ ↦ false
  obtain ⟨ho, ht⟩ := Retrace.seventeen v
  exact ⟨_, _, ho, ht, Retrace.rows v⟩

/-- Centered strict cuts attain width thirteen with twenty-six distinct rows. -/
theorem centered_thirteen :
    ∃ z : Fin 13 × Site → ℂ, (∀ x, z x ∈ orbit 5 5 radius radius 0) ∧
      StableTable z (row (m := 13)) ∧ Function.Injective (row (m := 13)) := by
  obtain ⟨ho, ht⟩ := menu (m := 13) (by decide) (by decide) (twice 13) (fun _ ↦ false)
  simp only [twice_walk] at ht
  exact ⟨_, ho, ht, row_injective 13⟩

/-- Centered strict cuts support at most twenty-seven distinct rows. -/
theorem centered_upper {m : ℕ} {z : Fin m × Site → ℂ} {T : Fin (2 * m) → Word m}
    (ho : ∀ x, z x ∈ orbit 5 5 radius radius 0) (hT : Function.Injective T)
    (hcut : ∀ k, ∃ θ b, StrictCut z θ 0 (T k) b) : m ≤ 13 := by
  have := centered_bound ho hT hcut
  omega

private def rayIndex : Fin 4 → Fin 35 := ![29, 9, 28, 27]

/-- The diagram's ordered ray sites come from the actual orbit coordinates. -/
theorem displayed_ray (i : Fin 4) :
    (representative (rayIndex i)).embed = (boundRayScale i : ℂ) * boundRayBase := by
  have h₁ : representative 9 = (2 : ℤ) • (representative 29).mulPhi := by decide
  have h₃ : representative 27 = (representative 9).mulPhi := by decide
  have h₂ : (2 : ℤ) • representative 28 = (representative 27).mulPhi := by decide
  have h₁' := congrArg Cyc.embed h₁
  have h₂' := congrArg Cyc.embed h₂
  have h₃' := congrArg Cyc.embed h₃
  norm_num only [Cyc.embed_smul, Cyc.embed_mulPhi, Int.cast_ofNat] at h₁' h₂' h₃'
  have hbase : boundRayBase = (representative 29).embed := rfl
  rw [hbase]
  fin_cases i
  · change (representative 29).embed = ((1 : ℝ) : ℂ) * (representative 29).embed
    simp
  · change (representative 9).embed = ((2 * φ : ℝ) : ℂ) * (representative 29).embed
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination h₁'
  · change (representative 28).embed = ((φ ^ 3 : ℝ) : ℂ) * (representative 29).embed
    simp only [Complex.ofReal_pow]
    linear_combination (h₂' + (φ : ℂ) * h₃' + (φ : ℂ) ^ 2 * h₁') / 2
  · change (representative 27).embed = ((2 * φ ^ 2 : ℝ) : ℂ) * (representative 29).embed
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
    linear_combination h₃' + (φ : ℂ) * h₁'

private def slotBefore : Fin 32 := 16
private def slotAfter : Fin 32 := 17
private def exchanged : Fin 32 := 16

private def upper (k i : Fin 32) (b : Bool) : Bool := decide (b = decide (i < k))

private noncomputable def cutSlope (k : Fin 32) : ℝ :=
  2 * (lines k).1 * zeta.im / (lines k).2.1

private noncomputable def cutHeight (k : Fin 32) : ℝ :=
  (lines k).2.2 * zeta.im / (lines k).2.1

/-- The displayed lines strictly separate all links, with the indicated side colors. -/
theorem displayed_side (k i : Fin 32) (b : Bool) :
    cutHeight k < (linkSite (i, b)).embed.im + cutSlope k * (linkSite (i, b)).embed.re ↔
      upper k i b = true := by
  rcases Bool.eq_or_eq_not b (decide (i < k)) with rfl | rfl
  · simpa [upper, cutHeight, cutSlope] using (sweep.split k i).2
  · simpa [upper, cutHeight, cutSlope] using (sweep.split k i).1.not_gt

/-- With successive links assigned to bits in two passes, the lines read their printed rows. -/
theorem displayed_cut (k : Fin 32) :
    StrictCut sites (Real.pi / 2 - Real.arctan (cutSlope k))
      (cutHeight k / √(1 + cutSlope k ^ 2)) (row k)
      (fun j ↦ decide (twice 16 (j, false) < k)) := by
  simpa only [sites, twice_walk, cutHeight, cutSlope] using
    Sweep.strict_of_split (twice 16) initial k (sweep.split k)

private def bits (w : Word 16) : String :=
  String.join ((List.finRange 16).map fun j ↦ if w j then "1" else "0")

/-- The second line exchanges both ends of exactly one link and flips the first bit. -/
theorem displayed_exchange :
    (∀ (i : Fin 32) b, upper slotBefore i b ≠ upper slotAfter i b ↔ i = exchanged) ∧
    bits (row slotBefore) = "1111111111111111" ∧ bits (row slotAfter) = "0111111111111111" := by
  decide

/- The renderer uses array indexing to avoid interpreting a nested finite case split. -/
private def linkArray : Vector (Fin 35 × Fin 35) 32 :=
  #v[(34, 2), (0, 26), (1, 3), (2, 5), (3, 4), (26, 29), (4, 7), (6, 6),
    (5, 8), (7, 9), (8, 28), (27, 27), (28, 10), (9, 11), (10, 12), (11, 16),
    (12, 13), (29, 14), (13, 15), (14, 31), (15, 32), (30, 30), (16, 17), (17, 18),
    (18, 19), (19, 20), (20, 21), (21, 33), (22, 22), (23, 23), (24, 24), (25, 25)]

private def replaySite (x : Fin 32 × Bool) : Cyc :=
  if x.2 then zero - representative (linkArray[x.1.val]).2
  else representative (linkArray[x.1.val]).1

private def replayCut (after : Bool) : ℤ × ℤ × ℤ :=
  if after then (-1, 47, -8) else (1, 47, -8)

/-- The executable arrays agree with the certified endpoints and plotted witnesses. -/
theorem replay_data :
    (∀ x, replaySite x = linkSite x) ∧
    replayCut false = lines slotBefore ∧ replayCut true = lines slotAfter := by
  have he : ∀ i : Fin 32, linkArray[i.val] = links i := by decide +kernel
  exact ⟨fun x ↦ by simp only [replaySite, linkSite, he], by decide, by decide⟩

#print axioms displayed_counts
#print axioms displayed_menu
#print axioms affine_upper
#print axioms seventeen_repeats
#print axioms centered_thirteen
#print axioms centered_upper
#print axioms displayed_ray
#print axioms displayed_side
#print axioms displayed_cut
#print axioms displayed_exchange
#print axioms replay_data

private def navy := "#0c192b"
private def ink := "#172a3a"
private def slate := "#435664"
private def mist := "#b7c7d9"
private def mint := "#87f2d4"
private def lilac := "#c8b8fa"
private def gold := "#ffce77"
private def teal := "#006255"
private def violet := "#673f76"

private def label (x y : Float) (value color : String) (size : ℕ)
    (weight : ℕ := 400) (anchor : String := "start") (attrs : String := "") : String :=
  s!"<text x='{x}' y='{y}' fill='{color}' font-size='{size}' font-weight='{weight}' " ++
    s!"text-anchor='{anchor}' {attrs}>{value}</text>\n"

private def mono (x y : Float) (value color : String) (size : ℕ) : String :=
  label x y value color size 600 "start" "font-family='Menlo,DejaVu Sans Mono,monospace'"

private def rect (x y w h r : Float) (fill : String) (stroke : String := "none") : String :=
  s!"<rect x='{x}' y='{y}' width='{w}' height='{h}' rx='{r}' fill='{fill}' stroke='{stroke}'/>\n"

private def path (d stroke : String) (width : Float := 1) (attrs : String := "") : String :=
  s!"<path d='{d}' fill='none' stroke='{stroke}' stroke-width='{width}' {attrs}/>\n"

private def circle (x y r : Float) (fill : String) (stroke : String := "none")
    (width : Float := 1) (attrs : String := "") : String :=
  s!"<circle cx='{x}' cy='{y}' r='{r}' fill='{fill}' stroke='{stroke}' " ++
    s!"stroke-width='{width}' {attrs}/>\n"

private def turn : Float := 6.283185307179586 / 5
private def scale : Float := 104
private def originX : Float := 362
private def originY : Float := 417

/-- Evaluate the four cyclotomic coefficients in the complex embedding for drawing. -/
private def coordinates (z : Cyc) : Float × Float := Id.run do
  let mut re := 0.0
  let mut im := 0.0
  let cs := #[z.c0, z.c1, z.c2, z.c3]
  for j in [:4] do
    let θ := turn * j.toFloat
    re := re + Float.cos θ * cs[j]!.toFloat
    im := im + Float.sin θ * cs[j]!.toFloat
  return (re, im)

private def screen (z : Cyc) : Float × Float :=
  let (x, y) := coordinates z
  (originX + scale * x, originY - scale * y)

private def screenCut (after : Bool) (x : Float) : Float :=
  let (a, b, c) := replayCut after
  let re := (x - originX) / scale
  originY - scale * (c.toFloat - 2 * a.toFloat * re) * Float.sin turn / b.toFloat

private def linksDrawn : List (Fin 32) := List.finRange 32

private def drawLink (i : Fin 32) : String :=
  let (x, y) := screen (replaySite (i, false))
  let (u, v) := screen (replaySite (i, true))
  let d := s!"M{x} {y}L{u} {v}"
  if i = exchanged then path d gold 2.3 "stroke-opacity='.88'"
  else path d "#9ab4cc" 1.05 "stroke-opacity='.32'"

private def endpoint (i : Fin 32) (b : Bool) : String :=
  let (x, y) := screen (replaySite (i, b))
  let color := if upper slotBefore i b then mint else lilac
  if i = exchanged then
    circle x y 8.1 navy gold 1.6 ++ circle x y 4.1 color
  else circle x y 3.6 color navy 1

private def unusedSite (z : Cyc) : String :=
  let (x, y) := screen z
  circle x y 3.25 navy "#94a7bd" 1.15

private def disk (x : Float) (color : String) : String :=
  let r := Float.sqrt (6 - Float.sqrt 5) * scale
  circle x originY r color "#4b6982" 1.2 "fill-opacity='.46'" ++
  path s!"M{x - 4} {originY}h8m-4 -4v8" "#8da4bb" 1.25

private def cutPath (after : Bool) : String :=
  s!"M46 {screenCut after 46}L678 {screenCut after 678}"

private def orbitDiagram : String :=
  let used := linksDrawn.flatMap fun i ↦ [replaySite (i, false), replaySite (i, true)]
  disk (originX - scale) "#18314b" ++ disk (originX + scale) "#1a3b48" ++
  String.join (linksDrawn.filter (· ≠ exchanged) |>.map drawLink) ++
  path (cutPath false) "#f3fcff" 1.6 "stroke-dasharray='7 5'" ++
  path (cutPath true) "#f3fcff" 1.55 "stroke-dasharray='1 5' stroke-linecap='round'" ++
  drawLink exchanged ++
  String.join ((orbitPoints.filter (· ∉ used)).map unusedSite) ++
  String.join (linksDrawn.map fun i ↦ endpoint i false ++ endpoint i true)

private def witnessRow (k : Fin 32) (x : Float) (current : Bool) : String :=
  let word := bits (row k)
  let text := if current then word else
    s!"<tspan fill='{gold}'>{word.take 1}</tspan>{word.drop 1}"
  path s!"M{x} 754h26" "#f3fcff" 1.7
    (if current then "stroke-dasharray='7 5'" else "stroke-dasharray='1 5' stroke-linecap='round'") ++
  label (x + 36) 760 s!"Cut {k.val}" mist 16 700 ++
  mono x 790 text "#f4f7fa" 18

private def geometryPanel : String :=
  label 46 60 "FIVEFOLD ORBIT FROM ZERO" mint 15 700 "start" "letter-spacing='2'" ++
  label 46 116 "Thirty-two distinct rows" "#fff" 49 700 ++
  label 46 154 "71 orbit sites · 64 used · 32 links" mist 24 ++
  label 46 187 "Closed disks of radius √(6 − √5) centered at ±1" mist 18 ++
  orbitDiagram ++
  circle 50 658 4 mint ++ label 63 664 "Above cut 16" mist 16 ++
  circle 202 658 4 lilac ++ label 215 664 "Below cut 16" mist 16 ++
  circle 356 658 3.6 navy "#94a7bd" 1.2 ++ label 369 664 "Unused site" mist 16 ++
  path "M513 658h24" gold 2 ++ label 546 664 "Link 16" mist 16 ++
  path "M46 693H678" "#31475e" ++
  label 46 725 "Cut 17 reverses link 16. Only the first bit changes." "#f4f7fa" 19 700 ++
  witnessRow slotBefore 46 true ++ witnessRow slotAfter 373 false

private def rayPosition (i : Fin 4) : Float :=
  let r (j : Fin 4) :=
    let (x, y) := coordinates (representative (rayIndex j))
    Float.sqrt (x * x + y * y)
  48 * r i / r 0

private def rayChart : String :=
  let middle : Float := 1083
  let threshold := (rayPosition 1 + rayPosition 2) / 2
  let l := middle - threshold
  let r := middle + threshold
  let dot (i : Fin 4) :=
    let p := rayPosition i
    let fill := if i < 2 then violet else teal
    circle (middle - p) 355 5.4 fill "#fff" 1.15 ++
    circle (middle + p) 355 5.4 fill "#fff" 1.15
  rect l 315 (2 * threshold) 65 0 "#f2e8f4" ++
  label middle 337 "Hypothetical central strip" violet 16 700 "middle" ++
  path "M780 355H1386" "#9badb9" 1.2 ++
  path s!"M{l} 315v65M{r} 315v65" violet 1.25 "stroke-dasharray='4 4'" ++
  String.join ((List.finRange 4).map dot) ++ circle middle 355 5.4 violet "#fff" 1.15 ++
  label (middle - rayPosition 1) 405 "−2φu" violet 17 700 "middle" ++
  label (middle - rayPosition 0) 405 "−u" violet 17 400 "middle" ++
  label middle 405 "0" violet 17 400 "middle" ++
  label (middle + rayPosition 0) 405 "u" violet 17 400 "middle" ++
  label (middle + rayPosition 1) 405 "2φu" violet 17 700 "middle" ++
  label (middle + rayPosition 2) 405 "φ³u" teal 17 400 "middle" ++
  label (middle + rayPosition 3) 405 "2φ²u" teal 17 400 "middle"

private def proofPanel : String :=
  label 774 60 "SHARP WIDTH WITH AFFINE CUTS" teal 15 700 "start" "letter-spacing='2'" ++
  label 774 116 "Sixteen copies" ink 54 700 ++
  label 774 155 "With strict cuts through zero, the maximum is thirteen." slate 22 ++
  path "M774 186H1394" "#d1dce5" ++
  label 774 227 "Why width 17 fails for distinct rows" ink 32 700 ++
  label 774 256 "A cut needs 34 selected sites on the side away from zero." slate 19 ++
  label 774 281 "Their reflections give 34 more. At most 3 sites fit between the lines." slate 19 ++
  rayChart ++
  label 774 445 "Reaching ±2φu would put 5 sites in the strip." violet 21 700 ++
  label 774 478 "So the three outer points on each ray always take the same side." slate 19 ++
  label 774 520 "Two sites with the same side history make one link redundant." slate 19 ++
  label 774 545 "The other 33 links give at most 33 sign patterns up to reversal." slate 19 ++
  label 774 570 "For 34 distinct rows, each outer triple can supply only one site." slate 19 ++
  rect 774 610 620 123 10 "#edf6f4" "#ccdfdc" ++
  label 796 663 "65 + 2 = 67" teal 35 700 ++
  label 1002 653 "available sites out of 68 needed" ink 21 700 ++
  label 1002 683 "65 off the triples, 1 from each triple" slate 17 ++
  label 774 766 "With repetitions, a 17-copy walk fits with 18 distinct readings." slate 18 ++
  label 774 793 "Width 18 already needs 72 sites in the 71-site orbit." slate 18

private def svg : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' width='1440' height='826' viewBox='0 0 1440 826' " ++
  "font-family='Helvetica,Arial,sans-serif' role='img' aria-labelledby='title desc'>\n" ++
  "<title id='title'>The movable fivefold cut supports sixteen copies</title>\n" ++
  "<desc id='desc'>Thirty-two links use sixty-four of the seventy-one sites in the finite " ++
  "fivefold zero orbit. Consecutive affine cuts labeled sixteen and seventeen exchange the " ++
  "endpoints of one link, changing the first bit. The ray diagram explains why " ++
  "an affine menu of thirty-four distinct rows at width seventeen would require sixty-eight sites " ++
  "where at most sixty-seven can be used.</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6.2 Sol -->\n" ++
  rect 0 0 1440 826 0 "#fff" ++ rect 0 0 724 826 0 navy ++ geometryPanel ++ proofPanel ++ "</svg>\n"

def render (check : Bool) : IO Unit := do
  let path := "notes/figures/tiling/movable-plate.svg"
  if check then
    unless (← IO.FS.readBinFile path) == svg.toUTF8 do
      throw (IO.userError s!"{path} differs from its replay")
    IO.println s!"Verified {path}"
  else
    IO.FS.writeFile path svg

end MovablePlate

def main : List String → IO Unit
  | ["--plate"] => MovablePlate.render false
  | ["--check"] => MovablePlate.render true
  | _ => throw (IO.userError "Use MovablePlate.lean --plate or --check")

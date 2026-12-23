/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Tiling
import TDCSG.Walls.AdaptiveRow

/-! # A checked diagram of the sampled return table and the four-site menu

Run with `--plate` to write the paired SVG or `--check` to compare it byte for byte.
-/

open TDCSG TDCSG.CriticalRadius TDCSG.Physics TDCSG.Tiling
open TDCSG.Walls TDCSG.Walls.StarModel

namespace SamplePlate

open SampleTable FactorLeak

private def bit (b : Bool) : String := if b then "1" else "0"

private def word (i : Fin 8) : String :=
  String.join ((List.finRange 4).map fun k ↦ bit (row i k))

private def chronological : String := String.ofList ((List.finRange 16).map fun k ↦
  if returnBits k then '1' else '0')

theorem displayed_data :
    chronological = "0101101011011010" ∧
      (List.finRange 8).map start = [0, 5, 2, 7, 1, 6, 3, 8] ∧
      (List.finRange 4).map Puncture.taps = [0, 2, 5, 7] ∧
      (List.finRange 4).map (Puncture.taps ∘ order) = [7, 2, 5, 0] ∧
      (List.finRange 8).map word =
        ["0000", "0001", "0101", "0111", "1111", "1110", "1010", "1000"] := by
  decide

/-- For each site, two rows coincide on all the other sites. -/
theorem omission_control (j : Fin 4) :
    ∃ i i' : Fin 8, i ≠ i' ∧ ∀ k : Fin 4, k ≠ j → row i (order k) = row i' (order k) :=
  (by decide : ∀ j : Fin 4, ∃ i i' : Fin 8, i ≠ i' ∧
    ∀ k : Fin 4, k ≠ j → row i (order k) = row i' (order k)) j

private inductive Search
  | leaf (i : Fin 8)
  | node (j : Fin 4) (leftBit : Bool) (left right : Search)

private def Search.run (w : Fin 4 → Bool) : Search → Fin 8
  | .leaf i => i
  | .node j b l r => if w j = b then l.run w else r.run w

private def search : Search :=
  .node 3 false
    (.node 1 false (.node 0 false (.leaf 0) (.leaf 1)) (.node 2 false (.leaf 2) (.leaf 3)))
    (.node 1 true (.node 0 true (.leaf 4) (.leaf 5)) (.node 2 true (.leaf 6) (.leaf 7)))

theorem search_eq (i : Fin 8) : search.run (row i ∘ order) = i :=
  (by decide : ∀ i, search.run (row i ∘ order) = i) i

theorem chart_site {r : ℝ} {E : Set ℂ}
    (hr : Supercritical.necklaceRadius 5 ≤ r) (hE : ¬ Five.RelativelyDense E) (j : Fin 4) :
    ∃ a : Five.Label, Five.Label.weight a = 0 ∧ Five.Label.internal a ∉ E ∧
      ∀ i : Fin 8, ∀ z ∈ Metric.closedBall (AdaptiveRow.seed i) (AdaptiveRow.width r 8),
        Five.Label.internal a ∈ sample z 0 r ↔ row i (order j) = true := by
  obtain ⟨a, hw, hsurvives, hsite⟩ :=
    AdaptiveRow.interval_test hr 8 hE (j.val + 1) (j.val + 5) (by omega)
  refine ⟨a, hw, hsurvives, fun i z hz ↦ ?_⟩
  rw [hsite i z hz, interval]
  omega

theorem chart_budget {r : ℝ} {E : Set ℂ}
    (hr : Supercritical.necklaceRadius 5 ≤ r) (hE : ¬ Five.RelativelyDense E) (m d : ℕ) :
    AdaptiveRow.Budget r 8 (AdaptiveRow.width r 8) E m d ↔ 4 ≤ m ∧ 3 ≤ d := by
  rw [AdaptiveRow.budget_iff hr (by decide) hE]
  have h : 8 ≤ 2 ^ d ↔ 3 ≤ d := by
    change 2 ^ 3 ≤ 2 ^ d ↔ _
    exact Nat.pow_le_pow_iff_right (by decide)
  rw [h]
  omega

theorem two_row_pairs :
    word (codeRow (false, false)) = "0000" ∧ word (codeRow (false, true)) = "1111" ∧
    word (codeRow (true, false)) = "0101" ∧ word (codeRow (true, true)) = "1010" := by
  decide

#print axioms path_valid
#print axioms prefix_eq
#print axioms return_length_eq
#print axioms rational_prefix_eq
#print axioms rational_periodic
#print axioms first_difference
#print axioms row_eq
#print axioms order_injective
#print axioms interval
#print axioms codeRow_iff
#print axioms codeRow_eq
#print axioms column_eq
#print axioms encoder_support
#print axioms column_support
#print axioms Puncture.recoverable
#print axioms Puncture.distance_eq
#print axioms displayed_data
#print axioms omission_control
#print axioms search_eq
#print axioms chart_site
#print axioms chart_budget
#print axioms two_row_pairs

private def navy := "#0b1d31"
private def ice := "#c4d7e5"
private def mint := "#85e4d5"
private def ink := "#193045"
private def slate := "#476075"
private def rule := "#c8d8e2"
private def teal := "#006d63"
private def amber := "#ffd09a"

private def text (x y : ℤ) (body color : String) (size : ℕ)
    (weight : ℕ := 400) (anchor : String := "start") (attrs : String := "") : String :=
  s!"<text x='{x}' y='{y}' fill='{color}' font-size='{size}' font-weight='{weight}' " ++
    s!"text-anchor='{anchor}' {attrs}>{body}</text>\n"

private def mid (x y : ℤ) (body color : String) (size : ℕ) (weight : ℕ := 400) : String :=
  text x y body color size weight "middle"

private def line (d stroke : String) (width : ℕ := 1) : String :=
  s!"<path d='{d}' fill='none' stroke='{stroke}' stroke-width='{width}'/>\n"

private def rect (x y : ℤ) (w h r : ℕ) (fill : String) (stroke : String := "none") : String :=
  s!"<rect x='{x}' y='{y}' width='{w}' height='{h}' rx='{r}' fill='{fill}' stroke='{stroke}'/>\n"

private def circle (x y : ℤ) (r : ℕ) (fill : String) (stroke : String := "none") : String :=
  s!"<circle cx='{x}' cy='{y}' r='{r}' fill='{fill}' stroke='{stroke}'/>\n"

private def originalX (j : Fin 4) : ℤ := 304 + 84 * j.val

private def timeline (k : Fin 16) : String :=
  let x : ℤ := 48 + 42 * k.val
  let b := returnBits k
  rect x 203 37 44 6 (if b then mint else "#142e48") (if b then mint else "#395770") ++
    mid (x + 18) 231 (bit b) (if b then navy else ice) 20 700 ++
    mid (x + 18) 271 (toString k.val) ice 15

private def darkRow (i : Fin 8) : String :=
  let y : ℤ := 391 + 45 * i.val
  let selected := i.val % 2 == 0
  (if selected then rect 48 (y - 26) 660 39 5 "#172f47" else "") ++
    text 67 y (toString i.val) (if selected then "white" else ice) 20 700 ++
    text 152 y (toString (start i)) ice 20 ++
    String.join ((List.finRange 4).map fun j ↦
      let b := row i j
      let x := originalX j
      rect (x - 15) (y - 21) 30 28 5 (if b then "#1d535b" else "none") ++
        mid x y (bit b) (if b then mint else ice) 19 700) ++
    (if selected then circle 647 (y - 7) 4 amber else "")

private def returns : String :=
  text 48 61 "FIVEFOLD RETURN PATH" mint 18 700 ++
    text 48 110 "One path, eight sampled rows" "white" 40 700 ++
    text 48 147 "Phase zero · 16 successive returns" ice 24 ++
    text 48 187 "Return length 5 gives 0. Return length 6 gives 1." ice 19 ++
    String.join ((List.finRange 16).map timeline) ++
    line "M48 302H708" "#395770" ++
    text 62 345 "Row" ice 17 700 ++ text 150 345 "Start" ice 17 700 ++
    String.join ((List.finRange 4).map fun j ↦
      mid (originalX j) 345 s!"+{Puncture.taps j}" mint 18 700) ++
    mid 647 345 "Code" amber 17 700 ++
    String.join ((List.finRange 8).map darkRow) ++
    line "M48 753H708" "#395770" ++
    text 48 792 "The four taps are offsets from each start." ice 22 ++
    text 48 831 "The 8/13 control gives the same 16 bits." ice 22 ++
    text 48 867 "First split at index 33 · golden 1, rational 0" mint 20 700

private def chartX (i : Fin 8) : ℤ := 1020 + 67 * i.val

private def site (j : Fin 4) : String := !["A", "B", "C", "D"] j

private def chartLine (j : Fin 4) : String :=
  let y : ℤ := 256 + 43 * j.val
  let x := chartX 0
  let tap := Puncture.taps (order j)
  text 808 y (site j) teal 21 700 ++
    text 860 y s!"Tap +{tap}" slate 18 ++
    rect (x - 30) (y - 25) 529 35 6 "#eff4f6" ++
    rect (x - 30 + 67 * (j.val + 1)) (y - 25) 261 35 6 "#006d63" ++
    String.join ((List.finRange 8).map fun i ↦
      let b := row i (order j)
      mid (chartX i) y (bit b) (if b then "white" else slate) 19 (if b then 700 else 400))

private def Search.bounds : Search → ℤ × ℤ
  | .leaf i => (chartX i, chartX i)
  | .node _ _ l r => (l.bounds.1, r.bounds.2)

private def Search.x (t : Search) : ℤ := (t.bounds.1 + t.bounds.2) / 2

private def edge (x y x' y' : ℤ) (b : Bool) : String :=
  let midX := (x + x') / 2
  let midY := (y + y') / 2
  line s!"M{x} {y}L{x'} {y'}" "#9cb4c1" 2 ++
    circle midX midY 8 "white" ++
    mid midX (midY + 5) (bit b) slate 14 700

private def Search.draw (y : ℤ) (t : Search) : String :=
  let x := t.x
  match t with
  | .leaf i => mid x (y + 6) (toString i.val) ink 18 700
  | .node j b l r =>
    let y' := y + 50
    edge x (y + 14) l.x (y' - 14) b ++ edge x (y + 14) r.x (y' - 14) (!b) ++
      l.draw y' ++ r.draw y' ++ circle x y 16 "#e1f2ef" "#b2d6d0" ++
      mid x (y + 6) (site j) teal 16 700

private def codePair (b : Bool) (x : ℤ) : String :=
  let a := word (codeRow (b, false))
  let z := word (codeRow (b, true))
  rect x 801 356 43 6 "#f0f5f7" ++
    text (x + 13) 829 s!"|{bit b}⟩ ↦ (|{a}⟩ + |{z}⟩) / √2" ink 19 700

private def chart : String :=
  text 808 61 "REGISTERED CHART" teal 18 700 ++
    text 808 110 "Four sites, three reads" ink 40 700 ++
    text 808 147 "Reorder the taps. Each site hits one block of four rows." slate 23 ++
    line "M808 174H1552" rule ++
    text 808 208 "Site" slate 17 700 ++
    text 860 208 "Offset" slate 17 700 ++
    String.join ((List.finRange 8).map fun i ↦ mid (chartX i) 208 (toString i.val) ink 18 700) ++
    String.join ((List.finRange 4).map chartLine) ++
    text 808 444 "Site j hits rows j + 1 through j + 4, with A = 0 through D = 3." slate 20 ++
    line "M808 468H1552" rule ++
    text 808 508 "Adaptive readout" ink 24 700 ++
    text 808 538 "Start at D." slate 20 ++
    text 808 563 "Follow each bit." slate 20 ++
    text 808 588 "Read off the row." slate 20 ++
    search.draw 511 ++
    line "M808 699H1552" rule ++
    text 808 740 "Distance-two qubit" ink 26 700 ++
    text 808 774 "Prepare the marked rows coherently with the amplitudes below." slate 21 ++
    codePair false 808 ++ codePair true 1180 ++
    text 808 877 "Any one known site loss is correctable on the three survivors." slate 21

private def svg : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' width='1600' height='920' viewBox='0 0 1600 920' " ++
  "font-family='Helvetica,Arial,sans-serif' role='img' aria-labelledby='title desc'>\n" ++
  "<title id='title'>Eight sampled return rows and four interval tests</title>\n" ++
  "<desc id='desc'>The phase-zero fivefold path provides sixteen return bits. Four fixed " ++
  "taps at eight starts produce an eight-row table, with the four encoder rows highlighted. " ++
  "Reordering the taps gives four consecutive blocks in the registered chart. A three-read " ++
  "decision tree identifies the row. Coherent preparation combines rows zero and four for " ++
  "logical zero, and rows two and six for logical one.</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6.2 Sol -->\n" ++
  rect 0 0 1600 920 0 "white" ++ rect 0 0 760 920 0 navy ++ returns ++ chart ++ "</svg>\n"

def render (check : Bool) : IO Unit := do
  let file := "notes/figures/tiling/sample-table.svg"
  if check then
    unless (← IO.FS.readBinFile file) == svg.toUTF8 do
      throw (IO.userError s!"{file} differs from its replay")
    IO.println s!"Verified {file}"
  else
    IO.FS.writeFile file svg

end SamplePlate

def main : List String → IO Unit
  | ["--plate"] => SamplePlate.render false
  | ["--check"] => SamplePlate.render true
  | _ => throw (IO.userError "Use SamplePlate.lean --plate or --check")

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Tiling
import TDCSG.Supercritical.FiveExact

/-!
# Offset witnesses and known erasures for the nine-qubit code

Run with `--plate` to write the paired SVG or `--check` to compare it byte for byte.
-/

open TDCSG TDCSG.Supercritical TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls TDCSG.Walls.StarModel TDCSG.Walls.OrbitRow
open TDCSG.Tiling TDCSG.Tiling.TripleCode TDCSG.Physics.Code TDCSG.Tiling.Distance
open Metric

namespace OneChartPlate

-- The drawing and the strict tests use coordinates in quarter units.
def ideal : Fin 3 → ℤ × ℤ
  | 0 => (-16, 0)
  | 1 => (0, 8)
  | 2 => (0, -8)

def offset : Bool → Bool → Bool → ℤ × ℤ
  | false, false, false => (15, 0)
  | false, false, true => (4, -8)
  | false, true, false => (4, 8)
  | false, true, true => (4, 0)
  | true, false, false => (-15, 0)
  | true, false, true => (-10, -6)
  | true, true, false => (-10, 6)
  | true, true, true => (-4, 0)

private noncomputable def physical (z : ℤ × ℤ) : ℂ := ⟨(z.1 : ℝ) / 4, (z.2 : ℝ) / 4⟩

def strictRow (p : Fin 3 → Bool) : Prop :=
  let x := physical (offset (p 0) (p 1) (p 2))
  (-x) ∈ openUnion 3 ∧ (∀ k,
    (p k = true → physical (ideal k) - x ∈ openUnion 3) ∧
    (p k = false → physical (ideal k) - x ∉ closedUnion 3))

def four : Finset Site := {(0, 0), (0, 1), (1, 0), (1, 1)}
def block : Finset Site := {(0, 0), (0, 1), (0, 2)}
def transversal : Finset Site := {(0, 0), (1, 0), (2, 0)}

abbrev untouched (s : Finset Site) : Prop := ∃ k : Fin 3, ∀ l : Fin 3, (k, l) ∉ s
abbrev survivor (s : Finset Site) : Prop := ∀ k : Fin 3, ∃ l : Fin 3, (k, l) ∉ s

/-- The eight plotted witnesses give strict occupation and seed tests at radius three. -/
theorem strict_offsets (p : Fin 3 → Bool) : strictRow p := by
  have hr : (0 : ℝ) ≤ 3 := by norm_num
  simp only [strictRow, Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    IsEmpty.forall_iff, and_true]
  cases hp₀ : p 0 <;> cases hp₁ : p 1 <;> cases hp₂ : p 2 <;>
    norm_num [hp₀, hp₁, hp₂, ideal, offset, physical, openUnion, closedUnion, diskUnion,
      leftDisk, rightDisk, mem_ball, mem_closedBall, dist_eq_norm, leftCenter, rightCenter,
      ← sq_lt_sq₀ (norm_nonneg _) hr, ← sq_le_sq₀ (norm_nonneg _) hr, Complex.sq_norm,
      Complex.normSq_apply]

/-- The boundary offset (4, 0) passes the closed seed test and fails the strict one. -/
theorem boundary_offset : -(4 : ℂ) ∈ closedUnion 3 ∧ -(4 : ℂ) ∉ openUnion 3 := by
  have hr : (0 : ℝ) ≤ 3 := by norm_num
  norm_num [openUnion, closedUnion, diskUnion, leftDisk, rightDisk, mem_ball, mem_closedBall,
    dist_eq_norm, leftCenter, rightCenter, ← sq_lt_sq₀ (norm_nonneg _) hr,
    ← sq_le_sq₀ (norm_nonneg _) hr, Complex.sq_norm, Complex.normSq_apply]

/-- Radius three is above the fivefold necklace threshold. -/
theorem radius_three : necklaceRadius 5 ≤ 3 := by
  rw [necklaceRadius_five]
  have h₁ : (2 : ℝ) < √5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h₂ : √(4 - √5) ≤ (3 : ℝ) / 2 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  linarith

/-- One list of nine distinct internal addresses admits all eight registered rows. -/
theorem registered_rows :
    ∃ a : Site → Label, (∀ j, weight (a j) = 0) ∧ Function.Injective (internal ∘ a) ∧
      ∀ p : Fin 3 → Bool, RelativelyDense {v : ℂ | ∃ b, OneChart.Registered 3 b ∧
        v = internal b ∧ ∀ j, internal (a j) - v ∈ sample 0 0 3 ↔ p j.1 = true} :=
  OneChart.repeated radius_three 3

/-- Repeating each bit three times gives exactly the support of the encoder. -/
theorem code_support (y : Site → Bool) :
    (∃ i, column i y ≠ 0) ↔ ∃ p : Fin 3 → Bool, ∀ j, y j = p j.1 :=
  support_iff y

theorem erasure_criterion (s : Finset Site) :
    Recoverable column s ↔ untouched s ∧ survivor s :=
  TripleCode.recoverable_iff s

/-- The two three-site failures isolate the two separate requirements. -/
theorem erasure_controls :
    untouched block ∧ ¬ survivor block ∧ ¬ untouched transversal ∧ survivor transversal := by
  decide +kernel

theorem erasure_examples :
    Recoverable column four ∧ ¬ Recoverable column block ∧ ¬ Recoverable column transversal := by
  exact ⟨(erasure_criterion four).mpr (by decide),
    fun h ↦ erasure_controls.2.1 ((erasure_criterion block).mp h).2,
    fun h ↦ erasure_controls.2.2.1 ((erasure_criterion transversal).mp h).1⟩

private def recoverableSets : Finset (Finset Site) :=
  Finset.univ.filter fun s ↦ untouched s ∧ survivor s

private def erasureCounts : List ℕ :=
  (List.range 10).map fun n ↦ (recoverableSets.filter fun s ↦ s.card = n).card

theorem enumerate_erasures :
    (∀ s, s ∈ recoverableSets ↔ Recoverable column s) ∧
      erasureCounts = [1, 9, 36, 54, 27, 0, 0, 0, 0, 0] := by
  exact ⟨fun s ↦ by simp [recoverableSets, erasure_criterion], by decide +kernel⟩

#print axioms strict_offsets
#print axioms boundary_offset
#print axioms radius_three
#print axioms registered_rows
#print axioms code_support
#print axioms erasure_criterion
#print axioms erasure_controls
#print axioms erasure_examples
#print axioms enumerate_erasures

private def triples : List (Bool × Bool × Bool) :=
  [false, true].flatMap fun a ↦ [false, true].flatMap fun b ↦
    [false, true].map fun c ↦ (a, b, c)

theorem plotted_rows :
    triples.length = 8 ∧ triples.Nodup ∧ ∀ p : Fin 3 → Bool, (p 0, p 1, p 2) ∈ triples := by
  decide +kernel

theorem recoverable_total : erasureCounts.sum = 127 := by
  decide +kernel

#print axioms plotted_rows
#print axioms recoverable_total

private def navy := "#0b1d31"
private def ice := "#c4d7e5"
private def mint := "#85e4d5"
private def ink := "#193045"
private def slate := "#476075"
private def rule := "#c8d8e2"
private def teal := "#006d63"
private def red := "#9e3f2c"

private def text (x y : ℤ) (body color : String) (size : ℕ)
    (weight : ℕ := 400) (anchor : String := "start") : String :=
  s!"<text x='{x}' y='{y}' fill='{color}' font-size='{size}' font-weight='{weight}' " ++
    s!"text-anchor='{anchor}'>{body}</text>\n"

private def mid (x y : ℤ) (body color : String) (size : ℕ) (weight : ℕ := 400) : String :=
  text x y body color size weight "middle"

private def path (d stroke : String) (width : ℕ := 1) (attrs : String := "") : String :=
  s!"<path d='{d}' fill='none' stroke='{stroke}' stroke-width='{width}' {attrs}/>\n"

private def dot (x y : ℤ) (r : ℕ) (fill stroke : String) (width : ℕ := 2) : String :=
  s!"<circle cx='{x}' cy='{y}' r='{r}' fill='{fill}' stroke='{stroke}' stroke-width='{width}'/>\n"

private def className : Fin 3 → String
  | 0 => "A"
  | 1 => "B"
  | 2 => "C"

private def classColor : Fin 3 → String
  | 0 => "#ffc882"
  | 1 => "#81c8ff"
  | 2 => "#d3adff"

private def classDash : Fin 3 → String
  | 0 => "10 7"
  | 1 => "3 6"
  | 2 => "12 5 3 5"

private def plot (z : ℤ × ℤ) : ℤ × ℤ := (510 + 13 * z.1, 432 - 13 * z.2)

-- The union of the two radius-156 circles centred at (-52, 0) and (52, 0).
-- Their intersections have vertical coordinates ±52√8, rounded for SVG output.
private def window (z : ℤ × ℤ) (color fill attrs : String) : String :=
  let (x, y) := plot z
  s!"<path transform='translate({x} {y})' d='M0 -147.07821 " ++
    "A156 156 0 1 0 0 147.07821 A156 156 0 1 0 0 -147.07821 Z' " ++
    s!"stroke='{color}' stroke-width='2' fill='{fill}' {attrs}/>\n"

private def bit (b : Bool) : String := if b then "1" else "0"

private def labelOffset : Bool → Bool → Bool → ℤ × ℤ
  | false, false, false => (0, -15)
  | false, false, true => (21, 26)
  | false, true, false => (21, -14)
  | false, true, true => (13, 25)
  | true, false, false => (-8, -14)
  | true, false, true => (-32, 24)
  | true, true, false => (-32, -13)
  | true, true, true => (0, -15)

private def witness (triple : Bool × Bool × Bool) : String :=
  let (a, b, c) := triple
  let (x, y) := plot (offset a b c)
  let (dx, dy) := labelOffset a b c
  dot x y 7 "white" navy 3 ++
    s!"<g style='paint-order:stroke' stroke='{navy}' stroke-width='5' stroke-linejoin='round'>" ++
    mid (x + dx) (y + dy) (bit a ++ bit b ++ bit c) "white" 21 700 ++ "</g>\n"

private def windowKey (k : Fin 3) : String :=
  let x : ℤ := 48 + 224 * k.val
  path s!"M{x} 788h40" (classColor k) 3 s!"stroke-dasharray='{classDash k}'" ++
    text (x + 52) 795 s!"Bit {className k} = 1" ice 21 600

private def geometry : String :=
  text 48 59 "PHYSICAL OFFSET PLANE" mint 18 700 ++
  text 48 105 "Eight rows, one chart" "white" 40 700 ++
  text 48 145 "Ideal offset witnesses at radius 3" ice 23 ++
  window (0, 0) mint "#103b46" "" ++
  path "M74 432H735 M510 166V701" "#49677d" 1 "stroke-dasharray='4 7'" ++
  text 735 447 "Re" ice 16 400 "middle" ++ text 520 165 "Im" ice 16 ++
  String.join ((List.finRange 3).map fun k ↦
    window (ideal k) (classColor k) "none" s!"stroke-dasharray='{classDash k}'") ++
  String.join (triples.map witness) ++
  path "M48 718H712" "#395770" ++
  "<rect x='48' y='742' width='40' height='19' rx='4' fill='#103b46' stroke='#85e4d5'/>\n" ++
  text 100 758 "Strictly eligible seed offsets" ice 21 600 ++
  String.join ((List.finRange 3).map windowKey) ++
  text 48 840 "Each boundary is the disk union shifted by one ideal site." ice 20 ++
  text 48 871 "Membership in the three unions gives the bits A, B, C." ice 20

private def lossMark (x y : ℤ) (lost : Bool) : String :=
  if lost then
    dot x y 12 "#faede7" "#d5a89a" ++
      path s!"M{x - 4} {y - 4}l8 8m0 -8l-8 8" red 2 "stroke-linecap='round'"
  else dot x y 12 "#d9eee9" teal

private def classX (k : Fin 3) : ℤ := 866 + 113 * k.val

private def lossRow (s : Finset Site) (y : ℤ) (label reason color : String) : String :=
  String.join ((List.finRange 3).map fun k ↦
    String.join ((List.finRange 3).map fun l ↦
      lossMark (classX k + 29 * ((l.val : ℤ) - 1)) y (decide ((k, l) ∈ s)))) ++
  text 1165 (y - 3) label color 23 700 ++
  text 1165 (y + 27) reason slate 20

private def histogram : String :=
  String.join (erasureCounts.zipIdx.map fun (count, n) ↦
    let x : ℤ := 831 + 73 * n
    let height : ℤ := (count : ℤ) * 2
    let bar := if count == 0 then "" else
      s!"<rect x='{x - 16}' y='{821 - height}' width='32' height='{height}' rx='3' fill='{teal}'/>\n"
    bar ++ mid x (812 - height) (toString count) ink 19 700 ++
      mid x 849 (toString n) slate 19)

private def erasures : String :=
  text 808 59 "NINE-QUBIT REGISTER" teal 18 700 ++
  text 808 105 "Which erasures can be corrected?" ink 37 700 ++
  text 808 146 "An erasure is correctable exactly when an entire class is untouched" slate 21 ++
  text 808 176 "and at least one copy survives in every class." slate 21 ++
  path "M808 201H1552" rule ++
  String.join ((List.finRange 3).map fun k ↦
    mid (classX k) 240 s!"Class {className k}" slate 20 700) ++
  lossMark 1180 232 false ++ text 1200 239 "survives" slate 19 ++
  lossMark 1334 232 true ++ text 1354 239 "erased" slate 19 ++
  lossRow four 307 "Four losses can work" "Class C untouched. All classes survive." teal ++
  path "M808 352H1552" rule ++
  lossRow block 402 "Full class fails" "No survivor in class A." red ++
  path "M808 447H1552" rule ++
  lossRow transversal 497 "One per class fails" "Every class has a loss." red ++
  path "M808 542H1552" rule ++
  text 808 597 s!"{erasureCounts.sum} of {2 ^ Fintype.card Site} erasures are correctable" ink 27 700 ++
  text 808 636 "Correctable sets by number of lost sites" slate 21 ++
  path "M809 822H1521" rule ++ histogram

private def svg : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' width='1600' height='908' viewBox='0 0 1600 908' " ++
  "font-family='Helvetica,Arial,sans-serif' role='img' aria-labelledby='title desc'>\n" ++
  "<title id='title'>Eight ideal offsets and the erasures of the nine-qubit code</title>\n" ++
  "<desc id='desc'>At radius three, eight marked offsets are strictly inside the seed window " ++
  "and produce all eight ways to hit or miss three shifted disk unions. " ++
  "They are ideal witnesses in physical coordinates. The nine-qubit register uses three " ++
  "copies of each bit. Recovery requires an untouched class and a survivor in every class. " ++
  "Four losses across two classes can work. A complete class and one loss per class both fail. " ++
  "Of 512 erasures, 127 are correctable.</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6.2 Sol -->\n" ++
  "<rect width='1600' height='908' fill='white'/>\n" ++
  s!"<rect width='760' height='908' fill='{navy}'/>\n" ++ geometry ++ erasures ++ "</svg>\n"

def render (check : Bool) : IO Unit := do
  let file := "notes/figures/tiling/one-chart.svg"
  if check then
    unless (← IO.FS.readBinFile file) == svg.toUTF8 do
      throw (IO.userError s!"{file} differs from its replay")
    IO.println s!"Verified {file}"
  else
    IO.FS.writeFile file svg
  IO.println s!"Correctable erasures by size: {erasureCounts}"

end OneChartPlate

def main : List String → IO Unit
  | ["--plate"] => OneChartPlate.render false
  | ["--check"] => OneChartPlate.render true
  | _ => throw (IO.userError "Use OneChartPlate.lean --plate or --check")

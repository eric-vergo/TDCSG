/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Tiling.PatternCapacity
import TDCSG.Tiling.StarCapacity
import TDCSG.Tiling.StarTable
import TDCSG.Tensor.FiniteSwitchPlate

/-! # Two switch tables on one finite fivefold orbit -/

open TDCSG TDCSG.Five.Cyc TDCSG.Tiling TDCSG.Tiling.Distance TDCSG.Physics.Code
open TDCSG.CriticalRadius TDCSG.CriticalRadius.Sturmian
open TDCSG.Tensor (proj)
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis

namespace SwitchPlate

/-- The two occurrences of copy `j` are at positions `j` and `j + 4`. -/
def standardOrder : Fin 4 × Bool ≃ Fin 8 where
  toFun p := ⟨p.1.val + (if p.2 then 4 else 0), by split <;> omega⟩
  invFun i := if h : i.val < 4 then (⟨i.val, h⟩, false) else (⟨i.val - 4, by omega⟩, true)
  left_inv := by
    rintro ⟨i, b⟩
    cases b <;> simp [i.isLt]
  right_inv := by
    intro i
    apply Fin.ext
    dsimp only
    split
    · simp
    · simp
      omega

private abbrev starOrder := StarTable.order 3
private abbrev initial : Word 4 := fun _ ↦ false

/-- The standard traversal produces the public common-table rows in their given order. -/
theorem standard_rows (i : Fin 8) :
    walk standardOrder initial i.val = PatternSynthesis.row (m := 4) i := by
  funext j
  exact (by decide : ∀ (i : Fin 8) j, walk standardOrder initial i.val j =
    PatternSynthesis.row (m := 4) i j) i j

/-- Both readings visit eight distinct words. -/
theorem distinct_rows :
    Function.Injective (fun i : Fin 8 ↦ walk standardOrder initial i.val) ∧
    Function.Injective (fun i : Fin 8 ↦ walk starOrder initial i.val) :=
  ⟨fun i j h ↦ PatternSynthesis.row_injective 4
    ((standard_rows i).symm.trans (h.trans (standard_rows j))), StarTable.row_injective 3⟩

private theorem range_antipodal (e : Fin 4 × Bool ≃ Fin 8) (p : Fin 8 → ℂ) :
    Set.range (antipodal e initial p) = Set.range p ∪ Set.range (-p) := by
  ext z
  constructor
  · rintro ⟨⟨j, a, c⟩, rfl⟩
    cases c
    · left
      exact ⟨e (j, a), by simp [antipodal]⟩
    · right
      exact ⟨e (j, a), by simp [antipodal]⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> obtain ⟨⟨j, a⟩, rfl⟩ := e.surjective i
    · exact ⟨(j, a, false), by simp [antipodal]⟩
    · exact ⟨(j, a, true), by simp [antipodal]⟩

/-- The two labelings use exactly the same set of physical points. -/
theorem same_sites (p : Fin 8 → ℂ) :
    Set.range (antipodal standardOrder initial p) = Set.range (antipodal starOrder initial p) := by
  rw [range_antipodal, range_antipodal]

private def flags (e : Fin 4 × Bool ≃ Fin 8) (k : ℕ) : Word 4 :=
  fun j ↦ decide ((e (j, false)).val < k)

private theorem selected_site :
    ∀ a c b d : Bool, c = ((a && (b ^^ d)) ^^ b) ↔
      (c = false ↔ (if a then d else b) = false) := by decide

private theorem projection_cut (e : Fin 4 × Bool ≃ Fin 8) (p : Fin 8 → ℂ) (θ : ℝ) (k : ℕ)
    (h : ∀ i, (i.val < k → proj θ (p i) < 0) ∧ (k ≤ i.val → 0 < proj θ (p i))) :
    StrictCut (antipodal e initial p) θ 0 (walk e initial k) (flags e k) := by
  rintro ⟨j, a, c⟩
  have hs : (if a then decide ((e (j, true)).val < k)
      else decide ((e (j, false)).val < k)) = false ↔ k ≤ (e (j, a)).val := by
    cases a <;> simp
  have hp : (e (j, a)).val < k ↔ ¬ k ≤ (e (j, a)).val := by omega
  have hn (z : ℂ) : proj θ (-z) = -proj θ z := by simp [proj]; ring
  simp only [mem_oriented, walk, flags, Bool.false_xor, selected_site, hs, antipodal, Bool.and_false]
  cases c
  · simpa only [ite_true, iff_true_left, hp, not_not] using And.symm (h (e (j, a)))
  · simpa only [Bool.true_eq_false, ite_false, false_iff, hp, hn, neg_pos, neg_lt_zero,
      not_not] using h (e (j, a))

/-- The standard support encodes a logical qubit with every singleton loss known. -/
theorem standard_capacity :
    IsGreatest {k : ℕ | 0 < k ∧ ∃ V : Fin k → (Fin 4 → Bool) → ℂ,
      IsCode V ∧ PatternCapacity.Supported V ∧ ∀ t, Recoverable V {t}} 2 :=
  PatternCapacity.capacity (m := 4) (by decide)

/-- The star support has logical dimension one with every singleton loss known. -/
theorem star_capacity :
    IsGreatest {k : ℕ | 0 < k ∧ StarCapacity.Achievable 3 k} 1 :=
  StarCapacity.capacity 3

private def phaseResidue : Fin 8 → ℕ := ![1, 8, 6, 4, 2, 0, 7, 5]

/-- The starts printed beside the standard table realize it at slope `4 / 9`. -/
theorem standard_mechanical (i : Fin 8) (j : Fin 4) :
    bit (4 / 9) 0 (phaseResidue i + 2 * j.val) = PatternSynthesis.row i j := by
  let w := bit (PatternSynthesis.slope 4) 0
  have hw : Function.Periodic w 9 := PatternSynthesis.periodic 4
  have he : (phaseResidue i + 2 * j.val) % 9 =
      (PatternSynthesis.start (m := 4) i + j.val * 2) % 9 :=
    (by decide : ∀ (i : Fin 8) (j : Fin 4), (phaseResidue i + 2 * j.val) % 9 =
      (PatternSynthesis.start (m := 4) i + j.val * 2) % 9) i j
  rw [← show PatternSynthesis.slope 4 = 4 / 9 by norm_num [PatternSynthesis.slope]]
  change w (phaseResidue i + 2 * j.val) = _
  rw [← hw.map_mod_nat (phaseResidue i + 2 * j.val), he, hw.map_mod_nat]
  exact PatternSynthesis.periodic_table (m := 4) (by decide) i j

/-- The star obstruction allows arbitrary fixed taps, site polarities and slopes,
with the phase chosen separately for each row. -/
theorem star_not_mechanical :
    ¬ ∃ (a : ℝ) (tap : Fin 4 → ℕ) (mask : Word 4),
      ∀ i, ∃ x, ∀ j, bit a x (tap j) = (mask j ^^ StarTable.row 3 i j) := by
  rw [StarTable.mechanical_iff 3]
  decide

/-- Every ordered pair among the first three columns contains `10` and lacks `01`. -/
theorem star_projections :
    ∀ j k : Fin 3, j < k →
      (∃ i, StarTable.row 3 i j.castSucc = true ∧ StarTable.row 3 i k.castSucc = false) ∧
      ¬ ∃ i, StarTable.row 3 i j.castSucc = false ∧ StarTable.row 3 i k.castSucc = true := by
  decide

private def slots : List (Fin 8) := List.finRange 8
private def copies : List (Fin 4) := List.finRange 4

private def bits (w : Word 4) : String :=
  String.join (copies.map fun j ↦ if w j then "1" else "0")

private def words (e : Fin 4 × Bool ≃ Fin 8) : List String :=
  slots.map fun i ↦ bits (walk e initial i.val)

private def switches (e : Fin 4 × Bool ≃ Fin 8) : String :=
  String.join (slots.map fun i ↦ toString (e.symm i).1.val)

private def pairs (e : Fin 4 × Bool ≃ Fin 8) : List (ℕ × ℕ) :=
  copies.map fun j ↦ ((e (j, false)).val, (e (j, true)).val)

/-- The exact displayed words, flip positions and pair assignments. -/
theorem displayed_tables :
    words standardOrder = ["0000", "1000", "1100", "1110", "1111", "0111", "0011", "0001"] ∧
    words starOrder = ["0000", "1000", "1100", "1110", "1111", "1101", "1001", "0001"] ∧
    switches standardOrder = "01230123" ∧ switches starOrder = "01232103" ∧
    pairs standardOrder = [(0, 4), (1, 5), (2, 6), (3, 7)] ∧
    pairs starOrder = [(0, 6), (1, 5), (2, 4), (3, 7)] := by
  decide

private def encoder (i : Fin 2) : String :=
  s!"({bits (PatternCapacity.word 4 i false)} + {bits (PatternCapacity.word 4 i true)}) / √2"

/-- The four displayed basis words each have amplitude `1 / √2` in the indicated codeword. -/
theorem displayed_encoder :
    encoder 0 = "(0000 + 1111) / √2" ∧ encoder 1 = "(1100 + 0011) / √2" ∧
    ∀ (i : Fin 2) (b : Bool),
      PatternCapacity.column 4 i (PatternCapacity.word 4 i b) = uniform Bool := by
  exact ⟨by decide, by decide, fun i b ↦ by simp [PatternCapacity.column_word]⟩

open FiniteSwitch (model zero radius p)

private def swapDisk : Letter → Letter
  | .a => .b
  | .aInv => .bInv
  | .b => .a
  | .bInv => .aInv

private def route (i : Fin 8) (right : Bool) : List Letter :=
  if right then FiniteSwitch.word i else (FiniteSwitch.word i).map swapDisk

/-- Every route drawn on either side consists of legal closed-disk turns. -/
theorem paths_valid (i : Fin 8) (right : Bool) : model.valid (route i right) zero zero = true := by
  fin_cases i <;> cases right <;> decide

private theorem valid_take {M : Model} {w : List Letter} {u v : Five.Cyc}
    (h : M.valid w u v = true) (n : ℕ) :
    M.valid (w.take n) u v = true := by
  induction w generalizing n u v with
  | nil => simp [Model.valid]
  | cons l w ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [Model.valid, List.take_succ_cons, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih h.2 n⟩

private def vertex (i : Fin 8) (right : Bool) (n : ℕ) : Five.Cyc :=
  model.run ((route i right).take n) zero

/-- Each drawn vertex is the exact endpoint of an executed route prefix. -/
theorem vertex_replay (i : Fin 8) (right : Bool) (n : ℕ) :
    applyWord 5 radius ((route i right).take n) 0 = (vertex i right n).embed :=
  FiniteSwitch.endpoint (valid_take (paths_valid i right) n)

/-- The displayed route endpoints are the public eight representatives and their opposites. -/
theorem endpoint_replay (i : Fin 8) (right : Bool) :
    (model.run (route i right) zero).embed = if right then p i else -p i := by
  cases right
  · have h : ∀ i, model.run (route i false) zero = (-1 : ℤ) • model.run (route i true) zero := by
      decide
    rw [h, Five.Cyc.embed_smul]
    simp [route, p, FiniteSwitch.tenSites, FiniteSwitch.word]
  · rfl

/-- The selected sites lie in one finite zero orbit and support both exact stable menus. -/
theorem finite_orbit_menus :
    (orbit 5 5 radius radius 0).Finite ∧
    (∀ x, antipodal standardOrder initial p x ∈ orbit 5 5 radius radius 0) ∧
    StableTable (antipodal standardOrder initial p) (PatternSynthesis.row (m := 4)) ∧
    StableTable (antipodal starOrder initial p) (StarTable.row 3) := by
  obtain ⟨ho, hs⟩ := FiniteSwitch.four standardOrder initial
  exact ⟨FiniteSwitch.finite, ho, (funext standard_rows) ▸ hs,
    (FiniteSwitch.four starOrder initial).2⟩

private noncomputable def slope (i : Fin 8) : ℝ := (p i).im / (p i).re

/-- The separator lies halfway between the slopes of representatives 4 and 5. -/
noncomputable def separatorSlope : ℝ := (slope 4 + slope 5) / 2

private noncomputable def separatorAngle : ℝ := Real.pi / 2 - Real.arctan (-separatorSlope)

/-- The right-hand representative is above the drawn separator exactly from index 5 onward. -/
theorem separator_signs (i : Fin 8) :
    (i.val < 5 → proj separatorAngle (p i) < 0) ∧
    (5 ≤ i.val → 0 < proj separatorAngle (p i)) := by
  have h45 : slope 4 < slope 5 := FiniteSwitch.slopes (by decide : (4 : Fin 8) < 5)
  have h4 : slope 4 < separatorSlope := by unfold separatorSlope; linarith
  have h5 : separatorSlope < slope 5 := by unfold separatorSlope; linarith
  have he : proj separatorAngle (p i) =
      ((p i).im - separatorSlope * (p i).re) / Real.sqrt (1 + (-separatorSlope) ^ 2) := by
    rw [separatorAngle, proj, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      Real.sin_arctan, Real.cos_arctan]
    ring
  have hd : 0 < Real.sqrt (1 + (-separatorSlope) ^ 2) := by positivity
  rw [he, div_lt_iff₀ hd, lt_div_iff₀ hd]
  constructor
  · intro hi
    have hi' : i ≤ (4 : Fin 8) := by change i.val ≤ 4; omega
    have hs : slope i < separatorSlope := (FiniteSwitch.slopes.monotone hi').trans_lt h4
    linarith [(div_lt_iff₀ (FiniteSwitch.right i)).mp hs]
  · intro hi
    have hi' : (5 : Fin 8) ≤ i := hi
    have hs : separatorSlope < slope i := h5.trans_le (FiniteSwitch.slopes.monotone hi')
    linarith [(lt_div_iff₀ (FiniteSwitch.right i)).mp hs]

/-- The same displayed line strictly realizes slot five with both labelings. -/
theorem displayed_separator :
    StrictCut (antipodal standardOrder initial p) separatorAngle 0
      (PatternSynthesis.row (m := 4) 5) (flags standardOrder 5) ∧
    StrictCut (antipodal starOrder initial p) separatorAngle 0
      (StarTable.row 3 5) (flags starOrder 5) :=
  ⟨standard_rows 5 ▸ projection_cut standardOrder p separatorAngle 5 separator_signs,
    projection_cut starOrder p separatorAngle 5 separator_signs⟩

#print axioms paths_valid
#print axioms vertex_replay
#print axioms endpoint_replay
#print axioms finite_orbit_menus
#print axioms displayed_separator

#print axioms standard_rows
#print axioms distinct_rows
#print axioms same_sites
#print axioms separator_signs
#print axioms standard_capacity
#print axioms star_capacity
#print axioms standard_mechanical
#print axioms star_not_mechanical
#print axioms star_projections
#print axioms displayed_tables
#print axioms displayed_encoder

private def navy := "#0c1d30"
private def mist := "#b8cbdb"
private def mint := "#86e7d5"
private def gold := "#ffd392"
private def ink := "#172d42"
private def slate := "#475d72"
private def teal := "#00655a"
private def plum := "#6d3762"
private def rule := "#d6e0e8"

private def label (x y : Int) (value color : String) (size : ℕ)
    (weight : ℕ := 400) (anchor : String := "start") (attrs : String := "") : String :=
  s!"<text x='{x}' y='{y}' fill='{color}' font-size='{size}' font-weight='{weight}' " ++
    s!"text-anchor='{anchor}' {attrs}>{value}</text>\n"

private def mono (x y : Int) (value color : String) (size : ℕ)
    (anchor : String := "start") : String :=
  label x y value color size 600 anchor "font-family='Menlo,DejaVu Sans Mono,monospace'"

private def rect (x y w h r : ℕ) (fill : String) (stroke : String := "none") : String :=
  s!"<rect x='{x}' y='{y}' width='{w}' height='{h}' rx='{r}' fill='{fill}' stroke='{stroke}'/>\n"

private def line (d stroke : String) (width : ℕ := 1) (attrs : String := "") : String :=
  s!"<path d='{d}' fill='none' stroke='{stroke}' stroke-width='{width}' {attrs}/>\n"

private def circle (x y r : Float) (fill : String) (stroke : String := "none")
    (width : Float := 1) (attrs : String := "") : String :=
  s!"<circle cx='{x}' cy='{y}' r='{r}' fill='{fill}' stroke='{stroke}' " ++
    s!"stroke-width='{width}' {attrs}/>\n"

private def scale : Float := 98
private def originX : Float := 330
private def originY : Float := 383

/-- SVG coordinates evaluate the certified integer coefficients in the complex embedding. -/
private def screen (z : Five.Cyc) : Float × Float := Id.run do
  let mut re := 0.0
  let mut im := 0.0
  let cs := #[z.c0, z.c1, z.c2, z.c3]
  for j in [:4] do
    let θ := 6.283185307179586 * j.toFloat / 5
    re := re + Float.cos θ * cs[j]!.toFloat
    im := im + Float.sin θ * cs[j]!.toFloat
  return (originX + scale * re, originY - scale * im)

private def routeChords (i : Fin 8) (right : Bool) : List (Five.Cyc × Five.Cyc) :=
  (List.range ((route i right).length)).map fun k ↦
    (vertex i right k, vertex i right (k + 1))

private def chord (z w : Five.Cyc) : String :=
  let (x, y) := screen z
  let (u, v) := screen w
  line s!"M{x} {y}L{u} {v}" "#a0bbd2" 2 "stroke-linecap='round' stroke-opacity='.58'"

private def routeEnd (i : Fin 8) (right : Bool) : Five.Cyc :=
  vertex i right ((route i right).length)

private def siteColor (i : Fin 8) (right : Bool) : String :=
  if right == decide (5 ≤ i.val) then mint else gold

private def endpointDot (i : Fin 8) (right : Bool) : String :=
  let (x, y) := screen (routeEnd i right)
  circle x y 5.1 (siteColor i right) navy 1.3

private def offsets : Fin 8 → Int × Int :=
  ![(15, 14), (13, 15), (14, 13), (14, 9), (14, -5), (13, -8), (13, -8), (13, -9)]

private def siteLabel (i : Fin 8) : String :=
  let (x, y) := screen (routeEnd i true)
  let (dx, dy) := offsets i
  mono (Int.ofNat x.toUInt64.toNat + dx) (Int.ofNat y.toUInt64.toNat + dy)
    (toString i.val) (siteColor i true) 17

private def centres : String :=
  line "M227 383h10m-5 -5v10M423 383h10m-5 -5v10" mist ++
  label 232 367 "L" mist 16 700 "middle" ++ label 428 410 "R" mist 16 700 "middle" ++
  circle originX originY 4.2 "#fff" navy 1 ++ label 330 409 "origin" "white" 15 700 "middle"

private def pairStrip (y : ℕ) (e : Fin 4 × Bool ≃ Fin 8) (name tint : String) : String :=
  label 42 (y + 5) name tint 20 700 ++
  String.join (copies.map fun j ↦
    let x := 210 + 103 * j.val
    let first := (e (j, false)).val
    let second := (e (j, true)).val
    rect x (y - 20) 88 35 6 "#1c334a" ++
    mono (x + 44) (y + 3) s!"{first}, {second}" "#f2f6fa" 16 "middle")

private def geometryPanel : String :=
  let r := Float.sqrt (6 - Float.sqrt 5) * scale
  let plottedSlope (i : Fin 8) :=
    let (x, y) := screen (routeEnd i true)
    (originY - y) / (x - originX)
  let t := (plottedSlope 4 + plottedSlope 5) / 2
  let y (x : Float) := originY - t * (x - originX)
  label 42 55 "FIVEFOLD CLOSED DISKS" mint 16 700 "start" "letter-spacing='2'" ++
  label 42 106 "One finite orbit" "white" 47 700 ++
  label 42 146 "16 selected sites at radius √(6 − √5)" mist 22 ++
  circle (originX - scale) originY r "#162d44" "#45647e" 1.4 "fill-opacity='.59'" ++
  circle (originX + scale) originY r "#162d44" "#45647e" 1.4 "fill-opacity='.59'" ++
  line s!"M35 {y 35}L640 {y 640}" mint 2 "stroke-dasharray='7 6' stroke-opacity='.72'" ++
  String.join (((slots.flatMap fun i ↦ routeChords i true ++ routeChords i false).eraseDups).map
    fun (z, w) ↦ chord z w) ++
  centres ++
  String.join (slots.map fun i ↦ endpointDot i false ++ endpointDot i true ++ siteLabel i) ++
  line "M42 606h30" mint 2 "stroke-dasharray='7 6'" ++
  label 83 612 "Slot 5 separator" mist 17 ++
  line "M343 606h30" "#a0bbd2" 2 ++ label 384 612 "Chord of a legal turn" mist 17 ++
  line "M42 644H634" "#354e67" ++
  label 42 676 "PAIR INDICES BY COPY" mint 16 700 "start" "letter-spacing='1.5'" ++
  String.join (copies.map fun j ↦ mono (254 + 103 * j.val) 711
    (toString j.val) mist 18 "middle") ++
  pairStrip 744 standardOrder "Standard" mint ++
  pairStrip 791 starOrder "Star" gold ++
  label 42 840 "Number i denotes pᵢ and its unnumbered opposite −pᵢ." mist 18 ++
  label 42 869 "A bit is 1 when its two right-hand points split across the line." mist 18

private def tableRow (i : Fin 8) : String :=
  let y := 252 + 33 * i.val
  let emphasis := i.val == 5
  (if emphasis then rect 714 (y - 22) 722 31 5 "#e4f3ef" else "") ++
  mono 731 y (toString i.val) (if emphasis then teal else slate) 17 ++
  mono 867 y (bits (walk standardOrder initial i.val)) ink 19 "middle" ++
  mono 1065 y (toString (phaseResidue i)) slate 17 "middle" ++
  mono 1277 y (bits (walk starOrder initial i.val)) ink 19 "middle" ++
  (if emphasis then label 1422 y "shown cut" teal 15 700 "end" else "")

private def standardCard : String :=
  rect 714 570 350 252 9 "#f2f9f7" "#bedbd3" ++
  label 734 611 "2 logical dimensions" teal 27 700 ++
  label 734 644 "One qubit survives any known single loss." ink 16 ++
  mono 734 681 (encoder 0) ink 17 ++ mono 734 710 (encoder 1) ink 17 ++
  line "M734 733H1044" "#bedbd3" ++
  label 734 768 "MECHANICAL WITNESS" teal 14 700 "start" "letter-spacing='1.1'" ++
  label 734 798 "Slope 4/9 · taps 0, 2, 4, 6 · starts above" ink 17

private def starCard : String :=
  rect 1084 570 352 252 9 "#fbf6fa" "#e3cfe0" ++
  label 1104 611 "1 logical dimension" plum 27 700 ++
  label 1104 644 "No qubit survives every known single loss." ink 16 ++
  mono 1104 681 "000 · 100 · 110 · 111" ink 17 ++
  label 1104 710 "Prefixes across the first three columns" slate 16 ++
  line "M1104 733H1416" "#e3cfe0" ++
  label 1104 768 "MECHANICAL OBSTRUCTION" plum 14 700 "start" "letter-spacing='1.1'" ++
  label 1104 798 "Each prefix pair admits 10 and omits 01." ink 17

private def proofPanel : String :=
  label 714 55 "FOUR COPIES PER READING" teal 16 700 "start" "letter-spacing='2'" ++
  label 714 106 "Two ways to label the pairs" ink 47 700 ++
  label 714 146 "Eight distinct words in each menu. Each switch flips one bit." slate 22 ++
  label 731 191 "Slot" slate 16 700 ++
  label 867 191 "Standard" teal 19 700 "middle" ++
  label 1065 191 "Start mod 9" slate 16 700 "middle" ++
  label 1277 191 "Star" plum 19 700 "middle" ++
  mono 867 216 (switches standardOrder) teal 15 "middle" ++
  mono 1277 216 (switches starOrder) plum 15 "middle" ++
  line "M714 227H1436" rule ++ String.join (slots.map tableRow) ++
  line "M714 497H1436" rule ++
  label 714 535 "The switch strings include the final flip back to 0000." slate 18 ++
  standardCard ++ starCard ++
  label 714 863 "Full phase languages reverse two-tap readings. Two of three prefix columns must share a polarity." slate 16

private def svg : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' width='1476' height='902' viewBox='0 0 1476 902' " ++
  "font-family='Helvetica,Arial,sans-serif' role='img' aria-labelledby='title desc'>\n" ++
  "<title id='title'>One finite fivefold orbit, two four-copy switch tables</title>\n" ++
  "<desc id='desc'>Sixteen points in a finite orbit at radius square root of six minus square " ++
  "root of five. Chords show legal turns. Eight pairs of opposite points receive two labelings. " ++
  "The same separator gives slot five of both readings. The standard table " ++
  "has a mechanical realization and supports a qubit under any known single-site loss. " ++
  "The star table obstructs mechanical realization and has optimal logical dimension one.</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6.2 Sol -->\n" ++
  rect 0 0 1476 902 0 "#fff" ++ rect 0 0 676 902 0 navy ++ geometryPanel ++ proofPanel ++ "</svg>\n"

def render (check : Bool) : IO Unit := do
  let path := "notes/figures/tiling/switch.svg"
  if check then
    unless (← IO.FS.readBinFile path) == svg.toUTF8 do
      throw (IO.userError s!"{path} differs from its replay")
    IO.println s!"Verified {path}"
  else
    IO.FS.writeFile path svg

end SwitchPlate

def main : List String → IO Unit
  | ["--plate"] => SwitchPlate.render false
  | ["--check"] => SwitchPlate.render true
  | _ => throw (IO.userError "Use SwitchPlate.lean --plate or --check")

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Three affine strips with a common logical qubit -/

open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.StripLabels
open TDCSG.Tensor.CrossingPower.CutSynthesis.RankGaps
open TDCSG.Tensor (above)
open TDCSG.Tiling TDCSG.Tiling.Distance TDCSG.Tiling.PatternSynthesis

namespace StripPlate

/-- The three placements compared in the plate. -/
inductive Strip where
  | ordinary
  | swapped
  | raised
  deriving DecidableEq

noncomputable def sites : Strip → Fin 4 × Site → ℂ
  | .ordinary => OffLine.placement 4
  | .swapped => paired 2
  | .raised => full 4

/-- The plate uses the same cut indices on the same axes in all three strips. -/
def shown (s : Strip) (r : Fin 8) : Bool :=
  match s with
  | .ordinary => decide (r.val < 7)
  | .swapped => decide (r.val % 2 = 0)
  | .raised => true

private def raisedCount : Strip → ℕ
  | .raised => 7
  | _ => 6

/-- Integer data shared by the exact proofs and the drawing. -/
def endpoint (s : Strip) (i : Fin 8) (positive : Bool) : ℤ × ℤ :=
  if positive then
    let j := if s = .swapped then (if i.val % 2 = 0 then i.val + 1 else i.val - 1) else i.val
    ((j : ℤ) + 1, if j < raisedCount s then 1 else 0)
  else
    (-((i.val : ℤ) + 1), 0)

private def linkIndex (j : Fin 4) (second : Bool) : Fin 8 :=
  ⟨j.val + if second then 4 else 0, by split <;> omega⟩

private noncomputable def point (s : Strip) (x : Fin 8 × Bool) : ℂ :=
  ⟨(endpoint s x.1 x.2).1, (endpoint s x.1 x.2).2⟩

/-- The depicted link of bit `j` uses index `j` or `j + 4` with the actual public sites. -/
theorem endpoint_coordinates (s : Strip) (j : Fin 4) (a b : Bool) :
    sites s (j, a, b) = point s (linkIndex j a, b) := by
  cases s <;> fin_cases j <;> cases a <;> cases b <;>
    norm_num [sites, point, endpoint, raisedCount, linkIndex, OffLine.placement, OffLine.strip,
      full, raised, paired, relabel, exchange, partner, linkLabel, FiniteSwitch.twice, finTwoEquiv]

private theorem twice_eq (j : Fin 4) (a : Bool) :
    FiniteSwitch.twice 4 (j, a) = linkIndex j a := by
  fin_cases j <;> cases a <;> rfl

private theorem sites_eq (s : Strip) :
    sites s = point s ∘ linkLabel (FiniteSwitch.twice 4) (fun _ ↦ false) := by
  funext ⟨j, a, b⟩
  rw [endpoint_coordinates]
  simp [linkLabel]
  rw [twice_eq]

private def denominator (r : Fin 8) : ℕ := 2 * r.val + 1

-- Twice the line expression after subtracting the threshold and clearing its denominator.
private def sideScore (s : Strip) (r i : Fin 8) (b : Bool) : ℤ :=
  2 * (endpoint s i b).2 * (denominator r : ℤ) - 2 * (endpoint s i b).1 -
    (denominator r : ℤ)

private theorem endpoint_signs (s : Strip) :
    ∀ r i : Fin 8, shown s r = true →
      sideScore s r i (!decide (i < r)) < 0 ∧ 0 < sideScore s r i (decide (i < r)) := by
  cases s <;> decide

private noncomputable def slope (r : Fin 8) : ℝ := -1 / (denominator r : ℝ)

private theorem score_real (s : Strip) (r i : Fin 8) (b : Bool) :
    (sideScore s r i b : ℝ) =
      2 * (denominator r : ℝ) *
        ((point s (i, b)).im + slope r * (point s (i, b)).re - 1 / 2) := by
  have hd : (denominator r : ℝ) ≠ 0 := by unfold denominator; positivity
  push_cast [sideScore]
  dsimp [point, slope]
  field_simp
  ring

/-- The displayed line gives the claimed row on every shown strip, with strict sides. -/
theorem drawn_cut (s : Strip) (r : Fin 8) (h : shown s r = true) :
    StrictCut (sites s) (Real.pi / 2 - Real.arctan (slope r))
      ((1 / 2) / √(1 + slope r ^ 2)) (row r) (fun j ↦ decide (j.val < r.val)) := by
  have hsplit (i : Fin 8) := endpoint_signs s r i h
  have hd : 0 < 2 * (denominator r : ℝ) := by unfold denominator; positivity
  have split (i : Fin 8) :
      (point s (i, !decide (i < r))).im + slope r * (point s (i, !decide (i < r))).re < 1 / 2 ∧
      1 / 2 < (point s (i, decide (i < r))).im + slope r * (point s (i, decide (i < r))).re := by
    have hn : (sideScore s r i (!decide (i < r)) : ℝ) < 0 := by exact_mod_cast (hsplit i).1
    have hp : 0 < (sideScore s r i (decide (i < r)) : ℝ) := by exact_mod_cast (hsplit i).2
    rw [score_real] at hn hp
    refine ⟨?_, ?_⟩
    · by_contra! hge
      exact hn.not_ge (mul_nonneg hd.le (sub_nonneg.mpr hge))
    · exact sub_pos.mp ((mul_pos_iff_of_pos_left hd).mp hp)
  rw [sites_eq, ← FiniteSwitch.twice_walk]
  have hflags : (fun j : Fin 4 ↦ decide (FiniteSwitch.twice 4 (j, false) < r)) =
      (fun j : Fin 4 ↦ decide (j.val < r.val)) := by
    funext j
    rw [twice_eq]
    simp [linkIndex, Fin.lt_def]
  rw [← hflags]
  exact Sweep.strict_of_split (FiniteSwitch.twice 4) (fun _ ↦ false) r split

/-- The rank at the drawn half-plane is four to the power of its mismatch count. -/
theorem drawn_rank (s : Strip) (r : Fin 8) (h : shown s r = true) (w : Word 4) :
    TDCSG.Tensor.Laminar.CrossingExample.reading (term w)
      (above (sites s) (Real.pi / 2 - Real.arctan (slope r))
        ((1 / 2) / √(1 + slope r ^ 2))) = 4 ^ mismatches w (row r) := by
  rw [(drawn_cut s r h).above_eq]
  exact (ranks _ _).2 w

/-- The row labels are the ordered words of the public interval menu. -/
theorem displayed_rows :
    row (m := 4) =
      ![![false, false, false, false], ![true, false, false, false],
        ![true, true, false, false], ![true, true, true, false],
        ![true, true, true, true], ![false, true, true, true],
        ![false, false, true, true], ![false, false, false, true]] := by decide

/-- The displayed rows exhaust the realizable menu in each strip. -/
theorem exact_menus (s : Strip) (w : Word 4) :
    Realizable (sites s) w ↔ ∃ r, shown s r = true ∧ w = row r := by
  cases s
  · rw [sites, strip_menu (by decide)]
    simp only [shown, decide_eq_true_eq]
    congr! 3
    omega
  · simpa [sites, shown] using paired_menu (k := 2) (by decide) w
  · simpa [sites, shown] using (full_movable (m := 4) (by decide)).at_center.2 w

/-- The physical site bank stays fixed under relabelling. The horizontal baseline
has six off-line sites before the lift and seven afterwards. -/
theorem strip_counts :
    Set.range (sites .ordinary) = Set.range (sites .swapped) ∧
    ∀ s, Function.Injective (sites s) ∧ offLine (sites s) (0, 1) = raisedCount s := by
  have h := strip_joint (k := 2) (by decide)
  refine ⟨(relabel_range (k := 2) (fun _ ↦ true)).symm, ?_⟩
  intro s
  cases s
  · exact ⟨h.1, h.2.2.1⟩
  · exact ⟨relabel_injective _, relabel_count _ (by decide)⟩
  · exact ⟨(full_movable (by decide)).at_center.1, full_count (by decide)⟩

/-- The same normalized two columns give a qubit in all three placements. -/
theorem shared_code :
    (∀ s, Optimal (k := 2) (sites s) (PatternCapacity.column 4)) ∧
    ∀ e, Recoverable (PatternCapacity.column 4) e ↔ e.card ≤ 1 := by
  obtain ⟨hc, hs, hr⟩ := common_code (k := 2) (by decide)
  refine ⟨fun s ↦ ⟨hc, ?_, fun t ↦ (hr {t}).mpr (by simp)⟩, hr⟩
  intro i w hw
  cases s
  · exact (hs i w hw).1
  · exact (hs i w hw).2.1 (fun _ ↦ true)
  · exact (hs i w hw).2.2

/-- Each logical basis state uses the indicated complementary pair. -/
theorem logical_pairs :
    (∀ (i : Fin 2) b, PatternCapacity.word 4 i b =
      row (if b then ⟨4 + 2 * i.val, by omega⟩ else ⟨2 * i.val, by omega⟩)) := by decide

private def ordinaryRead (i : Fin 4) : Fin 8 := i.castLE (by decide)

private def swappedRead (i : Fin 2) : Fin 8 := ⟨2 * i.val, by omega⟩

/-- The first four cuts distinguish all sixteen hidden words. -/
theorem first_four_separate : Separates (row (m := 4) ∘ ordinaryRead) := by
  have h := (by decide : ∀ u v : Word 4,
    (∀ i, mismatches u (row (ordinaryRead i)) = mismatches v (row (ordinaryRead i))) → u = v)
  exact fun _ _ he ↦ h _ _ (congrFun he)

private theorem ordinary_resolves : Resolves (sites .ordinary) 4 :=
  resolves_iff.mpr ⟨row ∘ ordinaryRead,
    fun i ↦ (exact_menus _ _).mpr
      ⟨ordinaryRead i, (by decide : ∀ j, shown .ordinary (ordinaryRead j) = true) i, rfl⟩,
    first_four_separate⟩

private theorem raised_resolves : Resolves (sites .raised) 4 :=
  resolves_iff.mpr ⟨row ∘ ordinaryRead,
    fun i ↦ (exact_menus _ _).mpr ⟨ordinaryRead i, rfl, rfl⟩, first_four_separate⟩

private theorem injective_profile {z : Fin 4 × Site → ℂ} {q : ℕ} (h : Resolves z q) :
    Function.Injective (profile z) := by
  obtain ⟨p, hp⟩ := h
  exact fun _ _ he ↦ hp (funext fun i ↦ congrFun he (p i))

/-- On the swapped strip the complete profile is precisely the two pair weights. -/
theorem swapped_profile (u v : Word 4) :
    profile (sites .swapped) u = profile (sites .swapped) v ↔ weight (k := 2) u = weight (k := 2) v :=
  weight_iff (k := 2) (by decide)

/-- Cuts zero and two suffice for all profile classes on the swapped strip. -/
theorem swapped_reads (u v : Word 4) :
    (∀ i, mismatches u (row (swappedRead i)) = mismatches v (row (swappedRead i))) ↔
      weight (k := 2) u = weight (k := 2) v := by decide +revert

/-- The two displayed mismatch counts depend on the pair weights by these formulas. -/
theorem swapped_distance_formula :
    ∀ u : Word 4,
      let a := (weight (k := 2) u 0).val
      let b := (weight (k := 2) u 1).val
      mismatches u (row (m := 4) 0) = a + b ∧
      mismatches u (row (m := 4) 2) = 2 - a + b := by decide

/-- Hidden words with one 1 in a pair have the same profile at either location. -/
theorem middle_collisions :
    profile (sites .swapped) ![true, false, false, false] =
      profile (sites .swapped) ![false, true, false, false] ∧
    profile (sites .swapped) ![false, false, true, false] =
      profile (sites .swapped) ![false, false, false, true] := by
  rw [swapped_profile, swapped_profile]
  decide

private def profileCount : Strip → ℕ
  | .swapped => 9
  | _ => 16

/-- Exactly sixteen, nine and sixteen distinct profiles are available. -/
theorem profile_counts (s : Strip) :
    Nat.card (Set.range (profile (sites s))) = profileCount s := by
  have h : Nat.card (Word 4) = 16 := by simp
  cases s
  · exact (Nat.card_range_of_injective (injective_profile ordinary_resolves)).trans h
  · exact paired_classes (k := 2) (by decide)
  · exact (Nat.card_range_of_injective (injective_profile raised_resolves)).trans h

private theorem extracts_iff_resolves {z : Fin 4 × Site → ℂ} {q : ℕ}
    (hinj : Function.Injective (profile z)) : Extracts z q ↔ Resolves z q := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, fun _ _ he ↦ hinj (hp _ _ (congrFun he))⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, fun _ _ he ↦ congrArg _ (hp (funext he))⟩

private def minReads : Strip → ℕ
  | .swapped => 2
  | _ => 4

/-- Minimum fixed read budgets for identifying observable classes. -/
theorem exact_read_costs (s : Strip) (q : ℕ) :
    Extracts (sites s) q ↔ minReads s ≤ q := by
  cases s
  · exact (extracts_iff_resolves (injective_profile ordinary_resolves)).trans
      (strip_read_iff (k := 2) (by decide))
  · exact paired_extract_iff (k := 2) (by decide) q
  · exact (extracts_iff_resolves (injective_profile raised_resolves)).trans
      (exact_iff (full_movable (m := 4) (by decide)).at_center.2 (by decide))

/-- Full-word identification is impossible on the swapped strip at any fixed budget. -/
theorem swapped_unresolved (q : ℕ) : ¬ Resolves (sites .swapped) q := by
  intro h
  exact (by decide : (![true, false, false, false] : Word 4) ≠ ![false, true, false, false])
    (injective_profile h middle_collisions.1)

#print axioms endpoint_coordinates
#print axioms drawn_cut
#print axioms drawn_rank
#print axioms displayed_rows
#print axioms exact_menus
#print axioms strip_counts
#print axioms shared_code
#print axioms logical_pairs
#print axioms first_four_separate
#print axioms swapped_profile
#print axioms swapped_reads
#print axioms swapped_distance_formula
#print axioms middle_collisions
#print axioms profile_counts
#print axioms exact_read_costs
#print axioms swapped_unresolved

private def navy := "#101e2d"
private def plotBg := "#142537"
private def darkRule := "#2d4257"
private def paper := "#ffffff"
private def pale := "#f1f6ff"
private def haze := "#afc1d4"
private def gold := "#ffd281"
private def rose := "#f9a4ac"
private def mint := "#91e6cf"
private def ink := "#192d40"
private def slate := "#4a6074"
private def rule := "#d1dde7"
private def teal := "#0a6656"

private def label (x y : Float) (value color : String) (size : ℕ)
    (weight : ℕ := 400) (anchor : String := "start") (attrs : String := "") : String :=
  s!"<text x='{x}' y='{y}' fill='{color}' font-size='{size}' font-weight='{weight}' " ++
    s!"text-anchor='{anchor}' {attrs}>{value}</text>\n"

private def mono (x y : Float) (value color : String) (size : ℕ)
    (anchor : String := "start") : String :=
  label x y value color size 600 anchor "font-family='Menlo,DejaVu Sans Mono,monospace'"

private def rect (x y w h r : Float) (fill : String) (stroke : String := "none") : String :=
  s!"<rect x='{x}' y='{y}' width='{w}' height='{h}' rx='{r}' fill='{fill}' stroke='{stroke}'/>\n"

private def line (x y u v : Float) (stroke : String) (width : Float := 1)
    (attrs : String := "") : String :=
  s!"<path d='M{x} {y}L{u} {v}' fill='none' stroke='{stroke}' stroke-width='{width}' {attrs}/>\n"

private def dot (x y r : Float) (fill : String) (stroke : String := "none")
    (width : Float := 1) : String :=
  s!"<circle cx='{x}' cy='{y}' r='{r}' fill='{fill}' stroke='{stroke}' stroke-width='{width}'/>\n"

private def bits (r : Fin 8) : String :=
  String.join ((List.finRange 4).map fun j ↦ if row r j then "1" else "0")

private def bitColor (j : Fin 4) : String :=
  (#["#79bde9", "#bdabf4", "#6dcbae", "#e3a8c1"] : Array String)[j.val]!

private def screen (x y : Float) : Float × Float := (418 + 38 * x, 128 - 38 * y)

private def plotPoint (s : Strip) (i : Fin 8) (b : Bool) : Float × Float :=
  let (x, y) := endpoint s i b
  screen x.toFloat y.toFloat

private def drawLink (s : Strip) (i : Fin 8) : String :=
  let (x, y) := plotPoint s i false
  let (u, v) := plotPoint s i true
  line x y u v (bitColor ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩) 1.55 "stroke-opacity='.78'"

private def site (s : Strip) (i : Fin 8) (b : Bool) : String :=
  let (x, y) := plotPoint s i b
  let c := if 0 < sideScore s 2 i b then gold else "#dce9f6"
  dot x y 3.3 c plotBg 0.85

private def cutY (r : Fin 8) (x : Float) : Float :=
  0.5 + x / (denominator r).toFloat

private def cutLine (r : Fin 8) (color : String) (attrs : String := "") : String :=
  let (x, y) := screen (-8.45) (cutY r (-8.45))
  let (u, v) := screen 8.45 (cutY r 8.45)
  line x y u v color 1.3 attrs ++
    mono (u + 10) (v + 4) s!"r={r.val}" color 14

private def xTicks : String :=
  String.join ([-8, -4, 0, 4, 8].map fun n : ℤ ↦
    let (x, y) := screen n.toFloat 0
    let k := if n < 0 then s!"−{n.natAbs}" else toString n
    line x (y + 4.8) x (y + 9) haze 0.7 ++ mono x (y + 25) k haze 13 "middle")

private def liftMark (s : Strip) : String :=
  if s = .raised then
    let (x, y) := plotPoint s 6 true
    let (_, y₀) := plotPoint .ordinary 6 true
    line x y₀ x (y + 6) rose 1.5 "stroke-dasharray='2 3'" ++
    dot x y₀ 4.2 plotBg rose 1.2 ++ dot x y 5.6 "none" rose 1.2
  else ""

private def drawPlot (s : Strip) : String :=
  rect 43 31 750 150 12 plotBg darkRule ++
    line 90 128 744 128 "#61788d" 0.8 ++ line 90 90 744 90 darkRule ++
    line 418 37 418 148 darkRule 0.8 ++
    mono 75 95 "1" haze 13 "middle" ++ mono 75 132 "0" haze 13 "middle" ++
    mono 75 62 "y" haze 13 "middle" ++ mono 758 155 "x" haze 13 "middle" ++
    xTicks ++
    String.join ((List.finRange 8).map (drawLink s)) ++
    cutLine 2 gold "stroke-dasharray='5 4'" ++
    (if s = .raised then cutLine 7 rose "stroke-dasharray='3 3'" else "") ++
    String.join ((List.finRange 8).flatMap fun i ↦ [site s i false, site s i true]) ++ liftMark s

private def rowChip (s : Strip) (r : Fin 8) : String :=
  let x := 163 + 82 * r.val.toFloat
  let code := r.val % 2 == 0
  let last := r == 7 && s == .raised
  let fill := if code then "#163d3a" else if last then "#412d3c" else plotBg
  let color := if code then mint else if last then rose else pale
  let outline := if code then "#35645d" else if last then "#915968" else darkRule
  mono x 200 (toString r.val) (if shown s r then haze else "#8498ac") 13 "middle" ++
    if shown s r then
      rect (x - 34) 207 68 30 5 fill outline ++ mono x 228 (bits r) color 17 "middle"
    else mono x 228 "—" "#8498ac" 17 "middle"

private def configName : Strip → String
  | .ordinary => "Ordinary strip"
  | .swapped => "Swapped positive endpoints"
  | .raised => "One endpoint raised"

private def stripNote : Strip → String
  | .ordinary => "6 off the baseline"
  | .swapped => "same 16 sites"
  | .raised => "(7, 0) → (7, 1)"

private def darkPanel (s : Strip) (top : Float) : String :=
  s!"<g transform='translate(0 {top})'>\n" ++
    label 43 20 (configName s) pale 25 700 ++
    label 791 20 (stripNote s) haze 17 400 "end" ++
    drawPlot s ++ mono 47 200 "cut r" haze 13 ++ mono 47 228 "row" haze 13 ++
    String.join ((List.finRange 8).map (rowChip s)) ++ "</g>\n"

private def bitLegend (j : Fin 4) : String :=
  let x := 481 + 76 * j.val.toFloat
  line x 948 (x + 20) 948 (bitColor j) 2 ++ mono (x + 27) 953 (toString j.val) haze 14

private def patterns : String :=
  rect 0 0 836 1000 0 navy ++
    label 43 66 "Three affine strips" pale 46 700 ++
    label 44 103 "Four bits, eight links. One line splits every link in a row." haze 21 ++
    mono 44 132 "upper side  y − x/(2r+1) &gt; ½" gold 16 ++
    darkPanel .ordinary 156 ++ darkPanel .swapped 411 ++ darkPanel .raised 666 ++
    line 44 923 791 923 darkRule ++
    dot 50 948 4 gold ++ label 62 953 "Above cut 2" haze 15 ++
    dot 175 948 4 "#dce9f6" ++ label 187 953 "Below cut 2" haze 15 ++
    label 409 953 "Bit color" haze 15 ++ String.join ((List.finRange 4).map bitLegend) ++
    label 44 978 "Bit j uses links j and j + 4. Green rows carry the shared qubit." haze 15

private def gridCell (u v : Fin 3) : String :=
  let x := 1008 + 63 * u.val.toFloat
  let y := 270 + 51 * (2 - v.val).toFloat
  let emph := u == 1 || v == 1
  rect (x - 28) (y - 27) 56 43 5 (if emph then "#e7f3f0" else "#eef3f8") ++
    mono x y s!"{u.val + v.val}, {2 - u.val + v.val}" (if emph then teal else ink) 17 "middle"

private def proofGrid : String :=
  let weights := List.finRange 3
  label 1071 216 "a = ones in bits 0, 1" slate 17 500 "middle" ++
    String.join (weights.map fun i ↦ mono (1008 + 63 * i.val.toFloat) 237
      (toString i.val) slate 15 "middle") ++
    String.join (weights.map fun i ↦ mono 961 (270 + 51 * (2 - i.val).toFloat)
      (toString i.val) slate 15 "middle") ++
    label 925 306 "b" slate 22 700 "middle" ++
    label 1206 260 "b counts ones in bits 2, 3." slate 17 ++
    label 1206 290 "Each cell gives (d₀, d₂)." ink 17 700 ++
    mono 1206 318 "(a+b, 2−a+b)" teal 17 ++
    label 1206 354 "A weight of 1 merges" slate 17 ++
    label 1206 377 "01 and 10 in that pair." slate 17 ++
    String.join (weights.flatMap fun a ↦ weights.map (gridCell a))

private def metricRow (s : Strip) (y : Float) : String :=
  let highlight := s == .swapped
  (if highlight then rect 880 (y - 29) 566 46 6 "#e7f3f0" else "") ++
    label 898 y (configName s) ink 18 (if highlight then 700 else 500) ++
    mono 1234 y (toString (profileCount s)) (if highlight then teal else ink) 23 "middle" ++
    mono 1398 y (toString (minReads s)) (if highlight then teal else ink) 23 "middle"

private def logicalCard (i : Fin 2) (x : Float) : String :=
  let r : Fin 8 := ⟨2 * i.val, by omega⟩
  let r' : Fin 8 := ⟨4 + 2 * i.val, by omega⟩
  rect x 814 263 60 7 "#e7f3f0" "#cce5df" ++
    label (x + 15) 850 s!"|{i.val}⟩" teal 20 700 ++
    label (x + 46) 850 "→" teal 21 600 ++
    mono (x + 77) 850 s!"{bits r} + {bits r'}" ink 20

private def proofPanel : String :=
  label 880 65 "What a rank can tell" ink 41 700 ++
    label 880 104 "A term indexed by u has rank 4ᵈ on a cut, where d" slate 20 ++
    label 880 130 "counts the bits where u differs from the cut row." slate 20 ++
    line 880 154 1446 154 rule ++
    label 880 186 "Swapped strip" ink 25 700 ++
    proofGrid ++
    label 880 420 "Only whole pairs flip. The two counts above give nine classes." slate 18 ++
    line 880 448 1446 448 rule ++
    label 880 484 "Observable rank profiles" ink 25 700 ++
    label 898 525 "Placement" slate 15 600 ++
    label 1234 525 "Distinct profiles" slate 15 600 "middle" ++
    label 1398 525 "Min. reads" slate 15 600 "middle" ++
    line 880 536 1446 536 rule ++
    metricRow .ordinary 572 ++ metricRow .swapped 620 ++ metricRow .raised 668 ++
    label 880 707 "Reads are fixed in advance and distinguish profiles." slate 18 ++
    label 880 731 "With swaps, some hidden words are indistinguishable." slate 18 ++
    line 880 754 1446 754 rule ++
    label 880 793 "One shared qubit" ink 25 700 ++
    logicalCard 0 880 ++ logicalCard 1 1183 ++
    label 880 905 "Each sum is normalized by 1/√2." slate 18 ++
    label 880 931 "The code corrects any one known bit erasure." slate 18

private def svg : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' width='1490' height='1000' viewBox='0 0 1490 1000' " ++
  "font-family='Helvetica,Arial,sans-serif' role='img' aria-labelledby='title desc'>\n" ++
  "<title id='title'>Three affine strips with a shared qubit</title>\n" ++
  "<desc id='desc'>The same eight links are compared in their ordinary grouping, with adjacent " ++
  "positive endpoints swapped, and with one ordinary endpoint lifted. The exact menus have seven, " ++
  "four and eight rows. The same four rows support one qubit in all three strips. In the swapped " ++
  "strip two mismatch counts recover both pair weights. The rank profile counts are sixteen, nine " ++
  "and sixteen, with minimum fixed class read budgets four, two and four.</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6.2 Sol -->\n" ++
  rect 0 0 1490 1000 0 paper ++ patterns ++ proofPanel ++ "</svg>\n"

def run (args : List String) : IO Unit := do
  let path := "notes/figures/tiling/strip-plate.svg"
  match args with
  | ["--plate"] => IO.FS.writeFile path svg
  | ["--check"] =>
    unless (← IO.FS.readBinFile path) == svg.toUTF8 do
      throw (IO.userError s!"{path} differs from its replay")
    IO.println s!"Verified {path}"
  | _ => throw (IO.userError "Use StripPlate.lean --plate or --check")

end StripPlate

def main : List String → IO Unit := StripPlate.run

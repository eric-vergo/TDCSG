/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Tiling.PatternCapacity
import TDCSG.Physics.Fibonacci
import TDCSG.Suspension.AnalyticPeriods

/-! # Fivefold return patterns and matched erasures on the five-site common table -/

open Set Function
open scoped goldenRatio
open TDCSG TDCSG.CriticalRadius TDCSG.Five.Cyc TDCSG.Physics TDCSG.Physics.Code
open TDCSG.Suspension TDCSG.Tiling TDCSG.Tiling.Distance TDCSG.Tiling.PatternCapacity

namespace CapacityPlate

private def start : Fin 10 → ℕ := ![0, 8, 3, 11, 6, 1, 7, 2, 10, 5]

private def tap (i : Fin 10) (j : Fin 5) : Fin 32 :=
  ⟨start i + j.val * 5, (by decide : ∀ i j, start i + (j : Fin 5).val * 5 < 32) i j⟩

private def crossings (k : ℕ) : ℕ := 61803 * k / 100000

private def firstBranch (k : ℕ) : Prop :=
  61804 * (2 * k + 1) < 100000 * (2 * crossings k + 1)

private def shortReturn (k : ℕ) : Prop :=
  61804 * (k + 1) < 100000 * (crossings k + 1)

private instance (k : ℕ) : Decidable (firstBranch k) :=
  inferInstanceAs (Decidable (_ < _ : Prop))

private instance (k : ℕ) : Decidable (shortReturn k) :=
  inferInstanceAs (Decidable (_ < _ : Prop))

private def returnWord (k : Fin 32) : List Letter :=
  if firstBranch k then Five.word₁ else if shortReturn k then Five.word₂ else Five.word₃

private def returnSeed (k : Fin 32) : Five.Cyc :=
  linePt Five.pointE (-(2 * (k.val : ℤ) + 2 * (crossings k : ℤ) + 1)) (2 * (k.val : ℤ))

private theorem zero_mem : (0 : ℝ) ∈ Ico 0 1 := by norm_num

private theorem slope_bounds : (61803 / 100000 : ℝ) ≤ alpha ∧ alpha ≤ 61804 / 100000 := by
  rw [alpha_eq_sub_one]
  constructor <;> nlinarith [Real.one_lt_goldenRatio, Real.goldenRatio_sq]

private theorem floor_eq (k : Fin 32) : ⌊(k.val : ℝ) * alpha⌋ = crossings k := by
  have h := (by decide : ∀ k : Fin 32,
    crossings k * 100000 ≤ 61803 * k.val ∧
      61804 * k.val < (crossings k + 1) * 100000) k
  have hl : (crossings k : ℝ) * 100000 ≤ 61803 * k.val := by exact_mod_cast h.1
  have hu : 61804 * (k.val : ℝ) < (crossings k + 1 : ℝ) * 100000 := by exact_mod_cast h.2
  rw [Int.floor_eq_iff, Int.cast_natCast]
  constructor
  · linarith [mul_le_mul_of_nonneg_left slope_bounds.1 (Nat.cast_nonneg (α := ℝ) k.val)]
  · linarith [mul_le_mul_of_nonneg_left slope_bounds.2 (Nat.cast_nonneg (α := ℝ) k.val)]

private theorem phase_eq (k : Fin 32) :
    fiveChord.next^[k.val] (fiveChord.phase 0) =
      2 * ((k.val : ℝ) * alpha - crossings k) - 1 := by
  rw [fiveChord.iterate_phase zero_mem, fiveChord_tau, zero_add, Int.fract, floor_eq]
  change (2 * (_ - ((crossings k : ℤ) : ℝ)) - 1) * 1 = _
  push_cast
  ring

private theorem firstBranch_iff (k : Fin 32) :
    fiveChord.next^[k.val] (fiveChord.phase 0) < 1 - φ ↔ firstBranch k := by
  rw [phase_eq]
  have hφ : (1 : ℝ) - φ = -alpha := by rw [alpha_eq_sub_one]; ring
  -- Use rational bounds only to decide the branch, never to place a vertex.
  rw [hφ]
  by_cases h : firstBranch k
  · have h' : 61804 * (2 * (k.val : ℝ) + 1) < 100000 * (2 * (crossings k : ℝ) + 1) := by
      exact_mod_cast (show 61804 * (2 * k.val + 1) < 100000 * (2 * crossings k + 1) from h)
    exact iff_of_true (by
      linarith only [h', mul_le_mul_of_nonneg_right slope_bounds.2
        (show 0 ≤ (2 * (k.val : ℝ) + 1) by positivity)]) h
  · have h' := (by decide : ∀ k : Fin 32, ¬ firstBranch k →
      100000 * (2 * crossings k + 1) ≤ 61803 * (2 * k.val + 1)) k h
    have h'' : 100000 * (2 * (crossings k : ℝ) + 1) ≤ 61803 * (2 * (k.val : ℝ) + 1) := by
      exact_mod_cast h'
    exact iff_of_false (by
      linarith only [h'', mul_le_mul_of_nonneg_right slope_bounds.1
        (show 0 ≤ (2 * (k.val : ℝ) + 1) by positivity)]) h

private theorem shortReturn_iff (k : Fin 32) :
    fiveChord.next^[k.val] (fiveChord.phase 0) < fiveChord.cut ↔ shortReturn k := by
  rw [phase_eq]
  change _ < 3 - 2 * φ ↔ _
  have hφ : (3 : ℝ) - 2 * φ = 1 - 2 * alpha := by rw [alpha_eq_sub_one]; ring
  rw [hφ]
  by_cases h : shortReturn k
  · have h' : 61804 * ((k.val : ℝ) + 1) < 100000 * ((crossings k : ℝ) + 1) := by
      exact_mod_cast (show 61804 * (k.val + 1) < 100000 * (crossings k + 1) from h)
    exact iff_of_true (by
      linarith only [h', mul_le_mul_of_nonneg_right slope_bounds.2
        (show 0 ≤ ((k.val : ℝ) + 1) by positivity)]) h
  · have h' := (by decide : ∀ k : Fin 32, ¬ shortReturn k →
      100000 * (crossings k + 1) ≤ 61803 * (k.val + 1)) k h
    have h'' : 100000 * ((crossings k : ℝ) + 1) ≤ 61803 * ((k.val : ℝ) + 1) := by
      exact_mod_cast h'
    exact iff_of_false (by
      linarith only [h'', mul_le_mul_of_nonneg_right slope_bounds.1
        (show 0 ≤ ((k.val : ℝ) + 1) by positivity)]) h

/-- The finite replay chooses the actual letter word at each return, including
the two distinct words of length five. -/
theorem actual_word (k : Fin 32) :
    fiveChord.word (fiveChord.next^[k.val] (fiveChord.phase 0)) = returnWord k := by
  simp only [Chord.word, firstBranch_iff, shortReturn_iff]
  rfl

/-- The seed is the actual return point in the cyclotomic embedding. -/
theorem actual_seed (k : Fin 32) :
    embed (returnSeed k) = fiveChord.point (fiveChord.next^[k.val] (fiveChord.phase 0)) := by
  rw [returnSeed, embed_linePt, phase_eq, alpha_eq_sub_one]
  change _ = (2 * ((k.val : ℝ) * (φ - 1) - crossings k) - 1) • embed Five.pointE
  rw [Complex.real_smul]
  push_cast
  ring

/-- One legal closed-disk path supplies the whole diagram. -/
theorem path_valid :
    WordValid 5 (criticalRadius 5) (fiveChord.path (fiveChord.phase 0) 32)
      (fiveChord.point (fiveChord.phase 0)) (fiveChord.point (fiveChord.phase 0)) :=
  Fibonacci.path_valid zero_mem 32

/-- Every drawn vertex is the endpoint of a prefix of a legal return word. -/
theorem actual_vertex (k : Fin 32) (n : ℕ) :
    embed (pentagon.run ((returnWord k).take n) (returnSeed k)) =
      applyWord 5 (criticalRadius 5) ((returnWord k).take n) (embed (returnSeed k)) := by
  rw [pentagon_isSound.embed_run]
  have hm : fiveChord.next^[k.val] (fiveChord.phase 0) ∈
      Ico (-fiveChord.half) fiveChord.half := by
    rw [fiveChord.iterate_phase zero_mem]
    exact fiveChord.phase_mem ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have h := fiveChord.valid hm
  rw [actual_word, ← actual_seed] at h
  have hv := (Family.wordValid_append_iff ((returnWord k).take n)
    ((returnWord k).drop n) (embed (returnSeed k))).mp (by rwa [List.take_append_drop])
  exact (IntervalWalk.applyWord_eq_globalWord_of_valid hv.1).symm

/-- The one replay reads all ten common-table rows at offsets 0, 5, 10, 15, 20. -/
theorem golden_table : PatternSynthesis.Reads 5 5 start (Fibonacci.record 0) := by
  intro i j
  change decide ((fiveChord.word (fiveChord.next^[(tap i j).val] (fiveChord.phase 0))).length = 6) =
    PatternSynthesis.row i j
  rw [actual_word]
  exact (by decide : ∀ i j, decide ((returnWord (tap i j)).length = 6) =
    PatternSynthesis.row i j) i j

private def codeRow (i : Fin (5 / 2)) (b : Bool) : Fin 10 :=
  ⟨2 * i.val + if b then 5 else 0, by split <;> omega⟩

/-- These four return patterns give exactly the support and amplitudes of the encoder. -/
theorem encoder_data (i : Fin (5 / 2)) (b : Bool) :
    PatternSynthesis.row (codeRow i b) = word 5 i b ∧
      column 5 i (word 5 i b) = uniform Bool := by
  exact ⟨(by decide : ∀ i b, PatternSynthesis.row (codeRow i b) = word 5 i b) i b,
    by simp [column_word]⟩

/-- The maximum logical dimension under all known one-site erasures is two. -/
theorem optimal :
    IsGreatest {k : ℕ | 0 < k ∧ ∃ V : Fin k → (Fin 5 → Bool) → ℂ,
      IsCode V ∧ Supported V ∧ ∀ t, Recoverable V {t}} 2 :=
  capacity (m := 5) (by decide)

private def separation (i j : Fin 5) : ℕ := Int.natAbs ((i.val : ℤ) - j.val)

/-- Two matched erasure comparisons in the linear register, at gaps one and two. -/
theorem matched :
    separation 2 3 = 1 ∧ separation 0 1 = 1 ∧
    separation 2 4 = 2 ∧ separation 0 2 = 2 ∧
    Recoverable (column 5) {2, 3} ∧ ¬ Recoverable (column 5) {0, 1} ∧
    Recoverable (column 5) {2, 4} ∧ ¬ Recoverable (column 5) {0, 2} := by
  simp only [recoverable_iff (by decide : 4 ≤ 5)]
  unfold separation Safe
  decide

private abbrev erased (s : Finset (Fin 5)) (i : Fin (5 / 2)) (b : Bool) :=
  (Distance.split s (word 5 i b)).1

private abbrev kept (s : Finset (Fin 5)) (i : Fin (5 / 2)) (b : Bool) :=
  (Distance.split s (word 5 i b)).2

private theorem branch_zero {s : Finset (Fin 5)} (i : Fin (5 / 2)) (e : s → Bool)
    (h : ∀ b, erased s i b ≠ e) : branch (column 5) s i e = 0 := by
  funext r
  change column 5 i ((Distance.split s).symm (e, r)) = 0
  apply ite_eq_right
  rintro (he | he)
  · exact h false (congrArg Prod.fst ((Distance.split s).eq_symm_apply.mp he.symm))
  · exact h true (congrArg Prod.fst ((Distance.split s).eq_symm_apply.mp he.symm))

private theorem basis_diagonal {s : Finset (Fin 5)} (hs : s.Nonempty) (i : Fin (5 / 2))
    (hlost : erased s i false ≠ erased s i true) (hkept : kept s i false ≠ kept s i true)
    (e f : s → Bool) :
    unitGram (column 5) s e f i i =
      if e = f ∧ ∃ b, erased s i b = e then 1 / 2 else 0 := by
  classical
  by_cases he : ∃ a, erased s i a = e
  · by_cases hf : ∃ b, erased s i b = f
    · obtain ⟨a, rfl⟩ := he
      obtain ⟨b, rfl⟩ := hf
      rw [gram_entry hs]
      cases a <;> cases b <;>
        simp [eq_comm (a := erased s i true), eq_comm (a := kept s i true), hlost, hkept]
    · push Not at hf
      have hef : e ≠ f := fun heq ↦ hf _ (he.choose_spec.trans heq)
      simp [unitGram, overlap, branch_zero i _ hf, hef]
  · push Not at he
    simp [unitGram, overlap, branch_zero i _ he, he]

/-- For either logical basis input the lost first block has the same diagonal state.
The erased words 00 and 11 each occur with probability one half. -/
theorem phase_01_basis (i : Fin (5 / 2)) (e f : ({0, 1} : Finset (Fin 5)) → Bool) :
    unitGram (column 5) {0, 1} e f i i =
      if e = f ∧ (e = (fun _ ↦ false) ∨ e = (fun _ ↦ true)) then 1 / 2 else 0 := by
  rw [basis_diagonal (by decide) i
    ((by decide : ∀ i, erased {0, 1} i false ≠ erased {0, 1} i true) i)
    ((by decide : ∀ i, kept {0, 1} i false ≠ kept {0, 1} i true) i)]
  simp only [(by decide : ∀ i (e : ({0, 1} : Finset (Fin 5)) → Bool),
    (∃ b, erased {0, 1} i b = e) ↔ e = (fun _ ↦ false) ∨ e = (fun _ ↦ true)) i e]

/-- The two cross terms for the lost coherence between 00 and 11 both survive.
Consequently this erased matrix entry is positive for logical plus and negative
for logical minus. -/
theorem phase_01_coherence :
    unitGram (column 5) {0, 1} (fun _ ↦ false) (fun _ ↦ true) 0 1 = 1 / 2 ∧
    unitGram (column 5) {0, 1} (fun _ ↦ false) (fun _ ↦ true) 1 0 = 1 / 2 := by
  constructor
  · have h₀ : erased {0, 1} 0 false = (fun _ ↦ false) := by decide
    have h₁ : erased {0, 1} 1 false = (fun _ ↦ true) := by decide
    have hk : kept {0, 1} 0 false = kept {0, 1} 1 false := by decide
    have h := (gram_entry (s := {0, 1}) (by decide) 0 1 false false).trans (ite_eq_left hk)
    change unitGram (column 5) {0, 1} (erased {0, 1} 0 false) (erased {0, 1} 1 false) 0 1 =
      1 / 2 at h
    rwa [h₀, h₁] at h
  · have h₀ : erased {0, 1} 1 true = (fun _ ↦ false) := by decide
    have h₁ : erased {0, 1} 0 true = (fun _ ↦ true) := by decide
    have hk : kept {0, 1} 1 true = kept {0, 1} 0 true := by decide
    have h := (gram_entry (s := {0, 1}) (by decide) 1 0 true true).trans (ite_eq_left hk)
    change unitGram (column 5) {0, 1} (erased {0, 1} 1 true) (erased {0, 1} 0 true) 1 0 =
      1 / 2 at h
    rwa [h₀, h₁] at h

/-- In the equal-superposition inputs, the erased 00/11 entry is exactly
one half for the relative plus sign and minus one half for the relative minus sign. -/
theorem phase_01_signs (positive : Bool) :
    let g := unitGram (column 5) {0, 1} (fun _ ↦ false) (fun _ ↦ true)
    let ε : ℂ := if positive then 1 else -1
    (g 0 0 + ε * g 0 1 + ε * g 1 0 + g 1 1) / 2 = ε / 2 := by
  have hd (i : Fin (5 / 2)) :
      unitGram (column 5) {0, 1} (fun _ ↦ false) (fun _ ↦ true) i i = 0 := by
    rw [phase_01_basis]
    exact ite_eq_right (by decide)
  dsimp only
  rw [hd, hd, phase_01_coherence.1, phase_01_coherence.2]
  ring

private def equalLostBits (e : ({0, 2} : Finset (Fin 5)) → Bool) : Prop :=
  e ⟨0, by decide⟩ = e ⟨2, by decide⟩

private instance (e : ({0, 2} : Finset (Fin 5)) → Bool) : Decidable (equalLostBits e) :=
  inferInstanceAs (Decidable (_ = _ : Prop))

/-- For the separated failing pair the parity of the erased bits reveals the
logical computational basis input. Each supported erased outcome has weight one half. -/
theorem basis_02_parity (i : Fin (5 / 2)) (e f : ({0, 2} : Finset (Fin 5)) → Bool) :
    unitGram (column 5) {0, 2} e f i i =
      if e = f ∧ (equalLostBits e ↔ i = 0) then 1 / 2 else 0 := by
  rw [basis_diagonal (by decide) i
    ((by decide : ∀ i, erased {0, 2} i false ≠ erased {0, 2} i true) i)
    ((by decide : ∀ i, kept {0, 2} i false ≠ kept {0, 2} i true) i)]
  simp only [(by decide : ∀ i (e : ({0, 2} : Finset (Fin 5)) → Bool),
    (∃ b, erased {0, 2} i b = e) ↔ (equalLostBits e ↔ i = 0)) i e]

#print axioms actual_word
#print axioms actual_seed
#print axioms path_valid
#print axioms actual_vertex
#print axioms golden_table
#print axioms encoder_data
#print axioms optimal
#print axioms matched
#print axioms phase_01_basis
#print axioms phase_01_coherence
#print axioms phase_01_signs
#print axioms basis_02_parity

private def bit (b : Bool) : String := if b then "1" else "0"

private def orderedBits (sites : List (Fin 5)) (i : Fin (5 / 2)) (b : Bool) : String :=
  String.join (sites.map fun j ↦ bit (word 5 i b j))

private def projection (s : Finset (Fin 5)) (i : Fin (5 / 2)) (b : Bool) : String × String :=
  let sites := List.finRange 5
  (orderedBits (sites.filter fun j ↦ j ∈ s) i b, orderedBits (sites.filter fun j ↦ j ∉ s) i b)

private def losses : Fin 4 → Finset (Fin 5) := ![{2, 3}, {0, 1}, {2, 4}, {0, 2}]

private def inputs : List (Fin (5 / 2) × Bool) :=
  [(0, false), (0, true), (1, false), (1, true)]

/-- The rows in each diagram list the erased word and the surviving word in site order. -/
theorem displayed_projections :
    (List.finRange 4).map (fun k ↦ inputs.map fun (i, b) ↦ projection (losses k) i b) =
      [[("00", "000"), ("11", "111"), ("00", "110"), ("11", "001")],
       [("00", "000"), ("11", "111"), ("11", "000"), ("00", "111")],
       [("00", "000"), ("11", "111"), ("00", "110"), ("11", "001")],
       [("00", "000"), ("11", "111"), ("10", "100"), ("01", "011")]] := by
  decide

private def navy := "#0b1d30"
private def field := "#10263c"
private def ice := "#c9dce9"
private def mint := "#81e4d5"
private def gold := "#ffd18b"
private def ink := "#182c40"
private def slate := "#475d72"
private def teal := "#00675d"
private def red := "#9e3f2b"
private def rule := "#d1dce4"

private def label (x y : ℕ) (value color : String) (size : ℕ)
    (weight : ℕ := 400) (anchor : String := "start") (attrs : String := "") : String :=
  s!"<text x='{x}' y='{y}' fill='{color}' font-size='{size}' font-weight='{weight}' " ++
    s!"text-anchor='{anchor}' {attrs}>{value}</text>\n"

private def mono (x y : ℕ) (value color : String) (size : ℕ) : String :=
  label x y value color size 600 "start" "font-family='Menlo,DejaVu Sans Mono,monospace'"

private def rect (x y w h r : ℕ) (fill : String) (stroke : String := "none") : String :=
  s!"<rect x='{x}' y='{y}' width='{w}' height='{h}' rx='{r}' fill='{fill}' stroke='{stroke}'/>\n"

private def line (d stroke : String) (width : ℕ := 1) (attrs : String := "") : String :=
  s!"<path d='{d}' fill='none' stroke='{stroke}' stroke-width='{width}' {attrs}/>\n"

private def circle (x y r : Float) (fill : String) (stroke : String := "none")
    (width : Float := 1.0) : String :=
  s!"<circle cx='{x}' cy='{y}' r='{r}' fill='{fill}' stroke='{stroke}' stroke-width='{width}'/>\n"

/-- The only approximate part of the construction is the SVG embedding of integer coordinates. -/
private def screen (x y : ℕ) (v : Five.Cyc) : Float × Float := Id.run do
  let mut re := 0.0
  let mut im := 0.0
  let cs := #[v.c0, v.c1, v.c2, v.c3]
  for j in [:4] do
    let t := 6.283185307179586 * j.toFloat / 5
    re := re + Float.cos t * cs[j]!.toFloat
    im := im + Float.sin t * cs[j]!.toFloat
  return (x.toFloat + 51 * re, y.toFloat - 51 * im)

private def vertices (k : Fin 32) : List Five.Cyc :=
  (List.range ((returnWord k).length + 1)).map fun j ↦
    pentagon.run ((returnWord k).take j) (returnSeed k)

private def routeColor (b : Bool) : String := if b then mint else gold

private def excursion (x y : ℕ) (k : Fin 32) : String :=
  let color := routeColor ((returnWord k).length == 6)
  let points := (vertices k).map (screen x y)
  let coordinates := String.intercalate " " (points.map fun (u, v) ↦ s!"{u},{v}")
  s!"<polyline points='{coordinates}' fill='none' stroke='{color}' stroke-width='1.8' " ++
    "stroke-linejoin='round' stroke-opacity='.62'/>\n" ++
    String.join (points.map fun (u, v) ↦ circle u v 2.4 color navy 0.55)

private def cross (x y : ℕ) : String :=
  line s!"M{x - 4} {y}h8m-4 -4v8" "#70869b"

private def pattern (x y : ℕ) (i : Fin (5 / 2)) (b : Bool) : String :=
  let r := codeRow i b
  let cx := x + 152
  let cy := y + 144
  let (a, d) := screen cx cy (linePt Five.pointE (-1) 0)
  let (e, f) := screen cx cy (linePt Five.pointE 1 0)
  rect x y 304 298 10 field "#29455b" ++
  label (x + 17) (y + 31) s!"Start {start r}" ice 19 700 ++
  label (x + 287) (y + 31) s!"Row {r.val}" ice 18 400 "end" ++
  line s!"M{a} {d}L{e} {f}" "#a1b4c4" 1 "stroke-dasharray='3 4'" ++
  cross (cx - 51) cy ++ cross (cx + 51) cy ++
  String.join ((List.finRange 5).map fun j ↦ excursion cx cy (tap r j)) ++
  line s!"M{x + 17} {y + 251}h270" "#35516a" ++
  String.join ((List.finRange 5).map fun j ↦
    let x' := x + 35 + 58 * j.val
    let read := PatternSynthesis.row r j
    label x' (y + 282) (bit read) (routeColor read) 22 700 "middle"
      "font-family='Menlo,DejaVu Sans Mono,monospace'")

private def orbitPanel : String :=
  label 42 57 "FIVEFOLD RETURN PATH" mint 17 700 "start" "letter-spacing='2'" ++
  label 42 109 "One path, four patterns" "white" 43 700 ++
  label 42 152 "Phase zero · 32 returns · taps +0, +5, +10, +15, +20" ice 22 ++
  label 194 202 "Logical |0⟩" "white" 24 700 "middle" ++
  label 524 202 "Logical |1⟩" "white" 24 700 "middle" ++
  pattern 42 220 0 false ++ pattern 372 220 1 false ++
  label 194 548 "+" ice 26 400 "middle" ++ label 524 548 "+" ice 26 400 "middle" ++
  pattern 42 564 0 true ++ pattern 372 564 1 true ++
  circle 48 901 5 gold ++ label 63 908 "0 · five-turn return" ice 19 ++
  circle 352 901 5 mint ++ label 367 908 "1 · six-turn return" ice 19 ++
  label 42 945 "Each column is a coherent pair with amplitudes 1/√2." ice 21 ++
  label 42 976 "Lines join turn endpoints. Crosses mark disk centres." ice 19

private def pairWords (s : Finset (Fin 5)) (i : Fin (5 / 2)) (lost : Bool) : String :=
  let wordAt := fun b ↦ if lost then (projection s i b).1 else (projection s i b).2
  wordAt false ++ " / " ++ wordAt true

private def register (x y : ℕ) (s : Finset (Fin 5)) : String :=
  let nodeX := fun j : Fin 5 ↦ x + 17 + 40 * j.val
  rect x (y - 15) 74 30 6 "#e9edf5" ++ rect (x + 80) (y - 15) 114 30 6 "#e3f0ed" ++
  String.join ((List.finRange 5).map fun j ↦
    let lost := j ∈ s
    (if lost then circle (nodeX j).toFloat y.toFloat 12 red else "") ++
      label (nodeX j) (y + 5) (toString j.val) (if lost then "#fff" else ink) 16 700 "middle")

private def lossCard (x y : ℕ) (k : Fin 4) : String :=
  let s := losses k
  let good := k.val % 2 == 0
  let sign := if good then teal else red
  let sites := (List.finRange 5).filter (· ∈ s)
  let pair := String.intercalate ", " (sites.map fun j ↦ toString j.val)
  let (claim, explanation) :=
    if good then
      ("Every survivor word is distinct.",
        "The erased state is identical for all inputs.")
    else if k = 1 then
      ("Same 00/11 probabilities for |0⟩ and |1⟩.", "The lost qubits distinguish |+⟩ from |−⟩.")
    else
      ("The lost bits agree for |0⟩ and differ for |1⟩.",
        "Their parity reveals the logical basis bit.")
  rect x y 397 268 10 (if good then "#f6faf9" else "#fdf9f7") rule ++
  register (x + 14) (y + 37) s ++
  label (x + 379) (y + 43) s!"Erase {pair}" ink 19 700 "end" ++
  label (x + 17) (y + 84) (if good then "RECOVERABLE" else if k = 1 then "PHASE LEAK"
    else "LOGICAL BASIS LEAK") sign 18 700 "start" "letter-spacing='1'" ++
  line s!"M{x + 16} {y + 100}h365" rule ++
  label (x + 17) (y + 125) "Input" slate 17 700 ++
  label (x + 113) (y + 125) "Erased words" slate 17 700 ++
  label (x + 251) (y + 125) "Survivor words" slate 17 700 ++
  (if k = 1 then rect (x + 243) (y + 134) 136 57 5 "#f2e2da"
    else if k = 3 then rect (x + 105) (y + 134) 105 57 5 "#f2e2da" else "") ++
  String.join ((List.finRange (5 / 2)).map fun i ↦
    let rowY := y + 154 + 29 * i.val
    label (x + 19) rowY s!"|{i.val}⟩" ink 20 700 ++
    mono (x + 113) rowY (pairWords s i true) ink 19 ++
    mono (x + 251) rowY (pairWords s i false) ink 19) ++
  label (x + 17) (y + 222) claim ink 17 ++ label (x + 17) (y + 247) explanation ink 17

private def proofPanel : String :=
  label 762 57 "EXACT RECOVERY" teal 17 700 "start" "letter-spacing='2'" ++
  label 762 109 "Equal gaps, different erasures" ink 43 700 ++
  label 762 152 "On these ten rows, one qubit is optimal for known single-site losses." slate 22 ++
  rect 762 173 18 17 4 "#e9edf5" ++ label 789 187 "Block {0, 1}" slate 17 ++
  rect 928 173 18 17 4 "#e3f0ed" ++ label 955 187 "Block {2, 3, 4}" slate 17 ++
  circle 1131 180 8 red ++ label 1147 187 "Erased site" slate 17 ++
  label 762 233 "GAP 1  ·  ADJACENT IN REGISTER" ink 18 700 "start" "letter-spacing='1.05'" ++
  lossCard 762 247 0 ++ lossCard 1177 247 1 ++
  label 762 557 "GAP 2  ·  SEPARATED IN REGISTER" ink 18 700 "start" "letter-spacing='1.05'" ++
  lossCard 762 571 2 ++ lossCard 1177 571 3 ++
  line "M762 870H1574" rule ++
  label 762 910 "Gap is |j − k| in the sampled register." ink 22 700 ++
  label 762 945 "Register neighbours are successive taps five returns apart." slate 20 ++
  label 762 975 "The planar positions on the left use the actual disk coordinates." slate 20

private def svg : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' width='1616' height='1012' viewBox='0 0 1616 1012' " ++
  "font-family='Helvetica,Arial,sans-serif' role='img' aria-labelledby='title desc'>\n" ++
  "<title id='title'>Four fivefold patterns and two matched erasure comparisons</title>\n" ++
  "<desc id='desc'>A 32-return path at phase zero supplies the four encoder rows 00000, 11111, " ++
  "11000 and 00111, drawn as exact fivefold return trajectories with rounded coordinates. " ++
  "In the sampled register erasing sites 2 and 3 or sites 2 and 4 admits recovery. " ++
  "The matched " ++
  "loss of sites 0 and 1 distinguishes the logical plus and minus states. Losing sites 0 and 2 " ++
  "reveals the logical computational basis bit.</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6.2 Sol -->\n" ++
  rect 0 0 1616 1012 0 "#fff" ++ rect 0 0 718 1012 0 navy ++ orbitPanel ++ proofPanel ++ "</svg>\n"

#print axioms displayed_projections

def render (check : Bool) : IO Unit := do
  let path := "notes/figures/tiling/capacity.svg"
  if check then
    unless (← IO.FS.readBinFile path) == svg.toUTF8 do
      throw (IO.userError s!"{path} differs from its replay")
    IO.println s!"Verified {path}"
  else
    IO.FS.writeFile path svg

end CapacityPlate

def main : List String → IO Unit
  | ["--plate"] => CapacityPlate.render false
  | ["--check"] => CapacityPlate.render true
  | _ => throw (IO.userError "Use CapacityPlate.lean --plate or --check")

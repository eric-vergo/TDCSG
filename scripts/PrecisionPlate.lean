/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Fourteen fivefold prefixes and eight projections of a wall -/

open TDCSG TDCSG.Suspension TDCSG.Five TDCSG.Five.Cyc TDCSG.CriticalRadius TDCSG.ThinWall
open Metric Set MeasureTheory
open scoped ENNReal goldenRatio

namespace PrecisionPlate

local notation "R" => criticalRadius 5

/-- In display order, including the empty prefix. -/
def prefixes : List (List Letter) := ([word₁, word₂, word₃].flatMap List.inits).eraseDups

/-- Retain the proper prefixes of the third word, the inverse left turn
and the first four letters of the second word. -/
def tests : List (List Letter) :=
  prefixes.filter fun u ↦ u = word₁.take 1 || u = word₂.take 4 ||
    (u <+: word₃ && u.length < 6)

theorem prefix_data :
    prefixes.toFinset = chordPrefixes ∧ prefixes.length = 14 ∧ chordPrefixes.card = 14 ∧
    tests.length = 8 ∧ tests.toFinset.card = 8 ∧ tests.toFinset ⊆ chordPrefixes := by
  rw [show chordPrefixes = ([word₁, word₂, word₃].toFinset.biUnion fun w ↦ w.inits.toFinset)
    from rfl]
  decide +kernel

/-- An exact input offset in chord units, with its representative word. -/
def reduce (u : List Letter) : List Letter × ℤ × ℤ :=
  if u = word₁ || u = word₂ then ([], -2, 2)
  else if u = word₃ then ([], -4, 2)
  else if u ∈ tests then (u, 0, 0)
  else (word₃.take (u.length + 1), 2, 0)

/-- The two input sites determine the affine motion. -/
theorem table : ∀ u ∈ prefixes, (reduce u).1 ∈ tests ∧
    ∀ i ∈ [0, 1], pentagon.run u (linePt pointE i 0) =
      pentagon.run (reduce u).1 (linePt pointE (i + (reduce u).2.1) (reduce u).2.2) := by
  decide +kernel

theorem reduce_eq {u : List Letter} (hu : u ∈ prefixes) (z : ℂ) :
    globalWord 5 u z = globalWord 5 (reduce u).1
      (z + fiveChord.point ((reduce u).2.1 + (reduce u).2.2 * φ)) := by
  have h := (table u hu).2
  generalize reduce u = a at h ⊢
  obtain ⟨v, p, q⟩ := a
  let t := (p : ℝ) + q * φ
  change globalWord 5 u z = globalWord 5 v (z + fiveChord.point t)
  have he (i : ℤ) (hi : i ∈ [0, 1]) :
      globalWord 5 u (i * fiveChord.dir) =
        globalWord 5 v (i * fiveChord.dir + fiveChord.point t) := by
    have hh := congrArg embed (h i hi)
    rw [pentagon_isSound.embed_run, pentagon_isSound.embed_run, embed_linePt, embed_linePt] at hh
    change globalWord 5 u (i * embed pointE) = globalWord 5 v
      (i * embed pointE + (t : ℂ) * embed pointE)
    simpa [t, add_mul, add_assoc] using hh
  obtain ⟨j, b, -, hj⟩ := Five.globalWord_form u
  obtain ⟨k, c, -, hk⟩ := Five.globalWord_form v
  have h₀ := he 0 (by simp)
  have h₁ := he 1 (by simp)
  simp only [hj, hk, Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add] at h₀ h₁
  have heq : zeta ^ j = zeta ^ k := by
    apply mul_right_cancel₀ fiveChord.dir_ne
    linear_combination h₁ - h₀
  rw [hj, hk, heq]
  rw [heq] at h₀
  linear_combination h₀

noncomputable def unit : ℂ := fiveChord.dir / ‖fiveChord.dir‖

theorem norm_unit : ‖unit‖ = 1 := by
  rw [unit, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr fiveChord.dir_ne)]

noncomputable def shift (s : ℝ) : ℂ := (s : ℂ) * Complex.I * unit

/-- Undo the prefix, then measure signed displacement normal to the chord. -/
noncomputable def height (u : List Letter) (z : ℂ) : ℝ :=
  (globalWord 5 (u.reverse.map Family.inverseLetter) z / unit).im

theorem height_lipschitz (u : List Letter) : LipschitzWith 1 (height u) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [NNReal.coe_one, one_mul, Real.dist_eq, height, height, ← Complex.sub_im]
  refine (Complex.abs_im_le_norm _).trans_eq ?_
  rw [← sub_div, norm_div, norm_unit, div_one, ← dist_eq_norm, (isometry_five_word _).dist_eq]

theorem frame_read (u : List Letter) (s q : ℝ) :
    globalWord 5 (u.reverse.map Family.inverseLetter)
      (globalWord 5 u (shift s + fiveChord.point q)) / unit =
      s * Complex.I + q * (‖fiveChord.dir‖ : ℂ) := by
  have hu : unit ≠ 0 := by simp [← norm_ne_zero_iff, norm_unit]
  have he : fiveChord.point q = (q : ℂ) * ‖fiveChord.dir‖ * unit := by
    have hd := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr fiveChord.dir_ne)
    rw [Chord.point, Complex.real_smul, unit]
    field_simp
  rw [Family.globalWord_reverse_inverse, shift, he, ← add_mul, mul_div_cancel_right₀ _ hu]

theorem height_read (u : List Letter) (s q : ℝ) :
    height u (globalWord 5 u (shift s + fiveChord.point q)) = s := by
  rw [height, frame_read]
  simp

/-- Each shift height must occur in at least one of the eight projections. -/
theorem height_cover {r : ℝ} {x : ℂ} {S D : Set ℂ} (hr : R < r)
    (hx : x ∈ S) (hi : (orbit 5 5 r r x).Infinite) (hc : IsClosed D) (hs : Suppresses r S D) :
    Icc (-(r - R)) (r - R) ⊆ ⋃ u ∈ tests.toFinset, height u '' D := by
  intro s h
  have hm : shift s ∈ closedBall 0 (r - R) := by
    simpa [mem_closedBall, shift, norm_unit, Real.norm_eq_abs] using (abs_le.mpr h)
  obtain ⟨u, hu, q, -, hD⟩ := mem_iUnion₂.mp
    (closedBall_subset_badShifts hr hi hc (suppresses_iff.mp hs x hx) hm)
  have hp := List.mem_toFinset.mp (prefix_data.1.symm ▸ hu)
  have hv := (table u hp).1
  rw [reduce_eq hp, add_assoc, Chord.point, Chord.point, ← add_smul] at hD
  exact mem_iUnion₂.mpr ⟨_, List.mem_toFinset.mpr hv, _, hD, height_read _ s _⟩

/-- A global lower bound counting projections instead of prefix words. -/
theorem eight_test_cost {r : ℝ} {x : ℂ} {S : Set ℂ} (hr : R < r)
    (hx : x ∈ S) (hi : (orbit 5 5 r r x).Infinite) :
    ENNReal.ofReal (2 * (r - R)) / 8 ≤ cost r S := by
  refine le_iInf₂ fun D h ↦ ?_
  have hm (u : List Letter) : volume (height u '' D) ≤ μH[1] D := by
    simpa [hausdorffMeasure_real] using (height_lipschitz u).hausdorffMeasure_image_le zero_le_one D
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num), mul_comm (μH[1] D),
    show 2 * (r - R) = (r - R) - -(r - R) by ring, ← Real.volume_Icc]
  refine (measure_mono (height_cover hr hx hi h.1 h.2)).trans
    ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun u _ ↦ hm u).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, prefix_data.2.2.2.2.1]
  norm_num

/-- Even this countable orbit forces a positive infimum. -/
theorem one_above :
    (orbit 5 5 (R + 1) (R + 1) 0).Countable ∧ 1 / 4 ≤ cost (R + 1) {0} := by
  refine ⟨Supercritical.orbit_countable .., ?_⟩
  have h := eight_test_cost (lt_add_one R) (mem_singleton (0 : ℂ))
    (Supercritical.five_critical_coexistence.1.mono
      (orbit_mono 5 5 (lt_add_one R).le (lt_add_one R).le 0))
  rw [add_sub_cancel_left, mul_one] at h
  norm_num at h
  refine le_trans ?_ h
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num), div_eq_mul_inv, mul_right_comm,
    ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
  norm_num

/-- The two segments in the proof panel abut for every shift. -/
theorem abutting (s t : ℝ) :
    globalWord 5 (word₁.take 2) (shift s + fiveChord.point t) =
      globalWord 5 (word₃.take 3) (shift s + fiveChord.point (t + 2)) := by
  rw [reduce_eq (u := word₁.take 2) (by decide),
    show reduce (word₁.take 2) = (word₃.take 3, 2, 0) by decide]
  simp [Chord.point, add_smul, add_assoc]

/-- Coordinates of both segments in the same frame. Each half has width twice
the norm of the chord vector. -/
theorem pair_frame (s t : ℝ) :
    let a := word₃.take 3
    let xy := fun z ↦ globalWord 5 (a.reverse.map Family.inverseLetter) z / unit
    let z := shift s + fiveChord.point t
    xy (globalWord 5 a z) = s * Complex.I + t * (‖fiveChord.dir‖ : ℂ) ∧
    xy (globalWord 5 (word₁.take 2) z) =
      s * Complex.I + (t + 2) * (‖fiveChord.dir‖ : ℂ) := by
  dsimp only
  rw [abutting, frame_read, frame_read]
  simp

/-- On the entire input chord both inverse left turns are legal. -/
theorem inverse_left {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    WordValid 5 R (word₁.take 2) (fiveChord.point t) (fiveChord.point t) := by
  have h := pentagon_isSound.wordValid_of_valid
    (w := word₁.take 2) (P := linePt pointE (-1) 0) (Q := linePt pointE 1 0)
    (by decide) (r := R) (by simp [criticalRadius_five, pentagon])
  apply Family.wordValid_self_of_mem_segment h
  have hm := mem_image_of_mem (LinearMap.toSpanSingleton ℝ ℂ fiveChord.dir).toAffineMap ht
  rw [← segment_eq_Icc (ht.1.trans ht.2), image_segment] at hm
  change fiveChord.point t ∈ segment ℝ ((-1 : ℝ) • pointE.embed) ((1 : ℝ) • pointE.embed) at hm
  simpa [embed_linePt] using hm

/-- Exact sites for the input chord, the global images and the highlighted branch. -/
def site (u : List Letter) (p q : ℤ) := pentagon.run u (linePt pointE p q)

theorem site_eq (u : List Letter) (p q : ℤ) :
    (site u p q).embed = globalWord 5 u (fiveChord.point (p + q * φ)) := by
  rw [site, pentagon_isSound.embed_run, embed_linePt, Chord.point, Complex.real_smul]
  rfl

/-- On the third branch its initial three letters really are active. -/
theorem highlighted {t : ℝ} (ht : t ∈ Icc fiveChord.cut 1) :
    applyWord 5 R (word₃.take 3) (fiveChord.point t) =
      globalWord 5 (word₃.take 3) (fiveChord.point t) := by
  apply IntervalWalk.applyWord_eq_globalWord_of_valid
  refine ((Family.wordValid_append_iff _ (word₃.drop 3) _).mp ?_).1
  rw [List.take_append_drop]
  exact fiveChord.right.valid_at ht

/-- The second letter already misses its disk at the opposite endpoint. -/
theorem outside_branch :
    ¬ WordValid 5 R (word₃.take 3) (fiveChord.point (-1)) (fiveChord.point (-1)) := by
  intro h
  have hm : globalWord 5 [.a] (fiveChord.point (-1)) ∈ closedBall Letter.b.center R :=
    h.2.2.1
  have he : (site [.a] (-1) 0).embed = globalWord 5 [.a] (fiveChord.point (-1)) := by
    simp [site_eq]
  rw [← he, ← embed_center, mem_closedBall, dist_eq_norm, ← embed_sub] at hm
  let d := site [.a] (-1) 0 - center .b
  have hs := norm_embed_sq (v := d) (by decide +revert) (by decide +revert)
  rw [show d.mul d.conj = ⟨17, 0, 7, 7⟩ by unfold d; decide] at hs
  norm_num at hs
  have hr : R ^ 2 = 3 + φ := by rw [criticalRadius_five, Real.sq_sqrt (by positivity)]
  have hh := pow_le_pow_left₀ (norm_nonneg _) hm 2
  change ‖d.embed‖ ^ 2 ≤ _ at hh
  nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]

private def expand (qs : List Cyc) : List Cyc :=
  (qs ++ qs.flatMap fun z ↦
    ([Letter.a, .aInv, .b, .bInv].filter fun l ↦ memCheckAt 3 1 (center l) z).map
      fun l ↦ pentagon.step l z).eraseDups

/-- A finite expansion using only successful disk tests at the critical radius. -/
def cloud : ℕ → List Cyc
  | 0 => [linePt pointE 0 0]
  | n + 1 => expand (cloud n)

theorem cloud_mem (n : ℕ) : ∀ q ∈ cloud n, q.embed ∈ orbit 5 5 R R 0 := by
  induction n with
  | zero =>
    simp only [cloud, List.mem_singleton, forall_eq, embed_linePt]
    simpa using (mem_orbit_self 5 5 R R 0)
  | succ n ih =>
    intro q h
    rw [cloud, expand, List.mem_eraseDups, List.mem_append] at h
    rcases h with h | h
    · exact ih q h
    obtain ⟨z, hz, hw⟩ := List.mem_flatMap.mp h
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hw
    have hm := mem_closedBall_of_memCheckAt (List.mem_filter.mp hl).2
      (r := R) (by simp [criticalRadius_five])
    rw [embed_center] at hm
    rw [pentagon_isSound.embed_step, ← Letter.perm_apply_of_mem hm]
    exact applyWord_mem_orbit [l] (ih z hz)

#print axioms frame_read
#print axioms pair_frame
#print axioms inverse_left
#print axioms prefix_data
#print axioms table
#print axioms reduce_eq
#print axioms height_read
#print axioms height_lipschitz
#print axioms height_cover
#print axioms eight_test_cost
#print axioms one_above
#print axioms abutting
#print axioms site_eq
#print axioms highlighted
#print axioms outside_branch
#print axioms cloud_mem

namespace Drawing

private def navy := "#081629"
private def cloudBlue := "#bde4ff"
private def ice := "#c6d9ed"
private def gold := "#ffd26b"
private def cyan := "#56ede2"
private def purple := "#c2afff"
private def ink := "#13273e"
private def slate := "#41596e"
private def teal := "#00796f"
private def violet := "#6245ae"
private def coral := "#c63f27"

private def label (x y : ℤ) (value color : String) (size : ℕ := 20)
    (weight : ℕ := 400) (anchor : String := "start") : String :=
  s!"<text x='{x}' y='{y}' font-size='{size}' fill='{color}' font-weight='{weight}' " ++
    s!"text-anchor='{anchor}'>{value}</text>\n"

private def line (d stroke : String) (width : String := "1") (attrs : String := "") : String :=
  s!"<path d='{d}' fill='none' stroke='{stroke}' stroke-width='{width}' {attrs}/>\n"

private def dot (x y : ℤ) (r color : String) (attrs : String := "") : String :=
  s!"<circle cx='{x}' cy='{y}' r='{r}' fill='{color}' {attrs}/>\n"

private def plot (z : Cyc) : ℤ × ℤ :=
  let re := 100000000 * z.c0 + 30901699 * z.c1 - 80901699 * (z.c2 + z.c3)
  let im := 95105652 * z.c1 + 58778525 * (z.c2 - z.c3)
  (445 + (116 * re + 50000000) / 100000000, 476 + (-116 * im + 50000000) / 100000000)

private def segment (a b : Cyc) (color width : String) (attrs : String := "") : String :=
  let (x, y) := plot a
  let (u, v) := plot b
  line s!"M{x} {y}L{u} {v}" color width attrs

private def mark (z : Cyc) (color radius : String) (attrs : String := "") : String :=
  let (x, y) := plot z
  dot x y radius color attrs

private def disk (c : Cyc) : String :=
  let (x, y) := plot c
  dot x y "249.28" "url(#disk)" "stroke='#6092b0' stroke-width='1.5'" ++
    line s!"M{x-7} {y}h14M{x} {y-7}v14" ice "2"

private def field : String :=
  disk left ++ disk right ++
  "<g opacity='.83'>\n" ++
  String.join ((cloud 24).map fun z ↦ mark z cloudBlue "2.3") ++ "</g>\n"

private def full (u : List Letter) (color width : String) (attrs : String := "") : String :=
  segment (site u (-1) 0) (site u 1 0) color width attrs

private def overlays : String :=
  let a := word₃.take 3
  let b := word₁.take 2
  let join := site a 1 0
  let cut := site a 3 (-2)
  let first := site a (-1) 0
  let last := site b 1 0
  let ring := "stroke='#081629' stroke-width='2.5'"
  let dash := "stroke-dasharray='8 5'"
  String.join (prefixes.map fun u ↦ full u "#82accc" "2.6" dash) ++
    full [] navy "10" ++ full [] gold "5" ++
    mark pointE gold "7" ring ++ mark (site [] (-1) 0) gold "7" ring ++
    full a navy "10" ++ full b navy "10" ++
    full b purple "5" ++ full a cyan "4" dash ++ segment join cut cyan "6" ++
    mark cut cyan "6" ring ++ mark first navy "5" "stroke='#56ede2' stroke-width='3'" ++
    mark last navy "5" "stroke='#c2afff' stroke-width='3'" ++ mark join "white" "7" ring ++
    mark (site [] 0 0) gold "4" ring

private def callouts : String :=
  let (x, y) := plot (site (word₁.take 2) 1 0)
  let (u, v) := plot (site (word₃.take 3) (-1) 0)
  let (p, q) := plot pointE
  line s!"M{x-4} {y-7}l-32 -54h-26" purple "1.6" ++ label 46 295 "AA" purple 23 700 ++
  line s!"M{u+7} {v+4}l128 78h67" cyan "1.6" ++ label 826 605 "aba" cyan 23 700 "end" ++
  line s!"M{p+5} {q-6}l139 -177h96" gold "1.6" ++
  label 814 244 "Chord" gold 22 700 "end"

private def pattern : String :=
  "<rect width='890' height='1050' fill='#081629'/>\n" ++
  label 46 54 "FIVEFOLD ROTATIONS     /     CRITICAL RADIUS  R" cyan 17 700 ++
  label 44 109 "One chord, fourteen prefixes" "white" 44 700 ++
  label 46 148 "Each prefix acts on the gold chord without checking the disks." ice 21 ++
  field ++ overlays ++ callouts ++
  label 474 804 "a and b turn the left and right disks." ice 19 ++
  label 474 834 "Capitals reverse the clockwise turns." ice 19 ++
  line "M46 908H844" "#375672" "1.5" ++
  dot 60 949 "4" cloudBlue ++ label 91 956 "Orbit of zero · up to 24 turns" ice ++
  line "M46 997h30" "#82accc" "3" "stroke-dasharray='8 5'" ++
  label 91 1004 "Other global images" ice ++
  line "M473 949h30" cyan "5" ++ label 517 956 "aba on the legal third branch" ice ++
  dot 488 997 "6" "white" ++ label 517 1004 "Shared endpoint of aba and AA" ice

private def pair : String :=
  label 1169 216 "aba" teal 24 700 "middle" ++ label 1441 216 "AA" violet 24 700 "middle" ++
  label 959 216 "Shift" ink 19 700 ++
  "<rect x='1033' y='238' width='272' height='232' fill='#eaf8f6'/>\n" ++
  "<rect x='1305' y='238' width='272' height='232' fill='#f3effd'/>\n" ++
  line "M1004 238V470" slate "1.7" ++ line "M1305 238V470" ink "1.5" ++
  String.join ((List.range 9).map fun k ↦
    let y := 470 - 29 * (k : ℤ)
    let w := if k = 4 then "4" else "1.5"
    line s!"M998 {y}h12" slate "1.5" ++ line s!"M1033 {y}h272" teal w ++
    line s!"M1305 {y}h272" violet w ++ dot 1305 y "4.6" ink) ++
  label 986 245 "+1" slate 19 400 "end" ++ label 986 361 "0" slate 19 400 "end" ++
  label 986 477 "−1" slate 19 400 "end" ++
  line "M1004 296H1475" coral "2.2" "stroke-dasharray='5 5'" ++
  dot 1004 296 "5" coral ++ label 986 302 "½" coral 20 700 "end" ++
  dot 1475 296 "8" coral "stroke='white' stroke-width='2'" ++
  line "M1475 307l38 188" coral "1.6" ++ label 1523 520 "Example hit" coral 19 700 "end" ++
  label 1033 520 "Both segments give the same height." slate 19

private def proof : String :=
  label 937 54 "CLOSED WALLS     /     ONE UNIT ABOVE  R" teal 17 700 ++
  label 935 109 "Eight projections of a wall" ink 44 700 ++
  label 937 148 "Rotate the pair, then shift it along the perpendicular axis." slate 21 ++
  pair ++ line "M937 554H1584" "#cedae1" "1.5" ++
  label 937 600 "Why every shift needs a hit" ink 27 700 ++
  label 937 639 "Assume a closed wall leaves only finite components in" slate 21 ++
  label 937 669 "the orbit of zero. If every prefix missed it at one shift," slate 21 ++
  label 937 699 "a nearby orbit point could trace a dense walk on a chord." slate 21 ++
  label 937 757 "Why fourteen becomes eight" ink 27 700 ++
  label 937 795 "A hit anywhere on a row projects to its shift height." slate 21 ++
  label 937 825 "Three pairs share readings. All three complete returns" slate 21 ++
  label 937 855 "share a reading with the empty prefix. Projections" slate 21 ++
  label 937 885 "cannot add length. Together they cover [−1, 1]." slate 21 ++
  "<rect x='937' y='919' width='647' height='102' fill='#eaf8f6'/>\n" ++
  label 959 961 "8 × wall length ≥ 2" teal 30 700 ++
  label 959 998 "The countable orbit of zero forces at least ¼ unit of length." ink 20

def svg : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' width='1632' height='1050' viewBox='0 0 1632 1050' " ++
  "font-family='Helvetica,Arial,sans-serif' role='img' aria-labelledby='title desc'>\n" ++
  "<title id='title'>Eight projections of a fivefold wall</title>\n" ++
  "<desc id='desc'>Points in the orbit of zero at the critical radius appear behind the " ++
  "fourteen prefix images of the gold chord. Two images meet end to end. At radius one " ++
  "above criticality the pair gives a single shift reading. Eight projections must cover " ++
  "an interval of length two if a closed wall leaves only finite components.</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6.3 Astra -->\n" ++
  "<defs><radialGradient id='disk'><stop stop-color='#104260' stop-opacity='.50'/>" ++
  "<stop offset='1' stop-color='#14334b' stop-opacity='.58'/></radialGradient></defs>\n" ++
  "<rect width='1632' height='1050' fill='white'/>\n" ++ pattern ++ proof ++ "</svg>\n"

end Drawing

def run (args : List String) : IO Unit := do
  let path := "notes/figures/tiling/precision-plate.svg"
  match args with
  | ["--plate"] => IO.FS.writeFile path Drawing.svg
  | ["--check"] =>
    unless (← IO.FS.readBinFile path) == Drawing.svg.toUTF8 do
      throw (IO.userError s!"{path} differs from its replay")
    IO.println s!"Verified {path}"
  | _ => throw (IO.userError "Use PrecisionPlate.lean --plate or --check")

end PrecisionPlate

def main : List String → IO Unit := PrecisionPlate.run

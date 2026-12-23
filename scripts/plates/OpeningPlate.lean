/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Walls.TargetTree
import TDCSG.Smoothing.DriftBands

/-!
# Fivefold opening and smooth drift bands

Run `lake env lean --run scripts/plates/OpeningPlate.lean --plate` to draw both plates.
The `--check` mode replays the finite data and compares the SVGs byte for byte.
-/

namespace OpeningPlate

open TDCSG TDCSG.Five TDCSG.Five.Cyc TDCSG.CriticalRadius TDCSG.Walls.PinGerm
open TDCSG.Physics.HiddenLocation.Crop (origin)
open TDCSG.Smoothing.DriftBands TDCSG.Smoothing.DriftIndices
open scoped goldenRatio

/-- The raw cyclotomic coordinate of `physical q`, in disk units. -/
private def raw (q : Cyc) : Cyc := q - q.mulZeta

private theorem embed_raw (q : Cyc) : embed (raw q) = physical q := embed_sub _ _

private def pinSite : Cyc := raw (targetPoint pin)

private def gateSite : Cyc := pentagon.run (escapeWord.take 6) pinSite

private def exitSite : Cyc := pentagon.step .aInv gateSite

private def forward : List Letter := [.a, .b]

private def letters : List Letter := [.a, .aInv, .b, .bInv]

private def cheap (q : Cyc) (l : Letter) : Bool :=
  memCheckAt 610 0 origin ((10 : ℤ) • (q - center l))

private def expand (qs : List Cyc) : List Cyc :=
  (qs ++ qs.flatMap (fun q ↦ (letters.filter (cheap q)).map (fun l ↦ pentagon.step l q))).eraseDups

private def sites : List Cyc := (expand^[6]) [pinSite]

private def squared (q : Cyc) : Cyc := q.mul q.conj

private def contacts : List (Cyc × Letter) :=
  sites.flatMap fun q ↦ forward.filterMap fun l ↦
    if squared (q - center l) = ⟨14753, 0, 9114, 9114⟩ then some (q, l) else none

set_option maxRecDepth 4096 in
theorem site_data :
    sites.length = 40 ∧ expand sites = sites ∧ contacts = [(gateSite, .a)] ∧
      gateSite = raw ⟨39, -17, 34, 6⟩ ∧ exitSite ∉ sites ∧
      escapeWord[6]? = some .aInv ∧ pentagon.run escapeWord pinSite = origin := by
  decide +kernel

private theorem cheap_mem {q : Cyc} {l : Letter} (h : cheap q l) :
    embed q ∈ Metric.closedBall l.center (62 / 25) := by
  have hzero : embed origin = 0 := by simp [embed, origin]
  have hm := mem_closedBall_of_memCheckAt h (r := √(610 : ℝ)) (by simp)
  rw [hzero, Metric.mem_closedBall, dist_zero_right, embed_smul, embed_sub, embed_center,
    norm_mul, ← dist_eq_norm] at hm
  norm_num at hm
  have hu : √(610 : ℝ) ≤ 124 / 5 := by rw [Real.sqrt_le_iff]; norm_num
  exact Metric.mem_closedBall.mpr (by linarith)

private theorem expand_mem {qs : List Cyc}
    (hq : ∀ q ∈ qs, embed q ∈ TDCSG.orbit 5 5 (62 / 25) (62 / 25) y) :
    ∀ q ∈ expand qs, embed q ∈ TDCSG.orbit 5 5 (62 / 25) (62 / 25) y := by
  intro q h
  rw [expand, List.mem_eraseDups, List.mem_append] at h
  rcases h with h | h
  · exact hq q h
  obtain ⟨z, hz, hw⟩ := List.mem_flatMap.mp h
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hw
  rw [pentagon_isSound.embed_step, ← Letter.perm_apply_of_mem
    (cheap_mem (List.mem_filter.mp hl).2)]
  exact applyWord_mem_orbit [l] (hq z hz)

private theorem site_reachable {q : Cyc} (hq : q ∈ sites) : embed q ∈ strictOrbit 5 R y := by
  have hbase : ∀ q ∈ [pinSite], embed q ∈ TDCSG.orbit 5 5 (62 / 25) (62 / 25) y := by
    intro z hz
    simp only [List.mem_singleton] at hz
    subst z
    rw [pinSite, embed_raw, ← y]
    exact TDCSG.mem_orbit_self _ _ _ _ _
  have h₁ : ∀ n : ℕ, ∀ q ∈ (expand^[n]) [pinSite],
      embed q ∈ TDCSG.orbit 5 5 (62 / 25) (62 / 25) y := by
    intro n
    induction n with
    | zero => exact hbase
    | succ n ih => rw [Function.iterate_succ_apply']; exact expand_mem ih
  exact ⟨_, by linarith [R_bounds.1], h₁ 6 q hq⟩

/-- Use a certified positive lower bound to distinguish the plotted addresses. -/
private def separated (a b : Cyc) : Bool :=
  let u := squared (a - b)
  nonnegCheck (100 * u.c0 - 1) (-100 * u.c2)

set_option maxRecDepth 4096 in
private theorem site_separated : sites.Pairwise (fun a b ↦ separated a b = true) := by
  decide +kernel

private theorem embed_ne_of_separated {a b : Cyc} (h : separated a b) : embed a ≠ embed b := by
  let x := a - b
  have hc1 : (x.mul x.conj).c1 = 0 := by
    simp only [mul, conj, mulZeta, add_def, smul_def]
    ring
  have hc3 : (x.mul x.conj).c3 = (x.mul x.conj).c2 := by
    simp only [mul, conj, mulZeta, add_def, smul_def]
    ring
  have hs := nonneg_of_nonnegCheck h
  change 0 ≤ ((100 * (x.mul x.conj).c0 - 1 : ℤ) : ℝ) +
    ((-100 * (x.mul x.conj).c2 : ℤ) : ℝ) * φ at hs
  push_cast at hs
  intro he
  have hz : ‖embed x‖ = 0 := by rw [show embed x = embed a - embed b from embed_sub _ _, he,
    sub_self, norm_zero]
  linarith [norm_embed_sq hc1 hc3, show ‖embed x‖ ^ 2 = 0 by rw [hz]; norm_num]

/-- The displayed sites exhaust the strict orbit at the threshold. -/
theorem sites_eq :
    {z | z ∈ sites.map embed} = strictOrbit 5 R y := by
  classical
  have hf : (strictOrbit 5 R y).Finite := by
    simpa [norm_v] using strictOrbit_finite (h := 0) (by norm_num)
  have hc : (strictOrbit 5 R y).ncard = 40 := by
    simpa [norm_v] using strictOrbit_ncard (h := 0) (by norm_num)
  have hd : (sites.map embed).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact site_separated.imp (fun h ↦ embed_ne_of_separated h)
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ hf
  · intro z hz
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
    exact site_reachable hq
  · rw [hc, ← List.coe_toFinset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hd,
      List.length_map, site_data.1]

/-- At the additional cut inside the 39-tick band, the long-clock languages first differ
at length 38. -/
theorem words_at_exception {L : ℕ} (hL : L ≤ 40) :
    SameWords (1 / 50) (24 / 925) L 4 ∧ SameWords (1 / 50) (24 / 925) L 8 ↔ L ≤ 37 := by
  rw [full_iff hL (by norm_num) (by norm_num)]
  norm_num [Matches]

theorem hits_at_exception : threshold (1 / 50) = 39 ∧ threshold (24 / 925) = 39 ∧
    (¬ ∃ x, long (1 / 50) x 0 = true ∧ long (1 / 50) x 37 = true) ∧
    (∃ x, long (24 / 925) x 0 = true ∧ long (24 / 925) x 37 = true) := by
  rw [long_pair (by norm_num) (by norm_num), long_pair (by norm_num) (by norm_num)]
  norm_num [threshold]

/-- The rational evaluator agrees with the real-valued cutoff on every rational drift. -/
private def cutoff (δ : ℚ) : ℕ :=
  if δ ≤ -24 / 275 then 30
  else if δ ≤ -24 / 475 then 33
  else if δ ≤ -8 / 225 then 37
  else if δ ≤ -24 / 875 then 38
  else if δ < 0 then 40
  else if δ = 0 then 37
  else if δ < 24 / 725 then 39
  else if δ < 8 / 175 then 37
  else if δ < 24 / 325 then 34
  else 31

theorem cutoff_eq (δ : ℚ) : cutoff δ = threshold ↑δ := by
  simp only [cutoff, threshold]
  rw [show (24 / 725 : ℝ) = ↑(24 / 725 : ℚ) by norm_num,
    show (8 / 175 : ℝ) = ↑(8 / 175 : ℚ) by norm_num,
    show (24 / 325 : ℝ) = ↑(24 / 325 : ℚ) by norm_num]
  norm_cast

open TDCSG.Smoothing.SlowResonance in
/-- Starting-phase intervals of the calibrated order-six clock, before clipping. -/
theorem long_phase {δ : ℝ} (hδ : |δ| ≤ 1) (x : ℝ) (i : ℕ) :
    long δ x i = true ↔
      ∃ k : ℤ, 8 * (k : ℝ) ≤ x + i * (1 + δ / 8) ∧
        x + i * (1 + δ / 8) ≤ 8 * (k : ℝ) + 72 / 25 := by
  rw [long, (logistic (w := 9 / 25) (by norm_num) (by norm_num) hδ 0 x).2]
  let t : ℝ := (x + i * (1 + δ / 8)) / 8
  change decide (Int.fract t ≤ 9 / 25) = true ↔ _
  rw [decide_eq_true_eq]
  have ht : 8 * t = x + i * (1 + δ / 8) := by dsimp [t]; ring
  rw [← ht]
  constructor
  · intro h
    refine ⟨⌊t⌋, ?_⟩
    rw [Int.fract] at h
    constructor <;> linarith [Int.floor_le t]
  · rintro ⟨k, hk, hu⟩
    have hf : Int.fract (t - k) = t - k :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [Int.fract_sub_intCast] at hf
    linarith

#print axioms long_phase
#print axioms site_data
#print axioms sites_eq
#print axioms annulusTargets_mem_orbit_iff
#print axioms annulusTargets_mem_strictOrbit_iff
#print axioms strictOrbit_contact_iff
#print axioms infinite_orbit_iff
#print axioms cutoff_eq
#print axioms full_iff
#print axioms classification
#print axioms words_at_exception
#print axioms hits_at_exception


private def navy := "#0b1d31"
private def ink := "#193045"
private def ice := "#bfd2e3"
private def mint := "#74e6dc"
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

private def frame (title desc body : String) : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' width='1600' height='940' " ++
  "viewBox='0 0 1600 940' font-family='Helvetica,Arial,sans-serif' " ++
  "role='img' aria-labelledby='title desc'>\n" ++
  s!"<title id='title'>{title}</title>\n<desc id='desc'>{desc}</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6.2 Sol -->\n" ++
  rect 0 0 1600 940 "white" ++ rect 0 0 760 940 navy ++ body ++ "</svg>\n"

private def header (light : Bool) (tag title subtitle : String) : String :=
  let x := if light then 812 else 48
  label x 52 tag (if light then teal else mint) 17 700 ++
  label x 100 title (if light then ink else "white") 38 700 ++
  label x 140 subtitle (if light then ink else ice) 21

/-- The drawing uses fixed rational approximations to the fifth roots of unity.
The integer coordinates are exact before rounding to pixels. -/
private def project (x y scale : ℤ) (q : Cyc) : ℤ × ℤ :=
  let re := 1000000 * q.c0 + 309017 * q.c1 - 809017 * (q.c2 + q.c3)
  let im := 951057 * q.c1 + 587785 * (q.c2 - q.c3)
  (x + (scale * re + 500000) / 1000000, y + (-scale * im + 500000) / 1000000)

private def segment (a b : ℤ × ℤ) : String := s!"M{a.1} {a.2}L{b.1} {b.2}"

private def targetDots (f : Cyc → ℤ × ℤ) : String := Id.run do
  let mut seen := [origin]
  let mut edges := ""
  let mut dots := ""
  for link in annulusTargetLinks do
    let q := raw (targetPoint link.target)
    let p := seen[link.parent]?.getD origin
    let (x, y) := f q
    edges := edges ++ path (segment (f p) (x, y)) "#79a7be" 1 "none" "opacity='.33'"
    dots := dots ++ circle x y 3 "#acd3e2"
    seen := q :: seen
  return edges ++ dots

private def annulus : String :=
  let f := project 380 475 213
  let (px, py) := f pinSite
  header false "FIVEFOLD DISK ROTATIONS   /   ANNULUS CERTIFICATE" "312 targets from one seed"
    "One signed word per link of the rooted tree." ++
  -- The chart rulers 13 and 22 become physical radii under multiplication by
  -- (13 − 8φ)(1 − ζ). Project the resulting circles at the same scale as the sites.
  circle 380 475 307 "#10273b" "stroke='#45647b' stroke-width='1' stroke-dasharray='5 7'" ++
  circle 380 475 181 navy "stroke='#45647b' stroke-width='1' stroke-dasharray='5 7'" ++
  targetDots f ++ circle 380 475 7 navy "stroke='#74e6dc' stroke-width='2'" ++
  rect 391 484 69 28 navy "rx='4' opacity='.88'" ++ label 396 504 "Seed 0" ice 18 700 ++
  circle px py 11 navy "stroke='#ffcc78' stroke-width='2'" ++ diamond px py 6 amber ++
  path s!"M{px+11} {py}h26l16 -16h22" amber ++
  rect (px+78) (py-31) 60 28 navy "rx='4' opacity='.88'" ++
  label (px+84) (py-11) "Pin y" amber 18 700 ++
  path "M48 809H712" "#45647b" ++
  circle 55 850 4 "#acd3e2" ++ label 71 857 "Prescribed target" ice 19 ++
  path "M298 850h28" "#79a7be" ++ label 340 857 "Word link" ice 19 ++
  label 48 895 "All 312 are reachable at R with closed disk tests." ice 21 700

private def strictEdges (f : Cyc → ℤ × ℤ) : String :=
  String.join (sites.flatMap fun q ↦ (forward.filter (cheap q)).map fun l ↦
    path (segment (f q) (f (pentagon.step l q))) "#91b4ba" 1 "none" "opacity='.35'")

private def rimDiagram : String :=
  let f := project 1184 440 102
  let (px, py) := f pinSite
  let (gx, gy) := f gateSite
  let (ex, ey) := f exitSite
  header true "STRICT ORBIT   /   CLOSED-BOUNDARY TURN" "The one rim opening"
    "At R = √(14753 − 9114φ) ≈ 2.498, where φ = (1 + √5)/2." ++
  circle 1082 440 255 "#e8f5f2" ++ circle 1286 440 255 "#e8eff6" "opacity='.68'" ++
  circle 1082 440 255 "none" "stroke='#74a9a3' stroke-width='1.6'" ++
  circle 1286 440 255 "none" "stroke='#91a8be' stroke-width='1.6'" ++
  path "M836 440H1532" rule 1 "none" "stroke-dasharray='4 6'" ++
  strictEdges f ++
  path (segment (1082, 440) (gx, gy)) "#bf8e60" 1 "none" "stroke-dasharray='5 5'" ++
  circle 1082 440 4 teal ++ circle 1286 440 4 "#426480" ++
  label 1082 469 "−1" ink 18 700 "middle" ++ label 1286 469 "+1" ink 18 700 "middle" ++
  circle 1184 440 6 "white" "stroke='#193045' stroke-width='1.5'" ++ label 1184 469 "0" ink 18 700 "middle" ++
  String.join (sites.map fun q ↦ let (x, y) := f q; circle x y 4 teal) ++
  "<defs><marker id='turn-tip' viewBox='0 0 10 10' refX='9' refY='5' markerWidth='6' " ++
  "markerHeight='6' orient='auto-start-reverse'><path d='M0 0L10 5L0 10Z' " ++
  s!"fill='{ochre}'/></marker></defs>\n" ++
  path s!"M{gx} {gy}A255 255 0 0 0 {ex} {ey}" ochre 2 "none" "marker-end='url(#turn-tip)'" ++
  circle px py 7 "white" "stroke='#006c65' stroke-width='2'" ++
  path s!"M{px-4} {py-6}l-20 -30h-17" teal ++
  label (px-48) (py-30) "Pin y" teal 19 700 "end" ++
  diamond gx gy 7 ochre ++
  path s!"M{gx+8} {gy+4}l21 22h62" ochre ++
  rect (gx+92) (gy+13) 156 29 "white" "rx='4' opacity='.92'" ++
  label (gx+99) (gy+33) "Left rim contact" ochre 19 700 ++
  path s!"M{ex+7} {ey-3}l18 -16h45" ochre ++
  rect (ex+70) (ey-32) 163 58 "white" "rx='4' opacity='.92'" ++
  label (ex+77) (ey-11) "First site outside" ochre 19 700 ++
  label (ex+77) (ey+14) "the strict orbit" ochre 19 ++
  label 1353 369 "7th turn" ochre 19 700 ++
  label 1353 394 "Inverse left" ochre 19 ++
  path "M812 746H1548" rule ++
  label 812 790 "Strict tests" teal 21 700 ++
  label 961 790 "Exactly 40 sites are reached from the pin." ink 21 ++
  label 812 836 "Closed tests" ochre 21 700 ++
  label 961 836 "The rim turn opens a path to zero and an infinite orbit." ink 21 ++
  label 812 893 "For ‖h‖ ≤ 1/1000, the seed y + h has one contact at its own threshold." ink 20

private def openingPlate : String :=
  frame "Fivefold annulus and its unique pin opening"
    ("The 312 prescribed targets in physical disk coordinates, joined to zero by signed words. " ++
      "The second panel shows the complete forty-site strict orbit from the marked pin. A single " ++
      "inverse turn on the left rim is the seventh letter of a closed path to the origin. " ++
      "Allowing that turn opens an infinite orbit at the same radius.")
    (annulus ++ rimDiagram)

private def phaseSpans (δ : ℚ) (i : ℕ) : List (ℚ × ℚ) :=
  (List.range 7).filterMap fun k ↦
    let start : ℚ := 8 * k - i * (1 + δ / 8)
    let lo := max 0 start
    let hi := min 8 (start + 72 / 25)
    if lo ≤ hi then some (lo, hi) else none

private def round (q : ℚ) : ℤ := (q + 1 / 2).floor

private def tickX (i : ℕ) : ℤ := 88 + 16 * i

private def gateStrip (δ : ℚ) (y : ℤ) : String := Id.run do
  let phaseY (phase : ℚ) := y + 168 - round (21 * phase)
  let mut out := rect 82 y 636 168 "#132b40" "rx='4'"
  for phase in [0, 4, 8] do
    let py := phaseY phase
    out := out ++ path s!"M82 {py}H718" "#39566b" ++ label 69 (py+6) (toString phase) ice 17 400 "end"
  for i in [:40] do
    let x := tickX i
    let special := i == 0 || i == 37
    if special then
      out := out ++ rect (x-6) y 12 168 "#3d3840"
    for (lo, hi) in phaseSpans δ i do
      let top := phaseY hi
      let bottom := phaseY lo
      out := out ++ rect (x-4) top 8 (max 1 (bottom-top)) (if special then amber else mint)
        (if special then "rx='2'" else "rx='2' opacity='.77'")
  for i in [0, 8, 16, 24, 32, 37] do
    out := out ++ label (tickX i) (y+193) (toString i)
      (if i == 0 || i == 37 then amber else ice) 17 700 "middle"
  return out

private def near := (1 / 50 : ℚ)
private def exception := (24 / 925 : ℚ)
private def touch := (72 / 25 : ℚ)

private def zoomX (phase : ℚ) : ℤ := 391 + round (3700 * (phase - touch))

private def phaseZoom (δ : ℚ) (y : ℤ) : String := Id.run do
  let x0 := zoomX touch
  let (lo, _) := ((phaseSpans δ 37).filter fun s ↦ s.1 > 0).head!
  let x37 := zoomX lo
  let meet := x0 == x37
  let endDot (x row : ℤ) color := circle x row 4 color
  return path s!"M206 {y}H{x0} M{x37} {y+12}H610" amber 3 ++ endDot x0 y amber ++
    endDot x37 (y+12) amber ++
    path s!"M{x0} {y}V{y+12} M{x37} {y}V{y+12}" amber ++
    label 48 (y+13) (if meet then "At 24/925" else "At 1/50") ice 18 700 ++
    label 627 (y+13) (if meet then "Touch" else "Gap") amber 18 700

private def phaseField : String :=
  header false "CALIBRATED SMOOTH PAIR   /   ORDER 6" "Two ticks that can touch"
    "Each column shows the starting phases that give a hit." ++
  label 48 197 "δ = 1/50" "white" 24 700 ++ label 714 197 "Starting phase x" ice 18 400 "end" ++
  gateStrip near 225 ++
  label 48 469 "δ = 24/925" "white" 24 700 ++ label 714 469 "Starting phase x" ice 18 400 "end" ++
  gateStrip exception 496 ++
  label 714 723 "Original tick index" ice 18 400 "end" ++
  path "M48 748H712" "#45647b" ++
  label 48 785 "Phase detail near x = 72/25" "white" 21 700 ++
  label 206 814 "Tick 0" amber 17 700 ++ label 610 814 "Tick 37" amber 17 700 "end" ++
  phaseZoom near 834 ++ phaseZoom exception 887

private def durationCuts : List ℚ :=
  [-1 / 10, -24 / 275, -24 / 475, -8 / 225, -24 / 875, 0, 24 / 725, 8 / 175, 24 / 325, 1 / 10]

private def extraCuts : List ℚ := [-88 / 975, exception, 88 / 925]

private def languageCuts : List ℚ := (durationCuts ++ extraCuts).mergeSort (· ≤ ·)

private def cells (vs : List ℚ) : List (ℚ × ℚ) := vs.zip (vs.drop 1)

private def middle (a b : ℚ) : ℚ := (a + b) / 2

/-- Comparison vector from `Matches` with the window set to forty ticks. -/
private def signature (d : ℚ) : List Bool :=
  [decide (d < 0), decide (0 < d), decide (d ≤ -24 / 275), decide (d ≤ -24 / 475),
    decide (d ≤ -8 / 225), decide (d ≤ -24 / 875), decide (24 / 325 ≤ d),
    decide (8 / 175 ≤ d), decide (24 / 725 ≤ d), decide (exception ≤ d),
    decide (d ≤ 88 / 925), decide (-88 / 975 ≤ d)]

private def driftX (d : ℚ) : ℤ := 1196 + round (3360 * d)

private def cutoffY (n : ℕ) : ℤ := 439 - 21 * ((n : ℤ) - 30)

private def cutoffChart : String := Id.run do
  let mut out := label 813 190 "First separating length (scheduled ticks)" ink 21 700 ++
    circle 1296 183 4 teal ++ label 1307 189 "Included" ink 17 ++
    circle 1412 183 4 "white" "stroke='#006c65' stroke-width='2'" ++ label 1423 189 "Excluded" ink 17
  for n in [30, 32, 34, 36, 38, 40] do
    let y := cutoffY n
    out := out ++ path s!"M860 {y}H1532" "#d8e2e8" ++ label 843 (y+6) (toString n) ink 17 400 "end"
  for d in ([-1 / 10, -1 / 20, 0, 1 / 20, 1 / 10] : List ℚ) do
    let x := driftX d
    out := out ++ path s!"M{x} 443v7" rule ++ label x 477
      (if d == 0 then "0" else if d == -1/10 then "−0.10" else
        if d == -1/20 then "−0.05" else if d == 1/20 then "0.05" else "0.10") ink 17 400 "middle"
  out := out ++ label 1576 477 "δ" ink 18 700 "end"
  for (a, b) in cells durationCuts do
    let n := cutoff (middle a b)
    let y := cutoffY n
    let x := driftX a
    let z := driftX b
    out := out ++ path s!"M{x} {y}H{z}" teal 4
    for d in [a, b] do
      let fill := if cutoff d == n then teal else "white"
      out := out ++ circle (driftX d) y 4 fill "stroke='#006c65' stroke-width='2'"
  let x0 := driftX 0
  let y0 := cutoffY (cutoff 0)
  out := out ++ diamond x0 y0 6 teal
  out := out ++ path s!"M{x0+8} {y0}h26l15 13h14" teal ++
    label (x0+72) (y0+19) "δ = 0 only" teal 17 700
  return out

private def classBar : String := Id.run do
  let mut out := label 812 532 "Full word sets through 40 ticks" ink 22 700
  let mut i := 0
  for (a, b) in cells languageCuts do
    let x := driftX a
    let z := driftX b
    out := out ++ rect (x+1) 551 (z-x-2) 19 (if i % 2 == 0 then "#b2d5d2" else "#dbe9ec")
    i := i + 1
  out := out ++ path "M1196 549v23" teal 2 ++ diamond 1196 560 5 teal
  for (d, name, tx, ty) in
      [(extraCuts[0]!, "−88/975", 862, 614), (exception, "24/925", 1299, 614),
        (extraCuts[2]!, "88/925", 1529, 614)] do
    let x := driftX d
    out := out ++ path s!"M{x} 548v35L{tx} {ty-20}" ochre 2 ++
      label tx ty name ochre 18 700 "middle"
  return out ++ label 812 650 "13 word-set classes at length 40. The gold cuts leave the cutoff unchanged." ink 20

private def driftDiagram : String :=
  header true "ORDERS 3 AND 6   /   ONE LOST READING EACH" "Ten cutoff bands"
    "With independent starting phases and three substitutions per candidate." ++
  cutoffChart ++ classBar ++
  path "M812 691H1548" rule ++
  label 812 736 "At zero drift" teal 21 700 ++
  label 1024 736 "40 just below, 37 at zero, 39 just above." ink 21 ++
  label 812 788 "At δ = 24/925" ochre 21 700 ++
  label 1024 788 "Order 6 can first record hits together" ink 21 ++
  label 1024 819 "at original ticks 0 and 37. The cutoff stays 39." ink 21 ++
  label 812 891 "Length 38 first distinguishes δ = 1/50 from δ = 24/925." ink 20

private def driftPlate : String :=
  frame "Drift cutoff bands and complete word sets"
    ("The order-six hit intervals at two positive drifts, with an enlarged view of their " ++
      "contact at ticks zero and 37. For the order-3 and order-6 comparison with one lost " ++
      "reading and three substitutions per candidate, the first separating lengths make " ++
      "ten bands, including the singleton zero. The two uncorrupted word sets through forty " ++
      "ticks have thirteen classes, with three additional cuts shown in gold.")
    (phaseField ++ driftDiagram)

private def checkData : IO Unit := do
  unless checkTargetLinks [origin] annulusTargetLinks && annulusTargets.length == 312 &&
      annulusTargets.contains pin && annulusTargets.eraseDups.length == 312 do
    throw (IO.userError "Fivefold target replay failed")
  unless sites.length == 40 && contacts == [(gateSite, .a)] && !sites.contains exitSite do
    throw (IO.userError "Opening replay failed")
  let samples := languageCuts ++ (cells languageCuts).map (fun (a, b) ↦ middle a b)
  let ns := (cells durationCuts).map fun (a, b) ↦ cutoff (middle a b)
  unless ns == [30, 33, 37, 38, 40, 39, 37, 34, 31] &&
      cutoff 0 == 37 && (samples.map signature).eraseDups.length == 13 do
    throw (IO.userError "Drift band replay failed")
  let phaseStart (d : ℚ) := ((phaseSpans d 37).filter fun s ↦ s.1 > 0).head!.1
  unless phaseStart near > touch && phaseStart exception == touch do
    throw (IO.userError "Phase detail replay failed")
  IO.println "312 targets, 40 strict sites, 1 rim contact, 10 cutoff bands, 13 word-set classes"

def render (check : Bool) : IO Unit := do
  checkData
  for (name, body) in [("fivefold-opening", openingPlate), ("drift-bands", driftPlate)] do
    let file := s!"notes/figures/physics/{name}.svg"
    if check then
      unless (← IO.FS.readBinFile file) == body.toUTF8 do
        throw (IO.userError s!"{file} differs from its replay")
    else
      IO.FS.writeFile file body

end OpeningPlate

def main : List String → IO Unit
  | ["--plate"] => OpeningPlate.render false
  | ["--check"] => OpeningPlate.render true
  | _ => throw (IO.userError "Use OpeningPlate.lean --plate or --check")

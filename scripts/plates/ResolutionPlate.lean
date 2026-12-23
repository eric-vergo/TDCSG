/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Walls.MidpointLens
import TDCSG.Continuation.PriceFloor

/-!
# Fivefold lens prices and principal tie floors

Run `lake env lean --run scripts/plates/ResolutionPlate.lean --plate` to draw both plates.
The `--check` mode replays the diagram data and compares both SVGs byte for byte.
-/

namespace ResolutionPlate

open Filter Metric Set TDCSG TDCSG.Five TDCSG.Family TDCSG.CriticalRadius
open TDCSG.Continuation TDCSG.Continuation.PrincipalFloor TDCSG.Walls.FiniteCut
open scoped Topology

private def lensRadius : ℤ := 5
private def lensHalfShift : ℤ := 3
private def lensHeight : ℤ := 4

theorem lens_lengths :
    lensHalfShift ^ 2 + lensHeight ^ 2 = lensRadius ^ 2 ∧ lensRadius - lensHeight = 1 := by
  decide +kernel

/-- The midpoint disk leaves explicit slack on the whole drawn lens. -/
theorem lens_margin {a b z : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hab : dist a b = 6 * ρ / 5)
    (ha : dist z a ≤ ρ) (hb : dist z b ≤ ρ) :
    dist z ((a + b) / 2) + ρ / 5 ≤ ρ := by
  have hpar : dist z ((a + b) / 2) ^ 2 =
      (dist z a ^ 2 + dist z b ^ 2) / 2 - dist a b ^ 2 / 4 := by
    simp only [dist_sq_eq_re_im, Complex.add_re, Complex.add_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im]
    ring
  have hbound : dist z ((a + b) / 2) ^ 2 ≤ (4 * ρ / 5) ^ 2 := by
    rw [hpar, hab]
    nlinarith [pow_le_pow_left₀ dist_nonneg ha 2, pow_le_pow_left₀ dist_nonneg hb 2]
  have hd := le_of_pow_le_pow_left₀ two_ne_zero (by positivity : 0 ≤ 4 * ρ / 5) hbound
  linarith

/-- Both arc intersections attain the midpoint bound in the normalized picture. -/
theorem normalized_corners (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let z : ℂ := ⟨-3 / 5, s * (4 / 5)⟩
    dist z 0 = 1 ∧ dist z (-6 / 5) = 1 ∧ dist z (-3 / 5) = 4 / 5 := by
  rcases hs with rfl | rfl <;>
    (dsimp only
     refine ⟨?_, ?_, ?_⟩ <;>
       apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp <;>
       rw [dist_sq_eq_re_im] <;>
       norm_num [ Complex.div_ofNat_re, Complex.div_ofNat_im])

noncomputable def signedDirection (p : Fin 5 × Bool) : ℂ :=
  if p.2 then dir p.1 else -dir p.1

theorem directions_injective : Function.Injective signedDirection := by
  have hp (i : Fin 5) : (dir i) ^ 5 = 1 := by
    rw [dir, ← pow_mul, mul_comm, pow_mul, zeta_pow_five, one_pow]
  have hn (i : Fin 5) : (-dir i) ^ 5 = -1 := by
    rw [neg_pow, mul_comm, hp]
    norm_num
  rintro ⟨i, f⟩ ⟨j, g⟩ h
  cases f <;> cases g <;> simp only [signedDirection, Bool.false_eq_true, ↓reduceIte,
    neg_inj] at h
  · rw [Fin.ext (isPrimitiveRoot_zeta.pow_inj i.isLt j.isLt h)]
  · have he := congrArg (fun z : ℂ ↦ z ^ 5) h
    rw [hn, hp] at he
    norm_num at he
  · have he := congrArg (fun z : ℂ ↦ z ^ 5) h
    rw [hp, hn] at he
    norm_num at he
  · rw [Fin.ext (isPrimitiveRoot_zeta.pow_inj i.isLt j.isLt h)]

/-- The ten signed shifts have the displayed length at any chosen deflation scale. -/
theorem drawn_shift_length (k : ℕ) (p : Fin 5 × Bool) :
    ‖chordScale k * signedDirection p‖ = 6 * ((5 / 6 : ℝ) * ‖chordScale k‖) / 5 := by
  have h : ‖signedDirection p‖ = 1 := by
    unfold signedDirection
    split_ifs <;> simp [dir, norm_pow, norm_zeta]
  rw [norm_mul, h, mul_one]
  ring

/-- The all-shift minimum expressed using the physical radius of the test disk. -/
theorem cyclotomic_disk_price (c : ℂ) (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsLeast {r | CyclotomicWindow r (ρ / ‖chordScale k‖) c (chordScale k)}
      (seedThreshold 5 c + ρ) := by
  have hn := norm_pos_iff.mpr (chordScale_ne_zero k)
  simpa only [div_mul_cancel₀ _ hn.ne'] using
    isLeast_cyclotomicWindow_all c k (div_pos hρ hn)

/-- Distinct shifts have distinct spellings, each active across its entire lens. -/
theorem lens_words (c : ℂ) (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ w : (Fin 5 × Bool) → List Letter, Function.Injective w ∧
      ∀ p : Fin 5 × Bool,
        let u := chordScale k * signedDirection p
        (∀ z, globalWord 5 (w p) z = z + u) ∧
        ∀ z ∈ closedBall c ρ ∩ closedBall (c - u) ρ,
          WordValid 5 (seedThreshold 5 c + ρ) (w p) z z := by
  classical
  have h := (cyclotomic_disk_price c k hρ).1.penroseWindow
  have hs (p : Fin 5 × Bool) :
      FullLens (seedThreshold 5 c + ρ) (ρ / ‖chordScale k‖) c (chordScale k)
        (signedDirection p) := h p.1 p.2
  choose w hw hvalid using hs
  have hn := chordScale_ne_zero k
  refine ⟨w, ?_, ?_⟩
  · intro p q he
    apply directions_injective
    apply mul_left_cancel₀ hn
    have hp := hw p 0
    have hq := hw q 0
    rw [he, zero_add] at hp
    rw [zero_add] at hq
    exact hp.symm.trans hq
  · intro p
    let u := chordScale k * signedDirection p
    refine ⟨hw p, ?_⟩
    rintro z ⟨hz, hz'⟩
    let q := (z - c) / chordScale k
    have hq : c + chordScale k * q = z := by
      rw [mul_comm, div_mul_cancel₀ _ hn, add_sub_cancel]
    have hu : c + chordScale k * (q + signedDirection p) = z + u := by
      rw [mul_add, ← add_assoc, hq]
    have hdist : dist (z + u) c = dist z (c - u) := by
      rw [dist_eq_norm, dist_eq_norm, show z + u - c = z - (c - u) by ring]
    have fit {v : ℂ} (hv : dist (c + chordScale k * v) c ≤ ρ) :
        ‖v‖ ≤ ρ / ‖chordScale k‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, mul_comm] at hv
      exact (le_div_iff₀ (norm_pos_iff.mpr hn)).mpr hv
    rw [← hq]
    exact hvalid p q (fit (hq ▸ mem_closedBall.mp hz))
      (fit (by rwa [hu, hdist]))

/-- Eventual feasibility for ten directions has the same cutoff at every centre. -/
theorem eventual_penrose_disk {r ρ : ℝ} (c : ℂ) (hρ : 0 < ρ) :
    (∀ᶠ k in atTop, PenroseWindow r (ρ / ‖chordScale k‖) c (chordScale k)) ↔
      seedThreshold 5 c + ρ ≤ r := by
  constructor
  · intro hw
    apply le_of_tendsto (tendsto_sInf_penroseWindow c hρ)
    have hlarge := (tendsto_chordScale.norm.const_mul (criticalRadius 5 / 2)).eventually_lt_const
      (show criticalRadius 5 / 2 * ‖(0 : ℂ)‖ < ρ by simpa using hρ)
    filter_upwards [hw, hlarge] with k hk hb
    have hn := norm_pos_iff.mpr (chordScale_ne_zero k)
    have hb' := (le_div_iff₀ hn).mpr hb.le
    exact csInf_le ⟨_, fun _ h ↦ h.seedThreshold_add_le hb' (chordScale_ne_zero k)⟩ hk
  · intro hr
    exact Eventually.of_forall fun k i f ↦ by
      obtain ⟨w, hw, hv⟩ := (cyclotomic_disk_price c k hρ).1.penroseWindow i f
      exact ⟨w, hw, fun p hp hp' ↦ (hv p hp hp').mono hr⟩

private def oddPrimes : List ℕ :=
  (List.range 53).filter fun p ↦ decide (p.Prime ∧ p ≠ 2)

private def oddDigit (j : ℕ) : Bool := decide (j.Coprime 2)
private def productDigit (j : ℕ) : Bool := decide (j.Coprime oddPrimes.prod)

theorem prime_data :
    oddPrimes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] ∧
      oddPrimes.prod = oddLevel 47 ∧ oddPrimes.prod = 307444891294245705 ∧
      (oddPrimes.map (· - 1)).prod = 85287729364992000 := by
  decide +kernel

/-- The active indices of the two plotted principal rows. -/
theorem coefficient_data :
    ((List.range 53).map (· + 1)).filter productDigit = [1, 2, 4, 8, 16, 32, 53] ∧
      ((List.range 53).map (· + 1)).filter oddDigit = (List.range 27).map (2 * · + 1) := by
  decide +kernel

/-- The attaining pair follows the reference rows through 52, then differs at 53. -/
theorem prefix_data :
    Resolution.Matches 52 (oddLevel 47) 2 ∧ ¬ Resolution.Matches 53 (oddLevel 47) 2 := by
  constructor
  · rw [← PriceFloor.oddLevel_52]
    exact fun _ hi hb ↦ ⟨oddLevel_coprime hi hb, Nat.coprime_two_right⟩
  · intro h
    have hcoprime : Nat.Coprime 53 (oddLevel 47) := by
      rw [PriceFloor.oddLevel_47]
      decide +kernel
    obtain ⟨j, hj⟩ := (h 53 (by decide) le_rfl).1.mp hcoprime
    cases j with
    | zero => norm_num at hj
    | succ j => rw [pow_succ] at hj; omega

/-- The upper and lower comparisons at the displayed cutoff. -/
theorem cutoff_bounds :
    let y : ℝ := 758652 / 1000000
    y ^ 53 / (1 - y) < y / (1 - y ^ 2) - dyadic y ∧
      ∀ x ∈ Set.Ioc threshold y, x / (1 - x ^ 2) - dyadic x < x ^ 47 :=
  ⟨PriceFloor.tail_lt_gap, fun _ hx ↦ PriceFloor.gap_lt_pow hx.1 hx.2⟩

theorem necessary_prefix {n m : ℕ} {x : ℝ} (h : collision n m x) (hx : x ≤ 758652 / 1000000) :
    Resolution.Matches 47 n m ∨ Resolution.Matches 47 m n :=
  Resolution.matches_of_collision h (hx.trans (by norm_num))
    (PriceFloor.gap_lt_pow (threshold_lt_of_mem ⟨n, m, h⟩) hx)

/-- The attaining pair reverses its order between the limiting tie and the cutoff. -/
theorem attaining_signs :
    let u : ℝ := 758652 / 1000000
    ExceptionalReading.principal 2 threshold < ExceptionalReading.principal (oddLevel 47) threshold ∧
      ExceptionalReading.principal (oddLevel 47) u < ExceptionalReading.principal 2 u := by
  let u : ℝ := 758652 / 1000000
  have hu : u ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [u]
  have htail := (oddLevel_gap 52 hu).2
  rw [PriceFloor.oddLevel_52] at htail
  change ExceptionalReading.principal 2 threshold <
      ExceptionalReading.principal (oddLevel 47) threshold ∧
    ExceptionalReading.principal (oddLevel 47) u < ExceptionalReading.principal 2 u
  rw [principal_two threshold_mem, ← threshold_eq, principal_two hu]
  refine ⟨dyadic_lt (oddLevel_pos 47) (oddLevel_odd 47) threshold_mem, ?_⟩
  exact (sub_lt_sub_iff_right (dyadic u)).mp (htail.trans_lt
    (show u ^ 53 / (1 - u) < u / (1 - u ^ 2) - dyadic u from PriceFloor.tail_lt_gap))

theorem principal_attainer :
    ∃ x ∈ Set.Ioo threshold (758652 / 1000000), collision 307444891294245705 2 x := by
  simpa only [PriceFloor.oddLevel_47] using PriceFloor.crossing

theorem least_level :
    IsLeast {k : ℕ | ∃ n m : ℕ, ∃ x ∈ Set.Ioo (0 : ℝ) (758652 / 1000000),
      collision n m x ∧ k = max n m} 307444891294245705 :=
  PriceFloor.least_max_level

theorem least_degree :
    IsLeast {k : ℕ | ∃ n m : ℕ, ∃ x ∈ Set.Ioo (0 : ℝ) (758652 / 1000000),
      collision n m x ∧ k = max (Module.finrank ℚ (CyclotomicField n ℚ))
        (Module.finrank ℚ (CyclotomicField m ℚ))} 85287729364992000 :=
  PriceFloor.least_max_degree

#print axioms lens_lengths
#print axioms lens_margin
#print axioms normalized_corners
#print axioms directions_injective
#print axioms drawn_shift_length
#print axioms cyclotomic_disk_price
#print axioms lens_words
#print axioms eventual_penrose_disk
#print axioms prime_data
#print axioms coefficient_data
#print axioms prefix_data
#print axioms cutoff_bounds
#print axioms necessary_prefix
#print axioms attaining_signs
#print axioms principal_attainer
#print axioms least_level
#print axioms least_degree

private def navy := "#0b1d31"
private def ink := "#193045"
private def ice := "#bfd2e3"
private def mint := "#74e6dc"
private def lavender := "#b5c8ff"
private def amber := "#ffcf83"
private def coral := "#ffa18b"
private def teal := "#006c65"
private def ochre := "#924c16"
private def rule := "#bed0da"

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

private def arrow (name color : String) : String :=
  s!"<defs><marker id='{name}' viewBox='0 0 10 10' refX='8' refY='5' " ++
    "markerWidth='6' markerHeight='6' orient='auto'>" ++
    path "M0 0L10 5L0 10Z" "none" 0 color ++ "</marker></defs>\n"

private def frame (title desc body : String) : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' width='1600' height='940' " ++
  "viewBox='0 0 1600 940' font-family='Helvetica,Arial,sans-serif' " ++
  "role='img' aria-labelledby='title desc'>\n" ++
  s!"<title id='title'>{title}</title>\n<desc id='desc'>{desc}</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6.2 Sol -->\n" ++
  rect 0 0 1600 940 "white" ++ rect 0 0 760 940 navy ++ body ++ "</svg>\n"

private def header (light : Bool) (tag title subtitle : String) : String :=
  let x := if light then 812 else 48
  label x 53 tag (if light then teal else mint) 17 700 ++
  label x 103 title (if light then ink else "white") 38 700 ++
  label x 143 subtitle (if light then ink else ice) 21

/-- Draw the lens of the circles centred one half-shift to each side of `(x,y)`. -/
private def lensPath (x y scale : ℤ) : String :=
  let r := lensRadius * scale
  let h := lensHeight * scale
  s!"M{x} {y-h} A{r} {r} 0 0 0 {x} {y+h} A{r} {r} 0 0 0 {x} {y-h} Z"

private def signedDirections : List (ℕ × Bool) :=
  (List.range 5).flatMap fun j ↦ [(j, true), (j, false)]

/-- SVG has its vertical coordinate pointing down. The chosen scale is drawn horizontally. -/
private def angle (p : ℕ × Bool) : ℤ :=
  -72 * (p.1 : ℤ) + if p.2 then 0 else 180

theorem angle_data :
    signedDirections.length = 10 ∧
      (signedDirections.map fun p ↦ angle p % 360) =
        [0, 180, 288, 108, 216, 36, 144, 324, 72, 252] := by
  decide +kernel

#print axioms angle_data

private def turn (p : ℕ × Bool) (body : String) : String :=
  s!"<g transform='rotate({angle p})'>\n{body}</g>\n"

private def lensPattern : String :=
  let scale := 29
  let r := lensRadius * scale
  let d := lensHalfShift * scale
  let rim := "#3e617a"
  header false "FIVEFOLD TRANSLATION LENSES" "Ten shifts, ten words"
    "One spelling works across the entire lens for its shift." ++
  arrow "shift-positive" mint ++ arrow "shift-negative" lavender ++ arrow "shift-selected" amber ++
  "<g transform='translate(380 470)'>\n" ++
  circle 0 0 296 "none" "stroke='#31516b' stroke-width='1' stroke-dasharray='3 7'" ++
  String.join (signedDirections.map fun p ↦ turn p
    (circle (-2*d) 0 r "none" s!"stroke='{rim}' stroke-width='1.1'")) ++
  circle 0 0 r "#153049" "stroke='#a1bed5' stroke-width='1.6' stroke-dasharray='4 5'" ++
  String.join (signedDirections.map fun p ↦ turn p (if p == (0, true) then "" else
    let color := if p.2 then mint else lavender
    path (lensPath (-d) 0 scale) color 1 color "fill-opacity='.13' stroke-opacity='.72'")) ++
  path (lensPath (-d) 0 scale) amber 2 amber "fill-opacity='.44'" ++
  String.join (signedDirections.map fun p ↦ turn p (if p == (0, true) then "" else
    let color := if p.2 then mint else lavender
    let marker := if p.2 then "shift-positive" else "shift-negative"
    path s!"M{-2*d} 0H-21" color 1 "none" s!"opacity='.76' marker-end='url(#{marker})'" ++
    circle (-2*d) 0 4 color)) ++
  path s!"M{-2*d} 0H-18" amber 2 "none" "marker-end='url(#shift-selected)'" ++
  circle (-2*d) 0 6 amber "stroke='#0b1d31' stroke-width='1.6'" ++
  circle 0 0 6 "white" "stroke='#0b1d31' stroke-width='1.5'" ++
  "</g>\n" ++
  path "M207 485L196 513H162" amber ++
  label 150 520 "c − u" amber 19 700 "end" ++
  label 380 458 "c" "white" 19 700 "middle" ++
  path "M48 793H712" "#45647b" ++
  path "M48 827h26" mint 3 ++ label 84 833 "Five directions" ice 18 ++
  path "M261 827h26" lavender 3 ++ label 297 833 "Five reversals" ice 18 ++
  path "M482 827h26" amber 3 ++ label 518 833 "Magnified at right" ice 18 ++
  let scaleName := "h<tspan baseline-shift='sub' font-size='70%'>k</tspan>"
  label 48 880 (s!"u = ±{scaleName}ζ<tspan baseline-shift='super' font-size='70%'>j</tspan>" ++
    ",  j = 0,…,4") "white" 25 700 ++
  label 361 880 s!"|{scaleName}| = 6ρ/5 at the scale shown" ice 20

private def lensProof : String :=
  let scale := 31
  let r := lensRadius * scale
  let d := lensHalfShift * scale
  let h := lensHeight * scale
  let x := 1180
  let y := 439
  let left := x - d
  let right := x + d
  let top := y - h
  header true "MIDPOINT CERTIFICATE" "The lens has uniform slack"
    "ρ is the physical radius of the disk that holds both endpoints." ++
  arrow "disk-shift" teal ++
  circle left y r "#f3f0e9" "stroke='#ad9d84' stroke-width='1.7'" ++
  circle right y r "#e9f2f6" "stroke='#759caf' stroke-width='1.7'" ++
  path (lensPath x y scale) teal 2 "#b6e1da" ++
  path s!"M{x} {y-r}V{top}" ochre 2 "none" "stroke-dasharray='3 4'" ++
  path s!"M{x-6} {y-r}h12" ochre 1 ++
  path s!"M{x} {y-140}h-95l-23 -20h-18" ochre ++
  label (x-147) (y-154) "ρ/5 slack" ochre 20 700 "end" ++
  path s!"M{left} {y}H{right}L{x} {top}V{y}" "#235852" 2 "none"
    "stroke-linecap='round' stroke-linejoin='round'" ++
  path s!"M{x+12} {y}v-12h-12" "#235852" ++
  circle x top 5 teal ++ circle x (y+h) 5 teal ++
  circle left y 4 ochre ++ circle x y 4 ink ++ circle right y 4 teal ++
  label (x+51) (top+52) "ρ" teal 24 700 ++
  label (x-8) (y-31) "4ρ/5" teal 19 700 "end" ++
  label (x+43) (y-11) "3ρ/5" teal 19 700 "middle" ++
  label left (y+28) "c − u" ochre 20 700 "middle" ++
  label right (y+28) "c" teal 22 700 "middle" ++
  label x (y+28) "m" ink 19 700 "middle" ++
  path s!"M{left} {y+49}H{right-3}" teal 2 "none" "marker-end='url(#disk-shift)'" ++
  label (right+19) (y+56) "|u| = 6ρ/5" teal 21 700 ++
  label x 636 "Lᵤ = D(c, ρ) ∩ D(c − u, ρ)     ·     m = c − u/2" ink 24 700 "middle" ++
  label x 669 "The 3–4–5 triangle gives a sharp lens bound of 4ρ/5 from m." ink 20 400 "middle" ++
  path "M812 705H1548" rule ++
  label 812 752 "ACTIVATION RADIUS r" teal 17 700 ++
  label 812 797 "T(c) + ρ" ink 40 700 ++
  label 1006 780 "Attained minimum for all cyclotomic shifts." ink 22 700 ++
  label 1006 814 "T(c) is the first infinite-orbit radius of the centre." ink 20 ++
  label 812 871 "With ρ fixed, the ten-direction test holds at all sufficiently" ink 21 ++
  label 812 903 "fine scales exactly when r ≥ T(c) + ρ." ink 21

private def lensPlate : String :=
  frame "Ten fivefold translation lenses and their midpoint price"
    ("The ten signed shifts give ten lenses at the displayed scale. A different word works " ++
      "on each entire lens. The enlarged lens has its midpoint at c minus half the shift, " ++
      "and the 3–4–5 triangle certifies a fifth of the disk radius in slack. " ++
      "For every centre and every scale the least radius activating all cyclotomic shifts " ++
      "is the centre threshold plus the physical radius of the test disk. The same bound " ++
      "is exact for testing just the ten directions at all sufficiently fine scales.")
    (lensPattern ++ lensProof)

private def digit (x y : ℤ) (active : Bool) (color : String) : String :=
  if active then
    rect (x-11) (y-11) 22 22 color "rx='3'" ++ label x (y+6) "1" navy 15 700 "middle"
  else
    rect (x-11) (y-11) 22 22 "#152e45" s!"rx='3' stroke='{color}'" ++
    label x (y+6) "0" color 15 400 "middle"

private def indexStrip (first count : ℕ) (y : ℤ) : String :=
  path s!"M48 {y+91}H712" "#31516b" ++
  label 89 (y+39) "N" mint 18 700 "middle" ++
  label 89 (y+73) "2" lavender 18 700 "middle" ++
  String.join ((List.range count).map fun k ↦
    let i := first + k
    let x := 140 + 32 * (k : ℤ)
    let forced := oddPrimes.contains i
    let extra := i = 53
    (if extra then rect (x-15) (y-22) 30 102 "#573943" "rx='5' opacity='.78'" else "") ++
    label x y (toString i) (if forced then amber else if extra then coral else ice)
      15 (if forced || extra then 700 else 400) "middle" ++
    digit x (y+33) (productDigit i)
      (if extra then coral else if forced then amber else if productDigit i then mint else "#698399") ++
    digit x (y+67) (oddDigit i) (if oddDigit i then lavender else "#698399"))

private def principalPattern : String :=
  header false "PRINCIPAL CHARACTER COEFFICIENTS" "The first 52 digits"
    "Coefficient j equals one exactly when j is coprime to the level." ++
  label 48 190 "N = product of the odd primes through 47" ice 19 700 ++
  indexStrip 1 18 244 ++ indexStrip 19 18 387 ++ indexStrip 37 17 530 ++
  rect 48 665 16 16 mint "rx='3'" ++ label 76 679 "Power of two" ice 18 ++
  rect 258 665 16 16 lavender "rx='3'" ++ label 286 679 "Odd index" ice 18 ++
  rect 438 665 16 16 "none" "rx='3' stroke='#ffcf83' stroke-width='2'" ++
  label 466 679 "Forced odd prime" ice 18 ++
  label 48 748 "3 · 5 · 7 · 11 · 13 · 17 · 19 · 23 · 29 · 31 · 37 · 41 · 43 · 47"
    amber 20 700 ++
  path "M48 788H712" "#45647b" ++
  label 48 834 "53" coral 38 700 ++
  label 116 825 "First extra one in the odd-level row N" "white" 22 700 ++
  label 116 856 "Through 52, that row has ones only at powers of two." ice 20

private def grouped (n : ℕ) : String :=
  String.ofList ((toString n).toList.reverse.zipIdx.flatMap fun (c, i) ↦
    if i > 0 && i % 3 == 0 then [',', c] else [c]).reverse

private def principalProof : String :=
  header true "PRINCIPAL TIE FLOOR" "What a near tie costs"
    "x is a generating weight. The exact cutoff is u = 0.758652." ++
  label 812 199 "F(x) = x + x² + x⁴ + …" ink 24 700 ++
  label 1160 199 "O(x) = x / (1 − x²)" ink 24 700 ++
  label 812 241 "D(x) = O(x) − F(x)" ink 22 ++
  label 1160 241 "0.758651 &lt; t &lt; u,  D(t) = 0" ink 22 ++
  rect 812 285 736 176 "#f0f7f6" "rx='8' stroke='#cbdedb'" ++
  label 838 323 "FORCING THE FIRST 47 COEFFICIENTS" teal 17 700 ++
  label 838 366 "D(x) &lt; x⁴⁷     for t &lt; x ≤ u" teal 28 700 ++
  label 838 407 "At a tie, a mismatch through 47 would cost at least x⁴⁷." ink 20 ++
  label 838 436 "Each of the 14 odd primes must divide the odd level." ink 20 ++
  rect 812 481 736 176 "#fbf5ed" "rx='8' stroke='#ecdcc6'" ++
  label 838 519 "FITTING THE TAIL AFTER INDEX 52" ochre 17 700 ++
  label 838 562 "u⁵³ / (1 − u) &lt; D(u)" ochre 28 700 ++
  label 838 603 "The product matches the dyadic row through 52." ink 20 ++
  label 838 632 ("P<tspan baseline-shift='sub' font-size='70%'>N</tspan>(t) &gt; P₂(t)" ++
    "     and     P<tspan baseline-shift='sub' font-size='70%'>N</tspan>(u) &lt; P₂(u)") ink 20 ++
  path "M812 699H1548" rule ++
  label 812 743 "MINIMA FOR A GENUINE TIE BELOW u" teal 17 700 ++
  label 812 789 "Larger level" ink 22 700 ++
  label 1160 789 (grouped oddPrimes.prod) ink 30 700 ++
  label 812 840 "Larger cyclotomic field degree" ink 22 700 ++
  label 1160 840 (grouped (oddPrimes.map (· - 1)).prod) ink 30 700 ++
  label 812 895 "The same pair (N, 2) attains both minima at a weight in (t, u)." ink 20

private def principalPlate : String :=
  frame "The least level and degree for a principal tie below 0.758652"
    ("The principal row of the product N of the fourteen odd primes through 47 has ones " ++
      "just at powers of two within its first 52 coefficients, then an extra one at 53. " ++
      "The level-two row has ones at every odd index. Near the limiting dyadic–odd equality, " ++
      "the lower comparison forces all fourteen odd primes. The geometric tail bound gives a " ++
      "genuine tie for N and level two, attaining the exact level and cyclotomic degree floors.")
    (principalPattern ++ principalProof)

private def checkData : IO Unit := do
  unless lensHalfShift ^ 2 + lensHeight ^ 2 == lensRadius ^ 2 && lensRadius - lensHeight == 1 &&
      signedDirections.length == 10 &&
      (signedDirections.map fun p ↦ angle p % 360) ==
        [0, 180, 288, 108, 216, 36, 144, 324, 72, 252] do
    throw (IO.userError "Fivefold lens geometry replay failed")
  let indices := (List.range 53).map (· + 1)
  unless oddPrimes.length == 14 && oddPrimes.prod == 307444891294245705 &&
      (oddPrimes.map (· - 1)).prod == 85287729364992000 &&
      indices.filter productDigit == [1, 2, 4, 8, 16, 32, 53] &&
      indices.filter oddDigit == (List.range 27).map (2 * · + 1) do
    throw (IO.userError "Principal coefficient replay failed")
  IO.println "Ten signed lenses, 3–4–5 midpoint bound, fourteen odd primes, first excess at 53"

def render (check : Bool) : IO Unit := do
  checkData
  let plates := [("fivefold-lens-price", lensPlate), ("principal-prime-price", principalPlate)]
  for (name, body) in plates do
    let file := s!"notes/figures/physics/{name}.svg"
    if check then
      unless (← IO.FS.readBinFile file) == body.toUTF8 do
        throw (IO.userError s!"{file} differs from its replay")
    else
      IO.FS.writeFile file body

end ResolutionPlate

def main : List String → IO Unit
  | ["--plate"] => ResolutionPlate.render false
  | ["--check"] => ResolutionPlate.render true
  | _ => throw (IO.userError "Use ResolutionPlate.lean --plate or --check")

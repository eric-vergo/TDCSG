/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls.StarTriangle
import TDCSG.Walls.StarModelControls
import TDCSG.Walls.GoldenPairBasic
import Mathlib.NumberTheory.Zsqrtd.ToReal

/-!
# A unique pair and a unique triple in two internal charts

Run `lake env lean --run scripts/plates/InversePlate.lean --plate` to draw both plates.
The `--check` mode replays the data and compares the SVGs byte for byte.
-/

namespace InversePlate

open Metric Set TDCSG TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label TDCSG.Supercritical
open TDCSG.Five.GoldenPair TDCSG.Walls.OrbitMeter TDCSG.Walls.StarModel
open TDCSG.Walls.StarModel.StarTriangle
open scoped ComplexConjugate goldenRatio

theorem offset : internal cosetOffset = 5 := by
  have h : internal (cosetOffset - (5 : ℕ) • basis 0) = 0 := by
    rw [internal_eq_zero_iff_proj_eq_zero, map_sub, proj_cosetOffset, map_nsmul, proj_basis]
    norm_num [nsmul_eq_mul]
  rw [internal_sub, internal_nsmul, internal_basis, dir_zero] at h
  norm_num at h
  exact sub_eq_zero.mp h

/-- The highlighted ordered pair, anywhere in the whole internal plane. -/
theorem pair_iff (t : ℂ) : t ∈ sample 5 0 4 ∧ t - 5 ∈ sample 5 0 4 ↔ t = 0 := by
  simpa only [offset] using unique_pair_four t

theorem vertices :
    internal upper = 5 + (zeta ^ 2 - zeta ^ 3) ∧
    internal lower = 5 - (zeta ^ 2 - zeta ^ 3) := by
  have hd : internal (basis 1 - basis 4) = zeta ^ 2 - zeta ^ 3 := by
    rw [internal_sub, internal_basis, internal_basis, sq, sq, ← dir_add, ← dir_add]
    rfl
  rw [upper, lower, internal_add, hd, internal_sub, hd, offset]
  exact ⟨rfl, rfl⟩

/-- The three indicated internal points admit only the zero shift. -/
theorem triangle_iff (t : ℂ) :
    t ∈ sample seed 0 radius ∧
      t + (5 + (zeta ^ 2 - zeta ^ 3)) ∈ sample seed 0 radius ∧
      t + (5 - (zeta ^ 2 - zeta ^ 3)) ∈ sample seed 0 radius ↔ t = 0 := by
  have h₀ := (internal_eq_zero_iff_proj_eq_zero 0).mpr (map_zero _)
  have h : t ∈ labelOccurrences triangle (sample seed 0 radius) ↔ t = 0 := by
    rw [unique_occurrence, mem_singleton_iff]
  simp [labelOccurrences, triangle, h₀, vertices.1, vertices.2, ← add_comm t] at h
  tauto

theorem pairs_recur (u : ℂ) (hu : u ∈ sample seed 0 radius)
    (v : ℂ) (hv : v ∈ sample seed 0 radius) :
    RelativelyDense {t | u + t ∈ sample seed 0 radius ∧ v + t ∈ sample seed 0 radius} :=
  pair_gap.2.1 u hu v hv

/-- The two right-hand tests force equality in the leftmost possible placement. -/
theorem forced_anchor (x y : ℝ) (hx : -1 - radius ≤ x)
    (hu : (x + 9) ^ 2 + (y + side.im) ^ 2 ≤ radius ^ 2)
    (hl : (x + 9) ^ 2 + (y - side.im) ^ 2 ≤ radius ^ 2) :
    x = -1 - radius ∧ y = 0 := by
  have h : (8 - radius) ^ 2 + side.im ^ 2 = radius ^ 2 := by
    rw [side_im_sq, radius]
    ring
  have havg : (x + 9) ^ 2 + y ^ 2 ≤ (8 - radius) ^ 2 := by linarith
  have hpos : 0 < 8 - radius := by linarith [radius_bounds.2]
  have he : x = -1 - radius := by
    apply le_antisymm _ hx
    by_contra! hgt
    nlinarith [sq_nonneg y, pow_lt_pow_left₀
      (show 8 - radius < x + 9 by linarith) hpos.le (by decide : 2 ≠ 0)]
  rw [he] at havg
  exact ⟨he, by nlinarith⟩

theorem disk_test {r : ℝ} {x : ℂ} (hr : necklaceRadius 5 ≤ r) (hx : seedThreshold 5 x ≤ r)
    {a : Label} (ha : weight a = 0) :
    internal a ∈ sample x 0 r ↔ ‖x + 2 * proj a + 1‖ ≤ r ∨ ‖x + 2 * proj a - 1‖ ≤ r := by
  have hc := criticalRadius_five_lt_necklaceRadius.trans_le hr
  rw [internal_mem_sample_iff hc hx 0 ha, endpoint_zero_index]
  change x + 2 * proj a ∈ closedSublevel r ↔ _
  rw [(closedSublevel_eq_closedUnion_iff hc.le).mpr hr]
  simp only [closedUnion, diskUnion, Set.mem_union, leftDisk, rightDisk, mem_closedBall,
    dist_eq_norm, leftCenter, rightCenter, sub_neg_eq_add]

/-- A complete search box for the radius-ten internal crop. -/
theorem search_bound {r : ℝ} {x : ℂ} (hr : criticalRadius 5 < r)
    (hx : seedThreshold 5 x ≤ r) (hr' : r ≤ 5) {a : Label} (ha : weight a = 0)
    (hm : internal a ∈ sample x 0 r) (hi : ‖internal a‖ ≤ 10) :
    (∑ j, a j ^ 2) ≤ 54 ∧ ∀ j, |a j| ≤ 7 := by
  have hp := norm_le_add_one ((internal_mem_sample_iff hr hx 0 ha).mp hm)
  rw [endpoint_zero_index] at hp
  have hb := norm_sub_le (x + 2 * proj a) x
  rw [add_sub_cancel_left, norm_mul, Complex.norm_two] at hb
  have hP : ‖proj a‖ ≤ 6 := by linarith [norm_le_add_one hx]
  have hv := parseval_five a
  rw [ha, Int.cast_zero] at hv
  have hs : (∑ k, (a k : ℝ) ^ 2) < 55 := by
    linarith [pow_le_pow_left₀ (norm_nonneg _) hP 2, pow_le_pow_left₀ (norm_nonneg _) hi 2]
  have he : (∑ j, a j ^ 2) < 55 := by exact_mod_cast hs
  refine ⟨by omega, fun j ↦ ?_⟩
  have hj : (a j : ℝ) ^ 2 ≤ ∑ k, (a k : ℝ) ^ 2 :=
    Finset.single_le_sum (f := fun k ↦ (a k : ℝ) ^ 2)
      (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hsq : |(a j : ℝ)| < 8 := by
    nlinarith [sq_abs (a j : ℝ)]
  have : |a j| < 8 := by exact_mod_cast hsq
  omega

private abbrev Quad := Zsqrtd 5

private noncomputable def value : Quad →+* ℝ := Zsqrtd.toReal (by decide)

private theorem value_pair (a b : ℤ) : value ⟨a, b⟩ = a + b * Real.sqrt 5 := by
  change (a : ℝ) + b * Real.sqrt (((5 : ℤ) : ℝ)) = _
  norm_num

private def nonneg (q : Quad) : Bool :=
  if 0 ≤ q.im then decide (0 ≤ q.re ∨ q.re ^ 2 ≤ 5 * q.im ^ 2)
  else decide (0 ≤ q.re ∧ 5 * q.im ^ 2 ≤ q.re ^ 2)

private theorem nonneg_iff (q : Quad) : nonneg q = true ↔ 0 ≤ value q := by
  obtain ⟨a, b⟩ := q
  rw [value_pair]
  have hsq : ((b : ℝ) * Real.sqrt 5) ^ 2 = 5 * (b : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), mul_comm]
  simp only [nonneg]
  split_ifs with hb <;> rw [decide_eq_true_eq]
  · have h : 0 ≤ (b : ℝ) * Real.sqrt 5 :=
      mul_nonneg (by exact_mod_cast hb) (Real.sqrt_nonneg _)
    by_cases ha : 0 ≤ a
    · exact iff_of_true (Or.inl ha) (add_nonneg (by exact_mod_cast ha) h)
    · rw [or_iff_right ha]
      have h' : (a : ℝ) < 0 := by exact_mod_cast lt_of_not_ge ha
      rw [add_comm, ← neg_le_iff_add_nonneg, ← sq_le_sq₀ (neg_nonneg.mpr h'.le) h, neg_sq, hsq]
      norm_cast
  · have h : (b : ℝ) * Real.sqrt 5 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (lt_of_not_ge hb).le) (Real.sqrt_nonneg _)
    by_cases ha : 0 ≤ a
    · rw [and_iff_right ha, ← neg_le_iff_add_nonneg,
        ← sq_le_sq₀ (neg_nonneg.mpr h) (by exact_mod_cast ha : (0 : ℝ) ≤ a), neg_sq, hsq]
      norm_cast
    · have h' : (a : ℝ) < 0 := by exact_mod_cast lt_of_not_ge ha
      exact iff_of_false (fun g ↦ ha g.1) (by linarith)

private def realPart (a : Label) : Quad :=
  ⟨4 * a 0 - a 1 - a 2 - a 3 - a 4, a 1 + a 4 - a 2 - a 3⟩

private theorem realPart_spec (a : Label) : value (realPart a) = 4 * (proj a).re := by
  rw [realPart, value_pair, proj_apply, Complex.re_sum, Fin.sum_univ_five]
  simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero,
    dir_zero, Complex.one_re, show dir 1 = zeta by simp [dir], show dir 2 = zeta ^ 2 from rfl,
    show dir 3 = zeta ^ 3 from rfl, show dir 4 = zeta ^ 4 from rfl,
    re_zeta, re_zeta_sq, re_zeta_pow_three, re_zeta_pow_four, Real.goldenRatio]
  push_cast
  ring

private def physicalSq (a : Label) : Quad := realPart (convolution a fun i ↦ a (-i))

private theorem physicalSq_spec (a : Label) : value (physicalSq a) = 4 * ‖proj a‖ ^ 2 := by
  have hc : proj (fun i ↦ a (-i)) = conj (proj a) := by
    rw [proj_apply, proj_apply, map_sum]
    refine Fintype.sum_equiv (Equiv.neg (Fin 5)) _ _ fun j ↦ ?_
    have he : conj (dir (-j)) = dir j := by simpa using dir_mul_conj_dir (-j) 0
    simp [he]
  rw [physicalSq, realPart_spec, proj_convolution, hc, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

private def internalSq (a : Label) : Quad :=
  ((10 * ∑ j, a j ^ 2 : ℤ) : Quad) - physicalSq a

private theorem internalSq_spec {a : Label} (ha : weight a = 0) :
    value (internalSq a) = 4 * ‖internal a‖ ^ 2 := by
  have hv := parseval_five a
  rw [ha, Int.cast_zero] at hv
  rw [internalSq, map_sub, map_intCast, physicalSq_spec]
  push_cast
  linarith

/-- Eight times the seed and radius, clearing all denominators. -/
structure Window where
  base : Zsqrtd 5
  rad : Zsqrtd 5

def pairWindow : Window := ⟨40, 32⟩
def tripleWindow : Window := ⟨⟨-45, -1⟩, ⟨37, 1⟩⟩

private def fits (w : Window) (a : Label) (center : Quad) : Bool :=
  let d := w.base - center
  nonneg (w.rad ^ 2 - (d ^ 2 + 8 * d * realPart a + 64 * physicalSq a))

private theorem fits_iff {w : Window} {x r c : ℝ} {center : Quad} (a : Label)
    (hx : value w.base = 8 * x) (hr : value w.rad = 8 * r)
    (hc : value center = 8 * c) (hr₀ : 0 ≤ r) :
    fits w a center = true ↔ ‖(x : ℂ) + 2 * proj a - c‖ ≤ r := by
  simp only [fits, nonneg_iff, map_sub, map_pow, map_add, map_mul, map_ofNat, hx, hr, hc,
    realPart_spec, physicalSq_spec]
  rw [← sq_le_sq₀ (norm_nonneg _) hr₀, Complex.sq_norm, Complex.sq_norm]
  norm_num [Complex.normSq_apply]
  constructor <;> intro h <;> linarith

private def test (w : Window) (a : Label) : Bool :=
  nonneg (400 - internalSq a) && (fits w a (-8) || fits w a 8)

private theorem test_iff {w : Window} {x r : ℝ}
    (hx : value w.base = 8 * x) (hr : value w.rad = 8 * r)
    (hn : necklaceRadius 5 ≤ r) (hr₀ : 0 ≤ r) (ht : seedThreshold 5 x ≤ r)
    {a : Label} (ha : weight a = 0) :
    test w a = true ↔ internal a ∈ sample x 0 r ∧ ‖internal a‖ ≤ 10 := by
  have h₁ : value (-8) = 8 * (-1) := by norm_num [map_ofNat]
  have h₂ : value 8 = 8 * 1 := by norm_num [map_ofNat]
  simp only [test, Bool.and_eq_true, Bool.or_eq_true, nonneg_iff, map_sub, map_ofNat,
    internalSq_spec ha, fits_iff a hx hr h₁ hr₀, fits_iff a hx hr h₂ hr₀,
    Complex.ofReal_neg, Complex.ofReal_one, sub_neg_eq_add, disk_test hn ht ha]
  rw [and_comm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 10)]
  exact and_congr_right fun _ ↦ by constructor <;> intro h <;> linarith

private def entries : List ℤ := (List.range 15).map fun (k : ℕ) ↦ (k : ℤ) - 7

private def labels : List Label :=
  entries.flatMap fun a ↦ entries.flatMap fun b ↦ entries.flatMap fun c ↦
    entries.map fun d ↦ ![a, b, c, d, -(a + b + c + d)]

private theorem labels_weight {a : Label} (ha : a ∈ labels) : weight a = 0 := by
  simp only [labels, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨u, -, v, -, w, -, z, -, rfl⟩ := ha
  rw [weight_apply, Fin.sum_univ_five]
  simp

private theorem mem_labels {a : Label} (ha : weight a = 0) (hb : ∀ j, |a j| ≤ 7) : a ∈ labels := by
  have he (j : Fin 5) : a j ∈ entries := by
    have := abs_le.mp (hb j)
    rw [entries, List.mem_map]
    refine ⟨(a j + 7).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega
  simp only [labels, List.mem_flatMap, List.mem_map]
  refine ⟨_, he 0, _, he 1, _, he 2, _, he 3, ?_⟩
  rw [weight_apply, Fin.sum_univ_five] at ha
  funext j
  fin_cases j <;> first | rfl | exact (neg_eq_iff_add_eq_zero.mpr ha)

def crop (w : Window) : List Label :=
  labels.filter fun a ↦ decide ((∑ j, a j ^ 2) ≤ 54) && test w a

private theorem crop_iff {w : Window} {x r : ℝ}
    (hx : value w.base = 8 * x) (hr : value w.rad = 8 * r) (hn : necklaceRadius 5 ≤ r)
    (hr₀ : 0 ≤ r) (hr₅ : r ≤ 5) (ht : seedThreshold 5 x ≤ r) (a : Label) :
    a ∈ crop w ↔ weight a = 0 ∧ internal a ∈ sample x 0 r ∧ ‖internal a‖ ≤ 10 := by
  simp only [crop, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨ha, -, h⟩
    exact ⟨labels_weight ha, (test_iff hx hr hn hr₀ ht (labels_weight ha)).mp h⟩
  · rintro ⟨ha, hm, hi⟩
    obtain ⟨he, hb⟩ := search_bound (criticalRadius_five_lt_necklaceRadius.trans_le hn)
      ht hr₅ ha hm hi
    exact ⟨mem_labels ha hb, he, (test_iff hx hr hn hr₀ ht ha).mpr ⟨hm, hi⟩⟩

theorem pair_crop (a : Label) :
    a ∈ crop pairWindow ↔ weight a = 0 ∧ internal a ∈ sample 5 0 4 ∧ ‖internal a‖ ≤ 10 := by
  have hn : necklaceRadius 5 ≤ 4 := by
    rw [necklaceRadius_five]
    have h : Real.sqrt (4 - Real.sqrt 5) ≤ 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith [Real.sqrt_nonneg 5]⟩
    linarith
  simpa using crop_iff (x := 5) (w := pairWindow) (by norm_num [pairWindow, map_ofNat])
    (by norm_num [pairWindow, map_ofNat]) hn (by norm_num) (by norm_num)
    (by simpa using threshold_five.le) a

theorem triple_crop (a : Label) :
    a ∈ crop tripleWindow ↔
      weight a = 0 ∧ internal a ∈ sample seed 0 radius ∧ ‖internal a‖ ≤ 10 := by
  have hx : value tripleWindow.base = 8 * (-1 - radius) := by
    norm_num [tripleWindow, value_pair, radius, Real.goldenRatio]
    ring
  have hr : value tripleWindow.rad = 8 * radius := by
    norm_num [tripleWindow, value_pair, radius, Real.goldenRatio]
    ring
  have he : ((-1 - radius : ℝ) : ℂ) = seed := by push_cast; rfl
  simpa only [he] using crop_iff hx hr necklace_lt_radius.le (by linarith [radius_bounds.1])
    radius_bounds.2.le (by rw [he]; exact threshold_seed.le) a

/-- Direct identification of the plotted sets with the two circular crops. -/
theorem crop_images :
    internal '' {a | a ∈ crop pairWindow} = sample 5 0 4 ∩ closedBall 0 10 ∧
      internal '' {a | a ∈ crop tripleWindow} = sample seed 0 radius ∩ closedBall 0 10 := by
  have eq (w : Window) (x : ℂ) (r : ℝ)
      (h : ∀ a, a ∈ crop w ↔ weight a = 0 ∧ internal a ∈ sample x 0 r ∧ ‖internal a‖ ≤ 10) :
      internal '' {a | a ∈ crop w} = sample x 0 r ∩ closedBall 0 10 := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨-, hm, hi⟩ := (h a).mp ha
      exact ⟨hm, by simpa using hi⟩
    · rintro ⟨hm, hi⟩
      obtain ⟨a, ha, rfl, hy⟩ := hm
      exact ⟨a, (h a).mpr ⟨ha, ⟨a, ha, rfl, hy⟩, by simpa using hi⟩, rfl⟩
  exact ⟨eq _ _ _ pair_crop, eq _ _ _ triple_crop⟩

theorem forced_tips {p : ℂ} (hp : seedThreshold 5 p ≤ 4) (hq : seedThreshold 5 (p - 10) ≤ 4) :
    p = 5 := by
  have h := parallelogram_law_with_norm ℝ (p - 5) 5
  rw [sub_add_cancel, show p - 5 - 5 = p - 10 by ring] at h
  norm_num at h
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_le_add_one hp) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_le_add_one hq) 2
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (p - 5)]))

#print axioms offset
#print axioms pair_iff
#print axioms vertices
#print axioms triangle_iff
#print axioms pairs_recur
#print axioms forced_anchor
#print axioms disk_test
#print axioms search_bound
#print axioms pair_crop
#print axioms triple_crop
#print axioms crop_images
#print axioms forced_tips

/-! ## Finite replay and rendering -/

private def starts (w : Window) (spots : List Label) (d : Label) : List Label :=
  spots.filter fun a ↦ test w (a + d)

private def checkData (p t : List Label) : IO Unit := do
  let pp := starts pairWindow p (-cosetOffset)
  let ab := starts tripleWindow t upper
  let ac := starts tripleWindow t lower
  let bc := starts tripleWindow t (lower - upper)
  let abc := ab.filter fun a ↦ test tripleWindow (a + lower)
  let origin := [List.replicate 5 (0 : ℤ)]
  unless p.length == 370 && t.length == 551 &&
      (pp.map List.ofFn) == origin && (abc.map List.ofFn) == origin &&
      [ab.length, ac.length, bc.length] == [13, 13, 69] do
    throw (IO.userError "The crop sizes, anchors or directed pair counts changed")
  for (w, spots, left, right) in [(pairWindow, p, 279, 280), (tripleWindow, t, 435, 430)] do
    unless (spots.filter fun a ↦ fits w a (-8)).length == left &&
        (spots.filter fun a ↦ fits w a 8).length == right &&
        (spots.map List.ofFn).eraseDups.length == spots.length do
      throw (IO.userError "Disk membership or distinctness replay failed")
  IO.println s!"Crops: {p.length} and {t.length} sites. Unique pair and triple at zero."
  IO.println s!"Triangle crop: AB {ab.length}, AC {ac.length}, BC {bc.length}."

private def navy := "#0b1d31"
private def ink := "#193045"
private def ice := "#bfd2e3"
private def mint := "#74e6dc"
private def lavender := "#bbabff"
private def amber := "#ffcf83"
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

private def circle (x y radius : ℤ) (fill : String) (attrs : String := "") : String :=
  s!"<circle cx='{x}' cy='{y}' r='{radius}' fill='{fill}' {attrs}/>\n"

private def arrow (name color : String) : String :=
  s!"<defs><marker id='{name}' viewBox='0 0 10 10' refX='8' refY='5' " ++
    "markerWidth='5' markerHeight='5' orient='auto'>" ++
    path "M0 0L10 5L0 10Z" "none" 0 color ++ "</marker></defs>\n"

private def frame (title desc body : String) : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' width='1600' height='940' " ++
  "viewBox='0 0 1600 940' font-family='Helvetica,Arial,sans-serif' " ++
  "role='img' aria-labelledby='title desc'>\n" ++
  s!"<title id='title'>{title}</title>\n<desc id='desc'>{desc}</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6.3 Astra -->\n" ++
  "<rect width='1600' height='940' fill='white'/>\n" ++
  s!"<rect width='760' height='940' fill='{navy}'/>\n" ++ body ++ "</svg>\n"

private def header (light : Bool) (tag title subtitle : String) : String :=
  let x := if light then 812 else 48
  label x 53 tag (if light then teal else mint) 17 700 ++
  label x 103 title (if light then ink else "white") 38 700 ++
  label x 143 subtitle (if light then ink else ice) 21

/-- Internal coordinates in tenths of a pixel. The five roots are rounded to
millionths here only. The SVG vertical coordinate runs downwards. -/
private def point (a : Label) : ℤ × ℤ :=
  let u := 1000000 * a 0 - 809017 * (a 1 + a 4) + 309017 * (a 2 + a 3)
  let v := 587785 * (a 1 - a 4) - 951057 * (a 2 - a 3)
  let scale := fun z : ℤ ↦ (295 * z + 500000) / 1000000
  (3800 + scale u, 4640 - scale v)

private def decimal (n : ℤ) : String := s!"{n / 10}.{n % 10}"

private def pos (a : Label) : String :=
  let p := point a
  s!"{decimal p.1} {decimal p.2}"

private def diskColor (w : Window) (a : Label) : String :=
  if fits w a (-8) then (if fits w a 8 then "#dfeef8" else mint) else lavender

private def dot (w : Window) (a : Label) : String :=
  let (x, y) := point a
  s!"<circle cx='{decimal x}' cy='{decimal y}' r='3.4' fill='{diskColor w a}'>" ++
    s!"<title>{List.ofFn a}</title></circle>\n"

private def marker (x y : ℤ) (name : String) (dark : Bool) : String :=
  let fg := if dark then navy else "white"
  let bg := if dark then amber else ochre
  let size := if dark then 9 else 12
  circle x y size bg s!"stroke='{fg}' stroke-width='1'" ++
    label x (y + if dark then 5 else 6) name fg (if dark then 14 else 16) 700 "middle"

private def markSite (a : Label) (name : String) : String :=
  s!"<g transform='translate({pos a})'><title>{List.ofFn a}</title>\n" ++
    marker 0 0 name true ++ "</g>\n"

private def legend : String :=
  path "M48 784H712" "#45647b" ++
  label 48 816 "Physical disk" ice 18 700 ++
  circle 202 810 5 mint ++ label 218 816 "Left only" ice 18 ++
  circle 342 810 5 "#dfeef8" ++ label 358 816 "Both" ice 18 ++
  circle 453 810 5 lavender ++ label 469 816 "Right only" ice 18 ++
  circle 614 810 6 amber ++ label 630 816 "Pattern" ice 18

private def field (w : Window) (spots : List Label) (overlay marks : String) : String :=
  circle 380 464 295 "none" "stroke='#48657b' stroke-width='1.3' stroke-dasharray='3 5'" ++
  overlay ++ "<g stroke='#0b1d31' stroke-width='.85'>\n" ++
  String.join (spots.map (dot w)) ++ "</g>\n" ++ marks ++ legend

private def pairField (p : List Label) : String :=
  header false "FIVEFOLD ORBIT   /   INTERNAL CHART 0" "An ordered pair with no repeats"
    s!"Radius 4     ·     Seed 5     ·     {p.length} sites within 10 of the origin" ++
  arrow "internal" amber ++
  field pairWindow p
    (path "M380 464H250" amber 3 "none" "marker-end='url(#internal)'")
    (markSite 0 "A" ++ markSite (-cosetOffset) "B") ++
  label 48 861 "A = 0   ·   B = −5" amber 24 700 ++
  label 273 861 "The internal displacement is −5." "white" 21 ++
  label 48 902 "Only t = 0 puts both t and t − 5 in the full chart." ice 21

private def tripleField (t : List Label) : String :=
  let others := (starts tripleWindow t upper).filter fun a ↦ List.ofFn a != List.replicate 5 0
  let copies := String.join (others.map fun a ↦
    path s!"M{pos a}L{pos (a + upper)}" "#8bb9cf" 2 "none" "stroke-dasharray='5 4'")
  let shape := path s!"M{pos 0}L{pos upper}L{pos lower}Z" amber 3 amber "fill-opacity='.12'"
  header false "FIVEFOLD ORBIT   /   INTERNAL CHART 0" "One triangle, many pairs"
    s!"Radius r     ·     Seed −1 − r     ·     {t.length} sites within 10 of the origin" ++
  field tripleWindow t (copies ++ shape)
    (markSite 0 "A" ++ markSite upper "B" ++ markSite lower "C") ++
  label 48 860 "A = 0   ·   B = 5 + δ   ·   C = 5 − δ" amber 22 700 ++
  label 428 860 "δ = ζ² − ζ³,    ζ = exp(2πi/5)" ice 20 ++
  path "M48 895h39" "#8bb9cf" 2 "none" "stroke-dasharray='5 4'" ++
  label 100 902 s!"The {others.length} other copies of AB in this crop" ice 21

private def unionDisks (s r : ℤ) : String :=
  circle (1180-s) 398 r "#d5f3ee" "fill-opacity='.85'" ++
  circle (1180+s) 398 r "#e7e3ff" "fill-opacity='.65'" ++
  circle (1180-s) 398 r "none" "stroke='#34988e' stroke-width='2'" ++
  circle (1180+s) 398 r "none" "stroke='#817dc8' stroke-width='2'" ++
  path "M920 398H1440" "#a2b6c5" 1 "none" "stroke-dasharray='4 5'"

private def centers (s : ℤ) : String :=
  circle (1180-s) 398 5 teal ++ circle (1180+s) 398 5 "#534f94" ++
  label (1180-s) 429 "−1" teal 21 700 "middle" ++
  label (1180+s) 429 "+1" "#534f94" 21 700 "middle"

private def pairDiagram : String :=
  header true "PHYSICAL PLANE   /   CLOSED DISKS" "Only the opposite tips fit"
    "The same labels move the physical point 10 units to the left." ++
  unionDisks 52 208 ++
  path "M1128 398V190M1232 398V190" "#6e8799" 2 "none" "stroke-dasharray='5 5'" ++
  label 1108 300 "4" teal 22 700 "end" ++ label 1252 300 "4" "#534f94" 22 700 ++
  arrow "physical" ochre ++
  path "M1440 398H940" ochre 3 "none" "marker-end='url(#physical)'" ++
  centers 52 ++ marker 1440 398 "A" false ++ marker 920 398 "B" false ++
  label 1466 406 "+5" ochre 22 700 ++ label 894 406 "−5" ochre 22 700 "end" ++
  path "M920 417V633M1440 417V633" "#8198aa" 1 "none" "stroke-dasharray='4 5'" ++
  path "M920 621V636M920 629H1148M1212 629H1440M1440 621V636" ink 2 ++
  label 1180 637 "10" ink 24 700 "middle" ++
  label 1180 682 "The separation equals the full width of the two disks." ink 21 400 "middle" ++
  path "M812 712H1548" rule ++
  label 812 756 "PLACE A AT p AND B AT p − 10" teal 17 700 ++
  label 812 804 "Re p ≤ 5      and      Re(p − 10) ≥ −5" ink 29 700 ++
  label 812 852 "Both inequalities must be equalities. Only p = 5 works." ink 21 ++
  label 812 893 "The seed is already at 5, so the internal shift must be zero." ink 21

private def tripleDiagram : String :=
  header true "PHYSICAL PLANE   /   CLOSED DISKS" "Three rim contacts fix the triangle"
    "r = (18 + φ)/4     ·     φ = (1 + √5)/2" ++
  unionDisks 44 216 ++
  path "M920 398L1360 231V565Z" ochre 3 "#ffcf83" "fill-opacity='.17'" ++
  path "M920 398H1360" "#6e8799" 1 "none" "stroke-dasharray='4 4'" ++
  path "M1224 398L1360 231M1224 398H1360" "#534f94" 2 ++
  path "M1348 398V386H1360" "#534f94" 1 ++
  label 1274 302 "r" "#534f94" 22 700 "end" ++
  label 1291 427 "8 − r" "#534f94" 19 700 "middle" ++
  label 1377 317 "h" ochre 22 700 ++
  centers 44 ++ marker 920 398 "A" false ++ marker 1360 231 "B" false ++
  marker 1360 565 "C" false ++
  label 896 406 "−1 − r" ochre 21 700 "end" ++
  label 1383 238 "9 − r + ih" ochre 21 700 ++
  label 1383 572 "9 − r − ih" ochre 21 700 ++
  label 1180 653 "B and C lie 10 units to the right of A, at heights ±h." ink 21 400 "middle" ++
  label 1180 687 "h² = 8 + 4φ     ·     (8 − r)² + h² = r²" ink 23 700 "middle" ++
  path "M812 712H1548" rule ++
  label 812 751 "PLACE A AT u + iv, WITH u ≥ −1 − r" teal 17 700 ++
  label 812 792 "Average the two squared distance bounds from the right centre." ink 21 ++
  label 812 834 "(u + 9)² + v² ≤ (8 − r)²" ink 28 700 ++
  label 1163 833 "Only u = −1 − r and v = 0 fit." ink 21 ++
  label 812 893 "Every occupied pair recurs with bounded gaps. The triple occurs once."
    teal 21 700

private def pairPlate (p : List Label) : String :=
  frame "A unique ordered pair in a fivefold orbit"
    ("Chart zero at radius four from seed five. The 370 internal sites within ten of zero " ++
      "include just one ordered pair with displacement minus five. Its physical displacement " ++
      "is minus ten, so the only placement uses both outer tips of the closed disks.")
    (pairField p ++ pairDiagram)

private def triplePlate (t : List Label) : String :=
  frame "A unique triangle in a fivefold orbit where all pairs recur"
    ("Chart zero at radius (18 plus the golden ratio) divided by four from the left tip. " ++
      "Among the 551 internal sites within ten of zero, dashed segments mark twelve further " ++
      "translations of AB. The full triangle occurs only once anywhere in the chart. " ++
      "Averaging the physical tests on B and C forces A to the left tip. Every occupied " ++
      "pair has bounded gaps in the whole chart.")
    (tripleField t ++ tripleDiagram)

def render (check : Bool) : IO Unit := do
  let p := crop pairWindow
  let t := crop tripleWindow
  checkData p t
  let plates := [("fivefold-pair", pairPlate p), ("fivefold-triangle", triplePlate t)]
  for (name, body) in plates do
    let file := s!"notes/figures/physics/{name}.svg"
    if check then
      unless (← IO.FS.readBinFile file) == body.toUTF8 do
        throw (IO.userError s!"{file} differs from its replay")
    else
      IO.FS.writeFile file body

end InversePlate

def main : List String → IO Unit
  | ["--plate"] => InversePlate.render false
  | ["--check"] => InversePlate.render true
  | _ => throw (IO.userError "Use InversePlate.lean --plate or --check")

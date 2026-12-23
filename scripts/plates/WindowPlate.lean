/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls.AdaptiveReadout
import TDCSG.Walls.Coset
import TDCSG.Walls.GoldenPairBasic
import TDCSG.Physics.TwoSites
import Mathlib.NumberTheory.Zsqrtd.ToReal

/-!
# Adaptive parity and joint occupation in fivefold windows

Use `lake env lean --run scripts/plates/WindowPlate.lean --plate` to draw both plates.
The `--check` mode repeats the finite tests and compares the SVGs byte for byte.
-/

open Metric Set TDCSG TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label TDCSG.Supercritical
open TDCSG.Five.GoldenPair TDCSG.Walls.OrbitMeter TDCSG.Walls.OrbitRow
open TDCSG.Walls.AdaptiveReadout
open TDCSG.Walls.StarModel
open scoped ComplexConjugate goldenRatio

namespace WindowPlate

/-! ## Complete circular crops

The quadratic integer tests and the enumeration below adapt
`scripts/plates/InversePlate.lean` by Eric Vergo and OpenAI GPT-6.3 Astra.
-/

private def entries (n : ℕ) : List ℤ := (List.range (2 * n + 1)).map fun (k : ℕ) ↦ (k : ℤ) - n

private def labels (n : ℕ) : List Label :=
  (entries n).flatMap fun a ↦ (entries n).flatMap fun b ↦ (entries n).flatMap fun c ↦
    (entries n).map fun d ↦ ![a, b, c, d, -(a + b + c + d)]

private theorem labels_weight {n : ℕ} {a : Label} (ha : a ∈ labels n) : weight a = 0 := by
  simp only [labels, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨u, -, v, -, w, -, z, -, rfl⟩ := ha
  rw [weight_apply, Fin.sum_univ_five]
  simp

private theorem mem_labels {n : ℕ} {a : Label} (ha : weight a = 0) (hb : ∀ j, |a j| ≤ n) :
    a ∈ labels n := by
  have he (j : Fin 5) : a j ∈ entries n := by
    have := abs_le.mp (hb j)
    rw [entries, List.mem_map]
    refine ⟨(a j + n).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega
  simp only [labels, List.mem_flatMap, List.mem_map]
  refine ⟨_, he 0, _, he 1, _, he 2, _, he 3, ?_⟩
  rw [weight_apply, Fin.sum_univ_five] at ha
  funext j
  fin_cases j <;> first | rfl | exact (neg_eq_iff_add_eq_zero.mpr ha)

private theorem image_of_test {r : ℝ} {x : ℂ} {s : List Label}
    (h : ∀ a, a ∈ s ↔ weight a = 0 ∧ internal a ∈ row r x ∧ ‖internal a‖ ≤ 9) :
    internal '' {a | a ∈ s} = row r x ∩ closedBall 0 9 := by
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨-, hm, hi⟩ := (h a).mp ha
    exact ⟨hm, by simpa using hi⟩
  · rintro ⟨⟨a, ha, rfl, hy⟩, hi⟩
    exact ⟨a, (h a).mpr ⟨ha, ⟨a, ha, rfl, hy⟩, by simpa using hi⟩, rfl⟩

/-- An inexpensive prefilter common to all eight searches. -/
theorem energy_bound {t : ℝ} {x : ℂ} (ht : t ≤ 5) (hx : ‖x‖ ≤ 9 / 2) {a : Label}
    (ha : weight a = 0) (hm : internal a ∈ row t x) (hi : ‖internal a‖ ≤ 9) :
    (∑ j, a j ^ 2) ≤ 43 := by
  have hu := norm_le_add_one ((internal_mem_row_iff ha).mp hm)
  have h := norm_add_le (2 * proj a - x) x
  rw [sub_add_cancel, norm_mul, Complex.norm_two] at h
  have hp : ‖proj a‖ ≤ 21 / 4 := by linarith
  have hv := parseval_five a
  rw [ha, Int.cast_zero] at hv
  have hs : (∑ j, (a j : ℝ) ^ 2) < 44 := by
    linarith [pow_le_pow_left₀ (norm_nonneg _) hp 2, pow_le_pow_left₀ (norm_nonneg _) hi 2]
  have : (∑ j, a j ^ 2) < 44 := by exact_mod_cast hs
  omega

private def candidates (n : ℕ) := (labels n).filter fun a ↦ decide ((∑ j, a j ^ 2) ≤ 43)

/-- All labels for the displayed translate, in lexicographic order. -/
def firstCrop (i : Fin 6) := (candidates 5).filter (inCrop i)

theorem firstCrop_iff (i : Fin 6) (a : Label) :
    a ∈ firstCrop i ↔ weight a = 0 ∧ internal a ∈ observation i ∧ ‖internal a‖ ≤ 9 := by
  simp only [firstCrop, candidates, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨ha, -⟩, h⟩
    exact ⟨labels_weight ha, (inCrop_iff (labels_weight ha) i).mp h⟩
  · rintro ⟨ha, hm, hi⟩
    refine ⟨⟨mem_labels ha (abs_le_five_of_mem_crop ha hm hi), ?_⟩, (inCrop_iff ha i).mpr ⟨hm, hi⟩⟩
    rw [observation_eq_row] at hm
    apply energy_bound _ _ ha hm hi
    · rw [radius, Real.sqrt_le_iff]
      norm_num
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      have h : offset 1 = 0 := by simp [offset, multipliers]
      constructor <;> linarith [offset_span i 1, offset_span 1 i]

theorem first_image (i : Fin 6) :
    internal '' {a | a ∈ firstCrop i} = observation i ∩ closedBall 0 9 := by
  rw [observation_eq_row]
  apply image_of_test
  intro a
  rw [firstCrop_iff, observation_eq_row]

theorem marked (j : Fin 3) (i : Fin 6) : probeLabel j ∈ firstCrop i ↔ answerTable j i = true := by
  rw [firstCrop_iff, and_iff_right (weight_probeLabel j), ← probeAnswer_eq_table, probeAnswer_iff]
  exact and_iff_left (norm_probe_lt_nine j).le

open Classical in
theorem tree (i : Fin 6) : Even i.val ↔ if probeLabel 0 ∈ firstCrop i then
    probeLabel 1 ∈ firstCrop i else probeLabel 2 ∉ firstCrop i := by
  have h j : probeLabel j ∈ firstCrop i ↔ probe j ∈ observation i := by
    rw [marked, ← probeAnswer_eq_table, probeAnswer_iff]
  simp only [h, adaptive_decodes i]

theorem collision (u : Fin 2 → ℂ) :
    ∃ i : Fin 5, ∀ j, u j ∈ observation i.castSucc ↔ u j ∈ observation i.succ :=
  fixed_pair_collides u

/-! ## Physical tests after occupation at the origin -/

theorem displacement : internal cosetOffset = 5 ∧ 2 * proj cosetOffset = 10 := by
  have h : internal (cosetOffset - (5 : ℕ) • basis 0) = 0 := by
    rw [internal_eq_zero_iff_proj_eq_zero, map_sub, proj_cosetOffset, map_nsmul, proj_basis]
    norm_num [nsmul_eq_mul]
  rw [internal_sub, internal_nsmul, internal_basis, dir_zero] at h
  norm_num at h
  exact ⟨sub_eq_zero.mp h, by norm_num [proj_cosetOffset]⟩

private theorem four_le_union {t : ℝ} (ht : 4 ≤ t) : closedSublevel t = closedUnion t := by
  have hr : radius ≤ 4 := by
    rw [radius, Real.sqrt_le_iff]
    norm_num
  have hn : necklaceRadius 5 ≤ t := necklaceRadius_le_radius.trans (hr.trans ht)
  exact (closedSublevel_eq_closedUnion_iff
    (criticalRadius_five_lt_necklaceRadius.le.trans hn)).mpr hn

theorem origin (t : ℝ) (x : ℂ) : 0 ∈ row t x ↔ x ∈ closedSublevel t := by
  have h₀ : internal 0 = 0 := (internal_eq_zero_iff_proj_eq_zero _).mpr (map_zero _)
  simpa only [h₀, map_zero, mul_zero, zero_sub, closedSublevel, mem_ofPred_eq,
    seedThreshold_neg] using (internal_mem_row_iff (r := t) (x := x) (map_zero weight))

theorem gates (x : ℂ) (t : ℝ) :
    (0 ∈ row 4 x ↔ x ∈ closedSublevel 4) ∧
    (5 ∈ row t x ↔ 10 - x ∈ closedSublevel t) := by
  refine ⟨origin _ _, ?_⟩
  simpa only [displacement.1, displacement.2] using
    (internal_mem_row_iff (r := t) (x := x) weight_cosetOffset)

/-- Only the disks with centers 1 and 9 can meet. -/
theorem facing {t : ℝ} (ht : 4 ≤ t) (ht' : t ≤ 5) :
    {x : ℂ | 0 ∈ row 4 x ∧ 5 ∈ row t x} = closedBall 1 4 ∩ closedBall 9 t := by
  ext x
  simp only [mem_ofPred_eq, (gates x t).1, (gates x t).2, four_le_union ht,
    four_le_union (le_refl 4), closedUnion, diskUnion, mem_union, leftDisk, rightDisk, leftCenter,
    rightCenter, mem_inter_iff, mem_closedBall, dist_eq_norm,
    show 10 - x - (-1) = 11 - x by ring, show 10 - x - 1 = 9 - x by ring,
    norm_sub_rev (11 : ℂ) x, norm_sub_rev (9 : ℂ) x]
  have sep (a b : ℂ) (h : 9 < ‖a - b‖) (ha : ‖x - a‖ ≤ 4) (hb : ‖x - b‖ ≤ t) : False := by
    have htri := norm_sub_le_norm_sub_add_norm_sub a x b
    rw [norm_sub_rev a x] at htri
    linarith
  constructor
  · rintro ⟨hl | hl, hr | hr⟩
    · exact (sep (-1) 11 (by norm_num) hl hr).elim
    · exact (sep (-1) 9 (by norm_num) hl hr).elim
    · exact (sep 1 11 (by norm_num) hl hr).elim
    · exact ⟨hl, hr⟩
  · exact fun h ↦ ⟨Or.inr h.1, Or.inr h.2⟩

theorem tangent (x : ℂ) : 0 ∈ row 4 x ∧ 5 ∈ row 4 x ↔ x = 5 := by
  change x ∈ {y : ℂ | 0 ∈ row 4 y ∧ 5 ∈ row 4 y} ↔ _
  rw [facing le_rfl (by norm_num), mem_inter_iff, mem_closedBall, mem_closedBall,
    dist_eq_norm, dist_eq_norm]
  constructor
  · rintro ⟨h₁, h₂⟩
    have h := parallelogram_law_with_norm ℝ (x - 5) 4
    rw [show x - 5 + 4 = x - 1 by ring, show x - 5 - 4 = x - 9 by ring] at h
    norm_num at h
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (x - 5), norm_nonneg (x - 1), norm_nonneg (x - 9)]
  · rintro rfl
    norm_num

theorem lens : closedBall (9 / 2 : ℂ) (1 / 2) ⊆ {x : ℂ | 0 ∈ row 4 x ∧ 5 ∈ row 5 x} := by
  rw [facing (by norm_num) le_rfl]
  apply subset_inter <;> apply closedBall_subset_closedBall' <;>
    norm_num [dist_eq_norm, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_one,
      ← Complex.ofReal_sub]

theorem example_bits :
    (0 ∈ row 4 (9 / 2) ∧ 5 ∉ row 4 (9 / 2)) ∧
    (0 ∈ row 5 (9 / 2) ∧ 5 ∈ row 5 (9 / 2)) := by
  obtain ⟨h, h'⟩ := lens (mem_closedBall_self (by norm_num))
  have h₀ : (0 : ℂ) ∈ row 5 (9 / 2) := by
    obtain ⟨a, ha, he, hx⟩ := h
    exact ⟨a, ha, he, le_trans (show seedThreshold 5 _ ≤ 4 from hx) (by norm_num)⟩
  exact ⟨⟨h, fun hm ↦ (show (9 / 2 : ℂ) ≠ 5 by norm_num) ((tangent _).mp ⟨h, hm⟩)⟩, h₀, h'⟩

/-! ## Exact arithmetic at the common offset -/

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

/-- Compare squared distances after doubling the test points and both radii. -/
private def secondTest (t : ℕ) (a : Label) : Bool :=
  let sq := physicalSq a
  let re := realPart a
  let fits := fun d : Quad ↦ nonneg (4 * (t : Quad) ^ 2 - (d ^ 2 - 2 * d * re + 4 * sq))
  nonneg (324 - internalSq a) && (fits 7 || fits 11)

private theorem secondTest_iff {t : ℕ} (ht : 4 ≤ t) {a : Label} (ha : weight a = 0) :
    secondTest t a = true ↔ internal a ∈ row t (9 / 2) ∧ ‖internal a‖ ≤ 9 := by
  rw [internal_mem_row_iff ha, four_le_union (by exact_mod_cast ht : (4 : ℝ) ≤ t)]
  simp only [secondTest, Bool.and_eq_true, Bool.or_eq_true, nonneg_iff, map_sub, map_pow,
    map_add, map_mul, map_ofNat, map_natCast, realPart_spec, physicalSq_spec, internalSq_spec ha,
    closedUnion, diskUnion, mem_union, leftDisk, rightDisk, mem_closedBall, dist_eq_norm,
    leftCenter, rightCenter]
  rw [and_comm, ← sq_le_sq₀ (norm_nonneg _) (by positivity : (0 : ℝ) ≤ t),
    ← sq_le_sq₀ (norm_nonneg _) (by positivity : (0 : ℝ) ≤ t),
    ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 9)]
  simp only [Complex.sq_norm]
  norm_num [Complex.normSq_apply]
  exact and_congr (or_congr (by constructor <;> intro h <;> linarith)
    (by constructor <;> intro h <;> linarith)) (by constructor <;> intro h <;> linarith)

/-- The offset and radius give a finite search bound via fivefold Parseval. -/
theorem second_bound {t : ℝ} (ht : t ≤ 5) {a : Label} (ha : weight a = 0)
    (hm : internal a ∈ row t (9 / 2)) (hi : ‖internal a‖ ≤ 9) (j : Fin 5) : |a j| ≤ 6 := by
  have he := energy_bound ht (by norm_num) ha hm hi
  have hj : a j ^ 2 ≤ ∑ k, a k ^ 2 :=
    Finset.single_le_sum (f := fun k ↦ a k ^ 2)
      (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have : |a j| < 7 := by nlinarith [sq_abs (a j)]
  omega

/-- All labels for either branch at physical offset 9/2. -/
def secondCrop (t : ℕ) := (candidates 6).filter (secondTest t)

theorem second_image {t : ℕ} (ht : 4 ≤ t) (ht' : t ≤ 5) :
    internal '' {a | a ∈ secondCrop t} = row t (9 / 2) ∩ closedBall 0 9 := by
  apply image_of_test
  intro a
  simp only [secondCrop, candidates, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨ha, -⟩, h⟩
    exact ⟨labels_weight ha, (secondTest_iff ht (labels_weight ha)).mp h⟩
  · rintro ⟨ha, hm, hi⟩
    have h₅ : (t : ℝ) ≤ 5 := by exact_mod_cast ht'
    exact ⟨⟨mem_labels ha (second_bound h₅ ha hm hi), energy_bound h₅ (by norm_num) ha hm hi⟩,
      (secondTest_iff ht ha).mpr ⟨hm, hi⟩⟩

open MeasureTheory TDCSG.Physics.TwoSites TDCSG.Physics.DiffuseWindow
open scoped InnerProductSpace

/-- A radius-five row can show both hits outside the occupied-origin support of the code. -/
theorem outside_support :
    0 ∈ row 5 (11 / 2) ∧ 5 ∈ row 5 (11 / 2) ∧ (11 / 2 : ℂ) ∉ overlap 4 5 10 := by
  rw [origin, (gates _ _).2, four_le_union (by norm_num : (4 : ℝ) ≤ 5)]
  refine ⟨Or.inr ?_, Or.inr ?_, ?_⟩
  · norm_num [rightDisk, mem_closedBall, dist_eq_norm, rightCenter, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  · norm_num [rightDisk, mem_closedBall, dist_eq_norm, rightCenter, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  · intro h
    have := norm_le_add_one (show seedThreshold 5 (11 / 2) ≤ 4 from h.1)
    norm_num at this

/-- Every individual occupation probability agrees between the two logical letters. -/
theorem single_site (C : Code (pair 4 5)) (z : ℂ) :
    ⟪C.state false, site (pair 4 5) z (C.state false)⟫_ℂ =
    ⟪C.state true, site (pair 4 5) z (C.state true)⟫_ℂ := by
  simp [C.site_entry]

/-- The white panels show the numerator of the joint occupation probability. -/
theorem joint_disks {C : Code (pair 4 5)} {u : ℂ} (h : Swapped C u) (k : Bool) :
    joint C 10 k = volume.real (closedBall (1 : ℂ) 4 ∩ closedBall 9 (pair 4 5 k)) /
      (volume.real (closedSublevel 4) + volume.real (closedSublevel 5)) := by
  have h₁ : 4 ≤ pair 4 5 k := by cases k <;> norm_num [pair]
  have h₂ : pair 4 5 k ≤ 5 := by cases k <;> norm_num [pair]
  have he : overlap 4 (pair 4 5 k) 10 = closedBall 1 4 ∩ closedBall 9 (pair 4 5 k) := by
    rw [← facing h₁ h₂]
    ext x
    exact ((gates x (pair 4 5 k)).1.and (gates x (pair 4 5 k)).2).symm
  rw [joint_eq h (by norm_num), he]

/-- Probabilities of the same two-site event on the two logical basis states. -/
theorem gap {C : Code (pair 4 5)} {u : ℂ} (h : Swapped C u) :
    joint C 10 false = 0 ∧ 1 / 328 ≤ joint C 10 true :=
  joint_four_five h

/-- Failure of the conjunction has positive probability for either logical letter. -/
theorem can_miss {C : Code (pair 4 5)} {u : ℂ} (h : Swapped C u) (k : Bool) :
    joint C 10 k < 1 := by
  refine lt_of_le_of_lt ?_ h.profile_zero_mem.2
  rw [joint_eq h (by norm_num), h.profile_zero, min_eq_left (by norm_num : (4 : ℝ) ≤ 5)]
  exact div_le_div_of_nonneg_right
    (measureReal_mono inter_subset_left (isCompact_closedSublevel 4).measure_lt_top.ne)
    (add_nonneg measureReal_nonneg measureReal_nonneg)

#print axioms energy_bound
#print axioms can_miss
#print axioms origin
#print axioms outside_support
#print axioms single_site
#print axioms joint_disks
#print axioms gap
#print axioms firstCrop_iff
#print axioms first_image
#print axioms marked
#print axioms tree
#print axioms collision
#print axioms displacement
#print axioms gates
#print axioms facing
#print axioms tangent
#print axioms lens
#print axioms example_bits
#print axioms second_bound
#print axioms second_image

/-! ## Finite controls and deterministic SVG output -/

private def found (s : List Label) (a : Label) : Bool :=
  s.any fun b ↦ List.ofFn b == List.ofFn a

private def checkData (crops : List (Fin 6 × List Label)) (r s : List Label) : IO Unit := do
  let counts := crops.map (·.2.length)
  unless counts == [173, 177, 173, 178, 165, 167] && r.length == 298 && s.length == 441 do
    throw (IO.userError s!"Unexpected crop sizes {counts}, {r.length}, {s.length}")
  for c in crops.map Prod.snd ++ [r, s] do
    unless (c.map List.ofFn).eraseDups.length == c.length do
      throw (IO.userError "Repeated label in crop")
  for (i, c) in crops do
    for j in List.finRange 3 do
      unless found c (probeLabel j) == answerTable j i && probeAnswer j i == answerTable j i do
        throw (IO.userError s!"Probe {j} disagrees with the table at input {i}")
    let even := if found c (probeLabel 0) then found c (probeLabel 1) else !found c (probeLabel 2)
    unless even == (i.val % 2 == 0) do
      throw (IO.userError s!"Incorrect parity at input {i}")
  unless found r 0 && !found r cosetOffset && found s 0 && found s cosetOffset &&
      r.all (found s) do
    throw (IO.userError "Incorrect occupation at the two sites or non-nested rows")
  IO.println s!"Six crops {counts}. All 18 probes and all 6 decisions agree."
  IO.println s!"Nested crops {r.length} and {s.length}. Occupation at 0 and 5 is 10 and 11."

private def navy := "#0b1d31"
private def ink := "#193045"
private def ice := "#c1d8e9"
private def slate := "#466276"
private def tint := "#779eb8"
private def mint := "#75ead8"
private def gold := "#ffca68"
private def lilac := "#c9adff"
private def teal := "#006a60"
private def ochre := "#99500d"
private def violet := "#664197"
private def rule := "#c2d2dc"

private def txt (x y : ℤ) (s color : String) (size : ℕ := 22) (weight : ℕ := 400)
    (align : String := "start") : String :=
  s!"<text x='{x}' y='{y}' font-size='{size}' fill='{color}' font-weight='{weight}' " ++
    s!"text-anchor='{align}'>{s}</text>\n"

private def mid (x y : ℤ) (s color : String) (size : ℕ := 22) (weight : ℕ := 400) : String :=
  txt x y s color size weight "middle"

private def line (d color : String) (width : ℕ := 2) (attrs : String := "") : String :=
  s!"<path d='{d}' stroke='{color}' stroke-width='{width}' fill='none' {attrs}/>\n"

private def disk (x y radius : ℤ) (fill : String) (attrs : String := "") : String :=
  s!"<circle cx='{x}' cy='{y}' r='{radius}' fill='{fill}' {attrs}/>\n"

private def frame (split : ℤ) (title desc body : String) : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' width='1800' height='1160' " ++
  "viewBox='0 0 1800 1160' font-family='Helvetica,Arial,sans-serif' " ++
  "role='img' aria-labelledby='title desc'>\n" ++
  s!"<title id='title'>{title}</title>\n<desc id='desc'>{desc}</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6.3 Astra -->\n" ++
  "<rect width='1800' height='1160' fill='white'/>\n" ++
  s!"<rect width='{split}' height='1160' fill='{navy}'/>\n" ++ body ++ "</svg>\n"

private def header (x : ℤ) (tag title sub : String) : String :=
  let light := x > 800
  txt x 53 tag (if light then teal else mint) 18 700 ++
  txt x 107 title (if light then ink else "white") 41 700 ++
  txt x 149 sub (if light then slate else ice) 23

/- Coordinates for drawing only. Round the roots to millionths, then plot to 0.1 px. -/
private def project (a : Label) : ℤ × ℤ :=
  (1000000 * a 0 - 809017 * (a 1 + a 4) + 309017 * (a 2 + a 3),
    587785 * (a 1 - a 4) - 951057 * (a 2 - a 3))

private def scaled (k z : ℤ) : ℤ := (k * z + 500000) / 1000000

private def pos (x y k : ℤ) (a : Label) : ℤ × ℤ :=
  let (u, v) := project a
  (10 * x + scaled (10 * k) u, 10 * y - scaled (10 * k) v)

private def decimal (n : ℤ) : String := s!"{n / 10}.{n % 10}"

private def dot (x y k : ℤ) (a : Label) (color : String) : String :=
  let (u, v) := pos x y k a
  s!"<circle cx='{decimal u}' cy='{decimal v}' r='3' fill='{color}'>" ++
    s!"<title>{List.ofFn a}</title></circle>\n"

private def probeName : Fin 3 → String := !["A", "B", "C"]
private def bright : Fin 3 → String := ![gold, mint, lilac]
private def deep : Fin 3 → String := ![ochre, teal, violet]

private def symbol (j : Fin 3) (hit : Bool) : String :=
  let color := bright j
  let fill := if hit then color else navy
  let shape := match j with
    | 0 => "<circle r='6'/>"
    | 1 => "<rect x='-5.6' y='-5.6' width='11.2' height='11.2'/>"
    | 2 => "<path d='M0 -7.5 L7.5 0 L0 7.5 L-7.5 0 Z'/>"
  s!"<g fill='{fill}' stroke='{color}' stroke-width='2.4' stroke-linejoin='round'>" ++ shape ++
    "</g>\n"

private def queryMark (u v : ℤ) (j : Fin 3) (hit : Bool) : String :=
  s!"<g transform='translate({decimal u} {decimal v})'>" ++
  s!"<title>{probeName j} · {if hit then "occupied" else "empty"}</title>" ++
  symbol j hit ++ "</g>\n"

private def translateField (shared : Std.HashSet (List ℤ)) (i : Fin 6) (c : List Label) : String :=
  let x : ℤ := 175 + 320 * (i.val % 3 : ℕ)
  let y : ℤ := 343 + 409 * (i.val / 3 : ℕ)
  let marks := List.finRange 3
  disk x y 144 "none" "stroke='#506b83' stroke-width='1.5'" ++
  String.join (c.map fun a ↦ dot x y 16 a
    (if shared.contains (List.ofFn a) then tint else "#f0f9ff")) ++
  String.join (marks.map fun j ↦
    let (u, v) := pos x y 16 (probeLabel j)
    queryMark u v j (found c (probeLabel j))) ++
  mid x (y + 183) s!"Input {i}   ·   {c.length} sites" "white" 23 700 ++
  String.join (marks.map fun j ↦
    let u : ℤ := x - 72 + 72 * (j.val : ℤ)
    mid (u - 12) (y + 218) (probeName j) ice 20 700 ++
    queryMark ((u + 11) * 10) ((y + 211) * 10) j (found c (probeLabel j)))

private def translatePanel (crops : List (Fin 6 × List Label)) : String :=
  let sets := crops.map fun p ↦ Std.HashSet.ofList (p.2.map List.ofFn)
  let shared := Std.HashSet.ofList (((crops.head?.map Prod.snd).getD []).map List.ofFn |>.filter
    fun a ↦ sets.all (·.contains a))
  header 48 "FIVEFOLD ORBIT   /   INTERNAL PLANE" "Six translates of one chart"
    "Each view has internal radius 9. The physical disks have radius √(17/2)." ++
  String.join (crops.map fun (i, c) ↦ translateField shared i c) ++
  line "M48 1011 H942" "#415c73" ++
  disk 65 1052 4 tint ++ txt 87 1060 "Present in all six views" ice ++
  disk 510 1052 4 "white" ++ txt 532 1060 "Present in some views" ice ++
  queryMark 650 11010 0 true ++ txt 87 1109 "Filled mark = occupied" ice ++
  queryMark 5100 11010 0 false ++ txt 532 1109 "Open mark = empty" ice

private def decisionTree : String :=
  let node (x y : ℤ) (j : Fin 3) :=
    disk x y 27 (bright j) ++ mid x (y + 9) (probeName j) ink 26 700
  let branch (x y : ℤ) (hit : Bool) :=
    mid x y (if hit then "hit" else "miss") (if hit then teal else slate) 20 700
  let leaf (x : ℤ) (even : Bool) (indices : String) :=
    mid x 423 (if even then "Even" else "Odd") (if even then teal else ink) 24 700 ++
    mid x 455 indices slate 20
  line "M1395 222 L1215 310 M1395 222 L1575 310 M1215 310 L1125 391 M1215 310 L1305 391
    M1575 310 L1485 391 M1575 310 L1665 391" "#8ba7b7" 3 ++
  node 1395 222 0 ++ node 1215 310 1 ++ node 1575 310 2 ++
  branch 1289 249 true ++ branch 1502 249 false ++
  branch 1148 345 true ++ branch 1289 345 false ++
  branch 1508 345 true ++ branch 1649 345 false ++
  leaf 1125 true "i = 2" ++ leaf 1305 false "i = 1, 3" ++
  leaf 1485 false "i = 5" ++ leaf 1665 true "i = 0, 4"

/- The two horizontal intervals for a label are centered at 2 Re P(a) ± 1.
Their common half-width is the square root of 17/2 − (2 Im P(a))². -/
private def slices (a : Label) : ℤ × ℤ :=
  let u := 2 * (1000000 * a 0 + 309017 * (a 1 + a 4) - 809017 * (a 2 + a 3))
  let v := 2 * (951057 * (a 1 - a 4) + 587785 * (a 2 - a 3))
  (u, Nat.sqrt (8500000000000 - v ^ 2).toNat)

private def sampleX (i : Fin 6) : ℤ :=
  1170 + scaled 114 (249224 * multipliers i)

private def sliceRow (j : Fin 3) : String :=
  let y : ℤ := 725 + 76 * (j.val : ℤ)
  let (u, w) := slices (probeLabel j)
  let bar (d : ℤ) :=
    let left := 1170 + scaled 114 (u + d - w)
    let right := 1170 + scaled 114 (u + d + w)
    line s!"M{left} {y} H{right}" (deep j) 8
  mid 1053 (y + 7) (probeName j) (deep j) 25 700 ++
  line s!"M1092 {y} H1746" rule ++ bar (-1000000) ++ bar 1000000 ++
  String.join ((List.finRange 6).map fun i ↦
    let hit := answerTable j i
    disk (sampleX i) (y - 17) 6 (if hit then deep j else "white")
      s!"stroke='{deep j}' stroke-width='2.3'")

private def proofPanel : String :=
  header 1035 "PARITY   /   DECISION TREE" "Two adaptive queries suffice"
    "Ask A first. Its answer selects the second site." ++
  decisionTree ++ line "M1035 493 H1755" rule ++
  txt 1035 548 "Why two fixed sites fail" ink 33 700 ++
  txt 1035 589 "The bars show the physical offsets x that give a hit at each site." slate ++
  txt 1035 627 "x = k (18√5 − 40)    with    k = −2, 0, 2, 4, 5, 6" ink 23 700 ++
  txt 1048 670 "i" slate 21 700 ++
  String.join ((List.finRange 6).map fun i ↦
    mid (sampleX i) 670 (toString i) slate 19 700 ++
    line s!"M{sampleX i} 682 V888" rule 1 "stroke-dasharray='4 5'") ++
  String.join ((List.finRange 3).map sliceRow) ++
  line "M1501 894 V919 M1729 894 V919 M1501 910 H1599 M1631 910 H1729" violet ++
  mid 1615 918 "2" violet 22 700 ++
  txt 1035 965 "The two disk slices are equal intervals shifted by 2." ink ++
  txt 1035 1002 "The offsets span less than 2, so a site switches at most twice." ink ++
  txt 1035 1058 "Two fixed sites can change on at most 4 of the 5 steps." ink 24 700 ++
  txt 1035 1099 "Parity changes on all 5. Reading A, B and C in advance works." teal 22 700

private def firstPlate (crops : List (Fin 6 × List Label)) : String :=
  frame 990 "Two adaptive occupation queries or three fixed ones"
    ("Six radius-nine crops of a fivefold chart. A hits inputs 1, 2, 3. B hits 2 and C hits 5. " ++
     "After a hit at A, even means a hit at B. Otherwise even means a miss at C. " ++
     "The short physical span forces every fixed pair to miss a parity change.")
    (translatePanel crops ++ proofPanel)

private def pairField (small : List Label) (large : Bool) (c : List Label) : String :=
  let y : ℤ := if large then 842 else 392
  let common := Std.HashSet.ofList (small.map List.ofFn)
  let color := if large then lilac else mint
  let status (u v : ℤ) (name : String) (hit : Bool) :=
    let shape := if name == "0" then "<circle r='6'/>" else
      "<path d='M0 -6.7 L6.7 0 L0 6.7 L-6.7 0 Z'/>"
    s!"<g transform='translate({u} {v})' fill='{if hit then gold else navy}' " ++
      s!"stroke='{gold}' stroke-width='2.4' stroke-linejoin='round'>" ++
      s!"<title>Site {name} · {if hit then "occupied" else "empty"}</title>" ++ shape ++ "</g>\n"
  let key (v : ℤ) (name : String) (hit : Bool) :=
    status 533 v name hit ++ txt 558 (v + 7) name "white" 22 700 ++
    txt 599 (v + 7) (if hit then "occupied" else "empty") ice
  disk 264 y 198 "none" "stroke='#506b83' stroke-width='1.5'" ++
  String.join (c.map fun a ↦ dot 264 y 22 a
    (if common.contains (List.ofFn a) then ice else mint)) ++
  status 264 y "0" (found c 0) ++ status 374 y "5" (found c cosetOffset) ++
  txt 524 (y - 100) (if large then "Logical 1" else "Logical 0") "white" 32 700 ++
  txt 524 (y - 60) (if large then "Radius 5" else "Radius 4") color 23 700 ++
  txt 524 (y - 24) s!"{c.length} sites" ice ++
  line s!"M524 {y + 4} H743" "#415c73" ++
  key (y + 48) "0" (found c 0) ++ key (y + 91) "5" (found c cosetOffset)

private def pairPanel (r s : List Label) : String :=
  header 48 "TWO SITES   /   INTERNAL PLANE" "One row, two occupation bits"
    "Both examples use offset x = 4.5 and crop radius 9." ++
  pairField r false r ++ pairField r true s ++
  line "M48 1068 H760" "#415c73" ++
  disk 60 1104 4 ice ++ txt 77 1112 "In both rows" ice ++
  disk 278 1104 4 mint ++ txt 295 1112 "Only at radius 5" ice ++
  disk 531 1104 6 gold ++ txt 549 1112 "Probed sites" ice

/- Physical coordinates: the origin is at 1106 and the scale is 36 pixels per unit. -/
private def physicalDiagram (large : Bool) : String :=
  let y : ℤ := if large then 809 else 381
  let rad : ℤ := if large then 180 else 144
  let contour (x r : ℤ) (color fill : String) :=
    disk x y r fill ++ disk (x + 72) y r fill ++
    disk x y r "none" s!"stroke='{color}' stroke-width='2'" ++
    disk (x + 72) y r "none" s!"stroke='{color}' stroke-width='2'"
  let centers (x : ℤ) (color lo hi : String) :=
    disk x y 4 color ++ disk (x + 72) y 4 color ++
    mid x (y + 34) lo ink 20 700 ++ mid (x + 72) (y + 34) hi ink 20 700
  let unionName (x : ℤ) (s color : String) := mid x (y - 63) s color 27 700
  let geometry :=
    if large then
      "<defs><clipPath id='near'><circle cx='1142' cy='809' r='144'/></clipPath></defs>\n" ++
      disk 1430 y 180 "#d68a29" "clip-path='url(#near)'" ++
      disk 1268 y 18 "#ffdd87" "stroke='#773e0c' stroke-width='2.5'" ++
      disk 1268 y 3 ochre ++
      line "M1254 821 L1184 863 H1106" ochre ++
      mid 1106 891 "Radius 1/2" ochre 21 700 ++
      mid 1106 918 "at x = 4.5" ochre 21 700 ++
      line "M1266 755 V652" ochre ++
      mid 1266 638 "Lens" ochre 22 700
    else
      disk 1286 y 7 ochre ++
      line "M1286 370 V255" ochre ++
      mid 1286 237 "Point at x = 5" ochre 22 700
  contour 1070 144 teal "#ddf4ef" ++ contour 1430 rad violet "#ede9fa" ++
  line s!"M896 {y} H1711" "#8fa5b2" 1 "stroke-dasharray='5 5'" ++
  centers 1070 teal "−1" "1" ++ centers 1430 violet "9" "11" ++
  unionName 1106 "K₄" teal ++ unionName 1466 (if large then "10 − K₅" else "10 − K₄") violet ++
  geometry

private def probabilityPanel : String :=
  header 858 "SWAPPED CODE   /   PHYSICAL OFFSETS" "A joint hit reveals logical 1"
    "Read sites 0 and 5 on the same row. Their physical inputs are 0 and 10." ++
  txt 858 188 "Given a hit at 0, the code restricts x to K₄ for either letter." slate 23 ++
  physicalDiagram false ++
  mid 1304 572 "Logical 0     ·     Area = 0     ·     Joint probability = 0" ink 25 700 ++
  line "M858 600 H1750" rule ++
  physicalDiagram true ++
  mid 1304 1036 "Logical 1     ·     Area ≥ π/4     ·     Joint probability ≥ 1/328" ink 25 700 ++
  txt 858 1088 "Divide the intersection area by |K₄| + |K₅| ≤ 82π." slate 22 ++
  txt 858 1124
    "A joint hit identifies 1 without a radius reading. Either letter can miss." teal 22 700

private def secondPlate (r s : List Label) : String :=
  frame 808 "Joint occupation at two sites in the swapped code"
    ("Logical alternatives at a representative offset of 4.5. Site zero is occupied in both " ++
     "rows and site five only at radius five. Occupation at zero restricts the offset to K4. " ++
     "The reflected second window touches it at five for logical zero. For logical one the " ++
     "intersection contains a disk of radius one half centered at 4.5.")
    (pairPanel r s ++ probabilityPanel)

def render (check : Bool) : IO Unit := do
  let crops := (List.finRange 6).map fun i ↦ (i, firstCrop i)
  let r := secondCrop 4
  let s := secondCrop 5
  checkData crops r s
  let plates := [("window-adaptive", firstPlate crops), ("window-joint", secondPlate r s)]
  for (name, body) in plates do
    let file := s!"notes/figures/physics/{name}.svg"
    if check then
      unless (← IO.FS.readBinFile file) == body.toUTF8 do
        throw (IO.userError s!"{file} differs from its replay")
    else
      IO.FS.writeFile file body

end WindowPlate

def main : List String → IO Unit
  | ["--plate"] => WindowPlate.render false
  | ["--check"] => WindowPlate.render true
  | _ => throw (IO.userError "Use WindowPlate.lean --plate or --check")

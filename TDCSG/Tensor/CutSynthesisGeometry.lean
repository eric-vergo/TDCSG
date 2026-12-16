/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tensor.CutSynthesisBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # The ordered pair differences of a plane realization -/

@[expose] public noncomputable section

open Real Set
open TDCSG.Supercritical

namespace TDCSG.Tensor.CrossingPower.CutSynthesis

open SeparatedMasks (planarDet planarDet_proj)

variable {m : ℕ}

/-- In each pair, the designated side contains exactly the site with this second label. -/
@[simp]
theorem mem_oriented (v b : Word m) (j : Fin m) (a c : Bool) :
    (j, (a, c)) ∈ oriented v b ↔ c = Bool.xor (a && v j) (b j) := by
  cases a <;> cases c <;> cases h : v j <;> cases h' : b j <;>
    simp [oriented, copyCut, Laminar.CrossingExample.cut, Bool.xor, h, h']

/-- A strict witness gives the designated oriented cut for the open-half-plane convention. -/
theorem StrictCut.above_eq {z : Fin m × Site → ℂ} {θ h : ℝ} {v b : Word m}
    (H : StrictCut z θ h v b) : above z θ h = oriented v b := by
  ext p
  exact ⟨fun hp ↦ by
    by_contra hn
    exact (H p).2 hn |>.not_gt hp, (H p).1⟩

private def index (j : Fin m) (a : Bool) : Fin (2 * m) :=
  ⟨if a then m + j.val else j.val, by split <;> have := j.isLt <;> omega⟩

private def pair (i : Fin (2 * m)) : Fin m × Bool :=
  if h : i.val < m then (⟨i, h⟩, false) else (⟨i.val - m, by omega⟩, true)

@[simp]
private theorem pair_index (j : Fin m) (a : Bool) :
    pair (index j a) = (j, a) := by
  cases a <;> simp [pair, index, j.isLt, show ¬m + j.val < m by omega]

private theorem index_pair (i : Fin (2 * m)) : index (pair i).1 (pair i).2 = i := by
  apply Fin.ext
  unfold pair
  split
  · simp [index]
  · simp [index]
    omega

private def difference (z : Fin m × Site → ℂ) (i : Fin (2 * m)) : ℂ :=
  z ((pair i).1, ((pair i).2, false)) - z ((pair i).1, ((pair i).2, true))

private theorem proj_sub (θ : ℝ) (x y : ℂ) :
    proj θ (x - y) = proj θ x - proj θ y := by
  simp [proj, sub_mul]
  ring

private theorem sign_of_cut {z : Fin m × Site → ℂ} {v b : Word m} {θ h : ℝ}
    (he : above z θ h = oriented v b) (j : Fin m) (a : Bool) :
    (0 < proj θ (difference z (index j a)) ↔ Bool.xor (a && v j) (b j) = false) ∧
    (proj θ (difference z (index j a)) < 0 ↔ Bool.xor (a && v j) (b j) = true) := by
  have hp (c : Bool) : h < proj θ (z (j, (a, c))) ↔
      c = Bool.xor (a && v j) (b j) := by
    change (j, (a, c)) ∈ above z θ h ↔ _
    rw [he, mem_oriented]
  simp only [difference, pair_index, proj_sub, sub_pos, sub_neg]
  cases hc : Bool.xor (a && v j) (b j)
  · have hh := (le_of_not_gt (by simpa [hc] using hp true)).trans_lt
      ((hp false).2 hc.symm)
    simp [hh, hh.not_gt]
  · have hh := (le_of_not_gt (by simpa [hc] using hp false)).trans_lt
      ((hp true).2 hc.symm)
    simp [hh, hh.not_gt]

private theorem prefix_of_signs {n : ℕ} (f : Fin n → ℝ)
    (hn : ∀ i, f i ≠ 0) (hs : ∀ i j, i < j → f i < 0 → ¬0 < f j) :
    ∃ k : Fin (n + 1), ∀ i, 0 < f i ↔ i.val < k.val := by
  classical
  let L : Finset (Fin n) := Finset.univ.filter fun i ↦ f i < 0
  by_cases hl : L.Nonempty
  · let j := L.min' hl
    have hj : f j < 0 := (Finset.mem_filter.mp (L.min'_mem hl)).2
    refine ⟨j.castSucc, fun i ↦ ?_⟩
    change 0 < f i ↔ i < j
    constructor
    · intro hp
      by_contra h
      rcases eq_or_lt_of_le (le_of_not_gt h) with e | hij
      · exact hp.not_gt (e ▸ hj)
      · exact hs _ _ hij hj hp
    · intro hij
      by_contra h
      have hi : f i < 0 := lt_of_le_of_ne (le_of_not_gt h) (hn i)
      exact hij.not_ge (L.min'_le i (by simp [L, hi]))
  · refine ⟨Fin.last n, fun i ↦ iff_of_true ?_ i.isLt⟩
    by_contra h
    have hi : f i < 0 := lt_of_le_of_ne (le_of_not_gt h) (hn i)
    exact hl ⟨i, by simp [L, hi]⟩

private theorem only_rows {z : Fin m × Site → ℂ} (hm : 0 < m)
    (hvertical : ∀ i, 0 < (difference z i).im)
    (horder : ∀ i j, i < j → planarDet (difference z i) (difference z j) < 0)
    {v : Word m} (hv : Realizable z v) :
    ∃ i : Fin (2 * m), v = Tiling.PatternSynthesis.row i := by
  obtain ⟨θ, h, b, he⟩ := hv
  let s : ℝ := if cos θ ≤ 0 then 1 else -1
  let f (i : Fin (2 * m)) := s * proj θ (difference z i)
  have hc : s * cos θ ≤ 0 := by
    unfold s
    split <;> linarith
  have hf (i : Fin (2 * m)) : f i ≠ 0 := by
    have hp := sign_of_cut he (pair i).1 (pair i).2
    rw [index_pair] at hp
    have hproj : proj θ (difference z i) ≠ 0 := by
      cases hx : Bool.xor ((pair i).2 && v (pair i).1) (b (pair i).1)
      · exact ((hp.1).2 hx).ne'
      · exact ((hp.2).2 hx).ne
    exact mul_ne_zero (by unfold s; split <;> norm_num) hproj
  have hs (i j : Fin (2 * m)) (hij : i < j) (hi : f i < 0) : ¬ 0 < f j := by
    have H := congrArg (s * ·) (planarDet_proj θ (difference z i) (difference z j) 1)
    have hdim (k : Fin (2 * m)) : planarDet (difference z k) 1 = -(difference z k).im := by
      simp [planarDet]
    have hcos : proj θ 1 = cos θ := by simp [proj]
    rw [hdim, hdim, hcos] at H
    have H' : -(difference z i).im * f j =
        -(difference z j).im * f i +
        planarDet (difference z i) (difference z j) * (s * cos θ) := by
      dsimp [f]
      linear_combination H
    intro hj
    have hleft := mul_neg_of_neg_of_pos (neg_neg_of_pos (hvertical i)) hj
    have hright := add_pos_of_pos_of_nonneg
      (mul_pos_of_neg_of_neg (neg_neg_of_pos (hvertical j)) hi)
      (mul_nonneg_of_nonpos_of_nonpos (horder i j hij).le hc)
    rw [H'] at hleft
    exact hright.not_gt hleft
  obtain ⟨k, hk⟩ := prefix_of_signs f hf hs
  have hrow (j : Fin m) : v j = true ↔ j.val < k.val ∧ k.val ≤ m + j.val := by
    let chosen := if cos θ ≤ 0 then false else true
    have hsign (a : Bool) :
        0 < f (index j a) ↔ Bool.xor (a && v j) (b j) = chosen := by
      have hpair := sign_of_cut he j a
      by_cases hc' : cos θ ≤ 0
      · simpa only [f, s, chosen, hc', ite_true, one_mul] using hpair.1
      · simpa only [f, s, chosen, hc', ite_false, neg_one_mul, neg_pos] using hpair.2
    have hdiff : v j = true ↔
        ((0 < f (index j false)) ∧ ¬0 < f (index j true)) ∨
        (¬0 < f (index j false)) ∧ 0 < f (index j true) := by
      rw [hsign, hsign]
      cases hb : b j <;> cases hvj : v j <;> cases chosen <;> simp [Bool.xor]
    have hk0 := hk (index j false)
    have hk1 := hk (index j true)
    rw [hdiff, hk0, hk1]
    simp only [index, Bool.false_eq_true, ite_false, ite_true, not_lt]
    omega
  by_cases hk' : k.val < 2 * m
  · refine ⟨⟨k, hk'⟩, funext fun j ↦ ?_⟩
    rw [Bool.eq_iff_iff, hrow, Tiling.PatternSynthesis.row_true]
    change (j.val < k.val ∧ k.val ≤ m + j.val) ↔ (j.val < k.val ∧ k.val ≤ j.val + m)
    omega
  · refine ⟨⟨0, by omega⟩, funext fun j ↦ ?_⟩
    rw [Bool.eq_iff_iff, hrow, Tiling.PatternSynthesis.row_true]
    change (j.val < k.val ∧ k.val ≤ m + j.val) ↔ (j.val < 0 ∧ 0 ≤ j.val + m)
    have := j.isLt
    omega

private def witnessAngle (k : Fin (2 * m)) : ℝ :=
  π - arctan ((k.val : ℝ) - 1 / 2)

private def witnessFlags (k : Fin (2 * m)) : Word m := fun j ↦ decide (k.val ≤ j.val)

private def linearReading (t : ℝ) (z : ℂ) : ℝ := t * z.im - z.re

private theorem witnessAngle_proj (k : Fin (2 * m)) (z : ℂ) :
    proj (witnessAngle k) z =
      linearReading ((k.val : ℝ) - 1 / 2) z / √(1 + ((k.val : ℝ) - 1 / 2) ^ 2) := by
  rw [witnessAngle, proj, cos_sub, sin_sub, cos_pi, sin_pi, cos_arctan, sin_arctan, linearReading]
  ring

private theorem mem_witness (k : Fin (2 * m)) (j : Fin m) (a c : Bool) :
    (j, (a, c)) ∈ oriented (Tiling.PatternSynthesis.row k) (witnessFlags k) ↔
      (c = false ∧ (index j a).val < k.val) ∨ (c = true ∧ k.val ≤ (index j a).val) := by
  rw [mem_oriented]
  by_cases hj : j.val < k.val <;> by_cases hja : m + j.val < k.val <;>
    cases a <;> cases c <;>
    simp [index, Tiling.PatternSynthesis.row, witnessFlags, Bool.xor, hj, hja,
      show k.val ≤ j.val ↔ ¬ j.val < k.val by omega,
      show k.val ≤ j.val + m ↔ ¬ m + j.val < k.val by omega,
      show k.val ≤ m + j.val ↔ ¬ m + j.val < k.val by omega] <;> omega

private def size (i : Fin (2 * m)) : ℝ := i.val + 1

private theorem size_pos (i : Fin (2 * m)) : 0 < size i := by unfold size; positivity

private def point (s : ℝ) (i : Fin (2 * m)) : ℂ :=
  ⟨s * size i * i.val, s * size i⟩

private def template (s : ℝ) (p : Fin m × Site) : ℂ :=
  if p.2.2 then -point s (index p.1 p.2.1) else point s (index p.1 p.2.1)

private theorem template_injective {s : ℝ} (hs : 0 < s) :
    Function.Injective (template (m := m) s) := by
  rintro ⟨i, a, c⟩ ⟨j, b, d⟩ ht
  have hi := mul_pos hs (size_pos (index i a))
  have hj := mul_pos hs (size_pos (index j b))
  have hr := congrArg Complex.im ht
  have hsame (h : s * size (index i a) = s * size (index j b)) : (i, a) = (j, b) := by
    have hh := mul_left_cancel₀ hs.ne' h
    have hv : index i a = index j b := by
      apply Fin.ext
      unfold size at hh
      exact_mod_cast (add_right_cancel hh : ((index i a).val : ℝ) = (index j b).val)
    simpa using congrArg pair hv
  cases c <;> cases d <;>
    simp only [template, point, Bool.false_eq_true, ite_false, ite_true, Complex.neg_im] at hr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hsame hr)
    rfl
  · exfalso
    linarith
  · exfalso
    linarith
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hsame (neg_injective hr))
    rfl

private theorem difference_template (s : ℝ) (i : Fin (2 * m)) :
    difference (template s) i = point s i - -point s i := by
  simp [difference, template, index_pair]

private theorem template_vertical {s : ℝ} (hs : 0 < s) (i : Fin (2 * m)) :
    0 < (difference (template s) i).im := by
  rw [difference_template]
  simp only [point, Complex.sub_im, Complex.neg_im]
  linarith [mul_pos hs (size_pos i)]

private theorem template_order {s : ℝ} (hs : 0 < s) {i j : Fin (2 * m)} (hij : i < j) :
    planarDet (difference (template s) i) (difference (template s) j) < 0 := by
  have he : planarDet (difference (template s) i) (difference (template s) j) =
      (2 * (s * size i)) * (2 * (s * size j)) * ((i.val : ℝ) - j.val) := by
    simp only [difference_template, planarDet, point, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im]
    ring
  rw [he]
  have hcast : (i.val : ℝ) < j.val := by exact_mod_cast hij
  have hi := size_pos i
  have hj := size_pos j
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hcast)

private theorem template_strict {s : ℝ} (hs : 0 < s) (k : Fin (2 * m)) :
    StrictCut (template s) (witnessAngle k) 0 (Tiling.PatternSynthesis.row k) (witnessFlags k) := by
  rintro ⟨j, a, c⟩
  let i := index j a
  let t : ℝ := (k.val : ℝ) - 1 / 2
  have hd : 0 < √(1 + t ^ 2) := by positivity
  have hpos := mul_pos hs (size_pos i)
  have hproj : proj (witnessAngle k) (template s (j, (a, c))) =
      (if c then -(s * size i * (t - i.val)) else s * size i * (t - i.val)) /
        √(1 + t ^ 2) := by
    rw [witnessAngle_proj]
    congr 1
    cases c <;> simp [template, point, linearReading, i, t] <;> ring
  have hlt (h : i.val < k.val) : 0 < t - i.val := by
    have h' : (i.val : ℝ) + 1 ≤ k.val := by exact_mod_cast h
    dsimp [t]
    linarith
  have hge (h : k.val ≤ i.val) : t - i.val < 0 := by
    have h' : (k.val : ℝ) ≤ i.val := by exact_mod_cast h
    dsimp [t]
    linarith
  rw [mem_witness, hproj, div_pos_iff_of_pos_right hd, div_lt_iff₀ hd, zero_mul]
  cases c
  · simp only [Bool.false_eq_true, ite_false, true_and, false_and, or_false, not_lt]
    exact ⟨fun h ↦ mul_pos hpos (hlt h), fun h ↦ mul_neg_of_pos_of_neg hpos (hge h)⟩
  · simp only [Bool.true_eq_false, ite_true, false_and, true_and, false_or,
      not_le, neg_pos, neg_lt_zero]
    exact ⟨fun h ↦ mul_neg_of_pos_of_neg hpos (hge h), fun h ↦ mul_pos hpos (hlt h)⟩

private theorem isOpen_forall_fin {P I : Type*} [TopologicalSpace P] [Finite I]
    (f : I → P → Prop) (hf : ∀ i, IsOpen {x | f i x}) :
    IsOpen {x | ∀ i, f i x} := by
  simpa only [Set.ofPred_forall] using isOpen_iInter_of_finite hf

private theorem isOpen_injective (m : ℕ) :
    IsOpen {z : Fin m × Site → ℂ | Function.Injective z} := by
  change IsOpen {z : Fin m × Site → ℂ | ∀ p q, z p = z q → p = q}
  apply isOpen_forall_fin
  intro p
  apply isOpen_forall_fin
  intro q
  by_cases h : p = q
  · simp [h]
  · simpa [h] using isOpen_ne_fun (continuous_apply p) (continuous_apply q)

private theorem isOpen_vertical (m : ℕ) :
    IsOpen {z : Fin m × Site → ℂ | ∀ i, 0 < (difference z i).im} := by
  apply isOpen_forall_fin
  intro i
  apply isOpen_lt continuous_const
  unfold difference
  fun_prop

private theorem isOpen_order (m : ℕ) :
    IsOpen {z : Fin m × Site → ℂ |
      ∀ i j, i < j → planarDet (difference z i) (difference z j) < 0} := by
  apply isOpen_forall_fin
  intro i
  apply isOpen_forall_fin
  intro j
  by_cases h : i < j
  · simp only [h, true_implies]
    apply isOpen_lt _ continuous_const
    unfold planarDet difference
    fun_prop
  · simp [h]

private theorem isOpen_strict {θ h : ℝ} (v b : Word m) :
    IsOpen {z : Fin m × Site → ℂ | StrictCut z θ h v b} := by
  unfold StrictCut
  apply isOpen_forall_fin
  intro p
  have hc : Continuous fun z : Fin m × Site → ℂ ↦ proj θ (z p) := by
    unfold proj
    fun_prop
  by_cases hp : p ∈ oriented v b
  · simpa [hp] using isOpen_lt continuous_const hc (f := fun _ ↦ h)
  · simpa [hp] using isOpen_lt hc continuous_const (g := fun _ ↦ h)

private def admissible (m : ℕ) : Set (Fin m × Site → ℂ) :=
  {z | Function.Injective z} ∩
    {z | ∀ i, 0 < (difference z i).im} ∩
    {z | ∀ i j, i < j → planarDet (difference z i) (difference z j) < 0} ∩
    {z | ∀ k, StrictCut z (witnessAngle k) 0 (Tiling.PatternSynthesis.row k) (witnessFlags k)}

private theorem isOpen_admissible (m : ℕ) : IsOpen (admissible m) :=
  (((isOpen_injective m).inter (isOpen_vertical m)).inter (isOpen_order m)).inter
    (isOpen_forall_fin _ fun _ ↦ isOpen_strict _ _)

private def scale (m : ℕ) : ℝ := 1 / (2 * (2 * (m : ℝ) + 1) ^ 2)

private theorem scale_pos (m : ℕ) : 0 < scale m := by unfold scale; positivity

private theorem template_small (p : Fin m × Site) : ‖template (scale m) p‖ ≤ 1 := by
  rcases p with ⟨j, a, c⟩
  let i := index j a
  have hs := scale_pos m
  have hi := size_pos i
  have hz : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hsize : size i ≤ 2 * (m : ℝ) + 1 := by
    have h : (i.val : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast i.isLt.le
    unfold size
    linarith
  have hbound : scale m * size i ^ 2 ≤ 1 := by
    unfold scale
    rw [one_div_mul_eq_div, div_le_one (by positivity)]
    nlinarith [pow_le_pow_left₀ hi.le hsize 2, sq_nonneg (2 * (m : ℝ) + 1)]
  have hpoint : ‖point (scale m) i‖ ≤ 1 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [point]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    calc
      scale m * size i * i.val + scale m * size i = scale m * size i ^ 2 := by
        unfold size
        ring
      _ ≤ 1 := hbound
  cases c <;> simpa [template, i] using hpoint

/-- Any fivefold necklace orbit contains a placement with a stable exact mechanical table
of affine cuts in the two-choice crossing menu. -/
theorem exists_orbit_menu (hm : 0 < m) (seed : ℂ) (hseed : seed ∈ closedUnion (necklaceRadius 5)) :
    ∃ z : Fin m × Site → ℂ,
      (∀ p, z p ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) seed) ∧ StableMenu z := by
  have htemplate : template (scale m) ∈ admissible m :=
    ⟨⟨⟨template_injective (scale_pos m), template_vertical (scale_pos m)⟩,
      fun _ _ hij ↦ template_order (scale_pos m) hij⟩, template_strict (scale_pos m)⟩
  have hregion (p : Fin m × Site) : template (scale m) p ∈ closedUnion (necklaceRadius 5) := by
    left
    change dist (template (scale m) p) leftCenter ≤ necklaceRadius 5
    have htri := dist_triangle (template (scale m) p) 0 leftCenter
    have hcenter : dist (0 : ℂ) leftCenter = 1 := by simp [leftCenter, dist_eq_norm]
    rw [dist_zero_right, hcenter] at htri
    linarith [template_small p, two_lt_necklaceRadius_five]
  obtain ⟨z, hz, horbit⟩ := SeparatedMasks.exists_orbit_placement
    (allDense_necklaceRadius_five.2 seed hseed) (isOpen_admissible m) htemplate hregion
  refine ⟨z, horbit, admissible m, isOpen_admissible m, hz, ?_, ?_⟩
  · rintro y ⟨⟨⟨hinj, hvert⟩, hord⟩, hstrict⟩
    refine ⟨hinj, fun v ↦ ⟨only_rows hm hvert hord, ?_⟩⟩
    rintro ⟨k, rfl⟩
    exact ⟨_, _, _, (hstrict k).above_eq⟩
  · exact fun k ↦ ⟨_, _, _, fun _ hy ↦ hy.2 k⟩

end TDCSG.Tensor.CrossingPower.CutSynthesis

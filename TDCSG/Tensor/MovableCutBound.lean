/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tensor.MovableCutBoundHistory
public import TDCSG.Tensor.MovableCutBoundRay

/-! # The affine menu bound at the first finite fivefold switch -/

@[expose] public noncomputable section

open Set Real TDCSG.Five

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.FiniteSwitch

local notation "O" => orbit 5 5 radius radius 0
local notation "R" => boundRayScale
local notation "u₀" => boundRayBase

private theorem proj_neg (θ : ℝ) (u : ℂ) : proj θ (-u) = -proj θ u := by
  simp only [proj, Complex.neg_re, Complex.neg_im]
  ring

private theorem proj_scale (θ a : ℝ) (u : ℂ) : proj θ ((a : ℂ) * u) = a * proj θ u := by
  simp only [proj, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem proj_add_pi (θ : ℝ) (u : ℂ) : proj (θ + π) u = -proj θ u := by
  simp only [proj, cos_add_pi, sin_add_pi]
  ring

private theorem scaled_inj {I : Type*} {f : I → ℝ} (hf : Function.Injective f) {u : ℂ}
    (hu : u ≠ 0) : Function.Injective fun i ↦ (f i : ℂ) * u :=
  fun _ _ h ↦ hf (Complex.ofReal_injective (mul_right_cancel₀ hu h))

private def innerScale (i : Fin 5) : ℝ := ![-R 1, -1, 0, 1, R 1] i

private theorem rayScale_one_lt : 1 < R 1 :=
  boundRayScale_strictMono (show (0 : Fin 4) < 1 by decide)

private theorem innerScale_strictMono : StrictMono innerScale := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact neg_lt_neg rayScale_one_lt
  · change (-1 : ℝ) < 0
    norm_num
  · exact zero_lt_one
  · exact rayScale_one_lt

private theorem innerScale_abs (i : Fin 5) : |innerScale i| ≤ R 1 := by
  have h := (lt_trans zero_lt_one rayScale_one_lt).le
  fin_cases i
  · change |-R 1| ≤ R 1
    rw [abs_neg, abs_of_nonneg h]
  · change |(-1 : ℝ)| ≤ R 1
    simpa using rayScale_one_lt.le
  · change |(0 : ℝ)| ≤ R 1
    simpa using h
  · change |(1 : ℝ)| ≤ R 1
    simpa using rayScale_one_lt.le
  · exact le_of_eq (abs_of_nonneg h)

private theorem inner_mem (i : Fin 5) : (innerScale i : ℂ) * u₀ ∈ O := by
  fin_cases i
  · change ((-R 1 : ℝ) : ℂ) * u₀ ∈ O
    rw [Complex.ofReal_neg, neg_mul]
    exact neg_mem (boundRayScale_mem 1)
  · change ((-R 0 : ℝ) : ℂ) * u₀ ∈ O
    rw [Complex.ofReal_neg, neg_mul]
    exact neg_mem (boundRayScale_mem 0)
  · change ((0 : ℝ) : ℂ) * u₀ ∈ O
    simpa using (mem_orbit_self 5 5 radius radius (0 : ℂ))
  · exact boundRayScale_mem 0
  · exact boundRayScale_mem 1

private theorem away_forces_inner {g : Fin 17 × Bool → ℂ} (hg : Function.Injective g)
    (hOrbit : ∀ x, g x ∈ O) {θ t : ℝ} (ht : 0 ≤ t) (hSide : ∀ x, t < proj θ (g x)) :
    t < R 1 * |proj θ u₀| := by
  by_contra! hi
  let A := range g
  let B := range fun x ↦ -g x
  let C := range fun i ↦ (innerScale i : ℂ) * u₀
  have hA : A.encard = 34 := by
    rw [show A = range g from rfl, hg.encard_range, ENat.card_eq_coe_fintype_card]
    norm_num
  have hB : B.encard = 34 := by
    rw [show B = range (Neg.neg ∘ g) from rfl, (neg_injective.comp hg).encard_range,
      ENat.card_eq_coe_fintype_card]
    norm_num
  have hC : C.encard = 5 := by
    rw [show C = range (fun i ↦ (innerScale i : ℂ) * u₀) from rfl,
      (scaled_inj innerScale_strictMono.injective boundRayBase_ne_zero).encard_range,
      ENat.card_eq_coe_fintype_card]
    norm_num
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have hx := hSide x
    have hy' := hSide y
    rw [← hy, proj_neg] at hx
    linarith
  have hsub : A ∪ B ⊆ O \ C := by
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · refine ⟨hOrbit x, ?_⟩
      rintro ⟨i, he⟩
      have hx := hSide x
      rw [← he, proj_scale] at hx
      have habs := mul_le_mul_of_nonneg_right (innerScale_abs i) (abs_nonneg (proj θ u₀))
      rw [← abs_mul] at habs
      exact (not_lt_of_ge ((le_abs_self _).trans (habs.trans hi))) hx
    · refine ⟨neg_mem (hOrbit x), ?_⟩
      rintro ⟨i, he⟩
      have hx := hSide x
      have hp := congrArg (proj θ) he
      rw [proj_scale, proj_neg] at hp
      have habs := mul_le_mul_of_nonneg_right (innerScale_abs i) (abs_nonneg (proj θ u₀))
      rw [← abs_mul, hp, abs_neg] at habs
      exact (not_lt_of_ge ((le_abs_self _).trans (habs.trans hi))) hx
  have h := encard_mono hsub
  rw [encard_union_eq hAB, hA, hB] at h
  have hh := encard_sdiff_add_encard_of_subset (show C ⊆ O from range_subset_iff.mpr inner_mem)
  rw [hC, at_switch] at hh
  have hc : (34 : ℕ∞) + 34 + 5 ≤ 71 := hh ▸ add_le_add_left h 5
  norm_num at hc

private theorem same_outer_side (u : ℂ) {θ t : ℝ} (ht : 0 ≤ t)
    (hinner : t < R 1 * |proj θ u|) (i j : Fin 3) :
    t < proj θ ((R i.succ : ℂ) * u) ↔ t < proj θ ((R j.succ : ℂ) * u) := by
  have hle (k : Fin 3) : R 1 ≤ R k.succ :=
    boundRayScale_strictMono.monotone (Fin.succ_le_succ_iff.mpr (Fin.zero_le k))
  simp only [proj_scale]
  rcases le_total 0 (proj θ u) with hp | hp
  · rw [abs_of_nonneg hp] at hinner
    exact iff_of_true (hinner.trans_le (mul_le_mul_of_nonneg_right (hle i) hp))
      (hinner.trans_le (mul_le_mul_of_nonneg_right (hle j) hp))
  · exact iff_of_false (not_lt_of_ge ((mul_nonpos_of_nonneg_of_nonpos
      (boundRayScale_pos _).le hp).trans ht)) (not_lt_of_ge ((mul_nonpos_of_nonneg_of_nonpos
      (boundRayScale_pos _).le hp).trans ht))

private theorem exists_strict_threshold {I : Type*} [Finite I] (f : I → ℝ) (t : ℝ)
    (hne : ∃ i, t < f i) :
    ∃ s, (∀ i, t < f i ↔ s < f i) ∧ ∀ i, f i ≠ s := by
  classical
  let _ := Fintype.ofFinite I
  let A := (Finset.univ.filter fun i ↦ t < f i).image f
  have hA : A.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    have hm : i ∈ Finset.univ.filter (fun j ↦ t < f j) := by simp [hi]
    exact ⟨f i, Finset.mem_image.mpr ⟨i, hm, rfl⟩⟩
  have ht : t < A.min' hA := (Finset.lt_min'_iff _ _).mpr (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hi).2)
  refine ⟨(t + A.min' hA) / 2, fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩, fun i he ↦ ?_⟩
  · have hmin := Finset.min'_le A _ (Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
    linarith
  · linarith
  · have hf : t < f i := by linarith
    have hmin := Finset.min'_le A _ (Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, rfl⟩)
    linarith

private theorem cut_agrees_on_outer {z : Fin 17 × Site → ℂ} (hz : Function.Injective z)
    (hOrbit : ∀ x, z x ∈ O) {v b : Word 17} {θ t : ℝ}
    (hcut : above z θ t = oriented v b) {u : ℂ} (hu : u = u₀ ∨ u = -u₀)
    {p q : Fin 17 × Site} {i j : Fin 3}
    (hp : z p = (R i.succ : ℂ) * u) (hq : z q = (R j.succ : ℂ) * u) :
    p ∈ above z θ t ↔ q ∈ above z θ t := by
  let c (x : Fin 17 × Bool) := (x.2 && v x.1) ^^ b x.1
  have hmem (x : Fin 17 × Bool) (a : Bool) :
      t < proj θ (z (x.1, x.2, a)) ↔ a = c x := by
    change (x.1, x.2, a) ∈ above z θ t ↔ _
    rw [hcut, mem_oriented]
  let x₀ : Fin 17 × Bool := (0, false)
  obtain ⟨s, hs, hs'⟩ := exists_strict_threshold (proj θ ∘ z) t
    ⟨(x₀.1, x₀.2, c x₀), (hmem x₀ _).mpr rfl⟩
  have habs (α : ℝ) : |proj α u| = |proj α u₀| := by
    rcases hu with rfl | rfl
    · rfl
    · rw [proj_neg, abs_neg]
  let f (w : Bool) (x : Fin 17 × Bool) : Fin 17 × Site :=
    (x.1, x.2, if w then c x else !(c x))
  have hf (w : Bool) : Function.Injective (f w) := fun x y hxy ↦
    Prod.ext (congrArg (fun a : Fin 17 × Site ↦ a.1) hxy) (congrArg (fun a ↦ a.2.1) hxy)
  change t < (proj θ ∘ z) p ↔ t < (proj θ ∘ z) q
  rw [hs p, hs q]
  simp only [Function.comp_apply]
  rcases le_or_gt 0 s with h | h
  · have hi := away_forces_inner (hz.comp (hf true)) (fun a ↦ hOrbit _)
        h (fun x ↦ (hs (f true x)).mp ((hmem x _).mpr rfl))
    rw [← habs θ] at hi
    rw [hp, hq]
    exact same_outer_side u h hi i j
  · have hfSide (x) : -s < proj (θ + π) (z (f false x)) := by
      rw [proj_add_pi, neg_lt_neg_iff]
      refine lt_of_le_of_ne (not_lt.mp (mt (hs (f false x)).mpr ?_)) (hs' _)
      exact mt (hmem x (!(c x))).mp (by simp)
    have hi := away_forces_inner (hz.comp (hf false)) (fun a ↦ hOrbit _) (neg_nonneg.mpr h.le)
      hfSide
    rw [← habs (θ + π)] at hi
    have complement (w : Fin 17 × Site) : -s < proj (θ + π) (z w) ↔ ¬ s < proj θ (z w) := by
      rw [proj_add_pi, neg_lt_neg_iff, not_lt]
      exact ⟨le_of_lt, fun hw ↦ lt_of_le_of_ne hw (hs' w)⟩
    have hc := same_outer_side u (neg_nonneg.mpr h.le) hi i j
    rw [← hp, ← hq, complement p, complement q] at hc
    exact not_iff_not.mp hc

private def outer (u : ℂ) : Set ℂ := range fun i : Fin 3 ↦ (R i.succ : ℂ) * u

private theorem outer_card {u : ℂ} (hu : u ≠ 0) : (outer u).encard = 3 := by
  have hscale : Function.Injective (fun i : Fin 3 ↦ R i.succ) :=
    (boundRayScale_strictMono.comp Fin.strictMono_succ).injective
  rw [outer, (scaled_inj hscale hu).encard_range, ENat.card_eq_coe_fintype_card]
  norm_num

private theorem outer_mem {u : ℂ} (hu : u = u₀ ∨ u = -u₀) : outer u ⊆ O := by
  rintro _ ⟨i, rfl⟩
  rcases hu with rfl | rfl
  · exact boundRayScale_mem i.succ
  · change (R i.succ : ℂ) * (-u₀) ∈ O
    rw [mul_neg]
    exact neg_mem (boundRayScale_mem i.succ)

private theorem outer_disjoint : Disjoint (outer u₀) (outer (-u₀)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i, rfl⟩ ⟨j, he⟩
  change (R j.succ : ℂ) * (-u₀) = (R i.succ : ℂ) * u₀ at he
  rw [mul_neg, ← neg_mul, ← Complex.ofReal_neg] at he
  have hj := Complex.ofReal_injective (mul_right_cancel₀ boundRayBase_ne_zero he)
  linarith [boundRayScale_pos i.succ, boundRayScale_pos j.succ]

private theorem one_on_outer {z : Fin 17 × Site → ℂ} (hz : Function.Injective z)
    (hOrbit : ∀ x, z x ∈ O) {T : Fin 34 → Word 17} (hT : Function.Injective T)
    (hR : ∀ i, Realizable z (T i)) {u : ℂ} (hu : u = u₀ ∨ u = -u₀) :
    (range z ∩ outer u).encard ≤ 1 := by
  choose θ t b hcut using hR
  refine encard_le_one_iff.mpr ?_
  rintro _ _ ⟨⟨p, rfl⟩, ⟨i, hi⟩⟩ ⟨⟨q, rfl⟩, ⟨j, hj⟩⟩
  congr 1
  by_contra hpq
  obtain ⟨k, hk⟩ := exists_separating_cut_of_full_menu θ t b hT hcut hpq
  exact hk (cut_agrees_on_outer hz hOrbit (hcut k) hu hi.symm hj.symm)

/-- A full affine menu at the first nonzero fivefold switch has at most sixteen copies. -/
theorem movable_bound {m : ℕ} {z : Fin m × Site → ℂ} {T : Fin (2 * m) → Word m}
    (hm : 0 < m) (hz : Function.Injective z) (hOrbit : ∀ x, z x ∈ O)
    (hT : Function.Injective T) (hR : ∀ i, Realizable z (T i)) :
    m ≤ 16 := by
  have hsub := range_subset_iff.mpr hOrbit
  have hcard : (range z).encard = ((m * 4 : ℕ) : ℕ∞) := by
    rw [hz.encard_range, ENat.card_eq_coe_fintype_card]
    simp [Site]
  have hcount := encard_mono hsub
  rw [hcard, at_switch] at hcount
  have hseventeen : m ≤ 17 := by
    norm_cast at hcount
    omega
  by_contra! h
  have he : m = 17 := by omega
  subst m
  let U := outer u₀ ∪ outer (-u₀)
  have hU : U ⊆ O := union_subset (outer_mem (Or.inl rfl)) (outer_mem (Or.inr rfl))
  have hUc : U.encard = 6 := by
    rw [show U = outer u₀ ∪ outer (-u₀) from rfl, encard_union_eq outer_disjoint,
      outer_card boundRayBase_ne_zero, outer_card (neg_ne_zero.mpr boundRayBase_ne_zero)]
    norm_num
  have hdiff : (O \ U).encard = 65 := by
    have hc := encard_sdiff_add_encard_of_subset hU
    rw [hUc, at_switch] at hc
    apply ENat.add_left_injective_of_ne_top (by decide : (6 : ℕ∞) ≠ ⊤)
    exact hc.trans (by norm_num)
  have hi : (range z ∩ U).encard ≤ 2 := by
    rw [show U = outer u₀ ∪ outer (-u₀) from rfl, inter_union_distrib_left]
    exact (encard_union_le _ _).trans (add_le_add
      (one_on_outer hz hOrbit hT hR (Or.inl rfl)) (one_on_outer hz hOrbit hT hR (Or.inr rfl)))
  have hd : (range z \ U).encard ≤ 65 :=
    (encard_mono (sdiff_subset_sdiff_left hsub)).trans_eq hdiff
  have hc := add_le_add hd hi
  rw [encard_sdiff_add_encard_inter, hcard] at hc
  norm_num at hc

end TDCSG.Tensor.CrossingPower.CutSynthesis.FiniteSwitch

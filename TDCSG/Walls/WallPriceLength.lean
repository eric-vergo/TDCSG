/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.WallPriceBands
public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # A uniform length bound for the limiting parallel lines -/

@[expose] public noncomputable section

open Set Metric MeasureTheory TDCSG.Five
open scoped goldenRatio

namespace TDCSG.ThinWall.WallPrice

/-- The parallel lines on which first-hit points may accumulate. -/
def lines (c : AddCircle (1 : ℝ)) : Set ℂ := {z | ∃ i, phase i z = c}

private def shift (c : AddCircle (1 : ℝ)) (i : Index) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0 (c + ↑((i.2.2.val : ℝ) * φ))).val

private def level (c : AddCircle (1 : ℝ)) (i : Index) (n : ℤ) : ℝ :=
  (shift c i + n) / scale i.2.1

private theorem at_level {c : AddCircle (1 : ℝ)} {i : Index} {z : ℂ} (h : phase i z = c) :
    ∃ n : ℤ, proj i.1 z = level c i n ∧ |(n : ℝ)| ≤ 2 * ‖z‖ + 1 := by
  have he : (↑(scale i.2.1 * proj i.1 z - shift c i) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, shift, AddCircle.coe_equivIco, ← h, phase,
      AddCircle.coe_sub, sub_add_cancel, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp he
  rw [zsmul_eq_mul, mul_one] at hn
  have hs : shift c i ∈ Ico (0 : ℝ) (0 + 1) := Subtype.property _
  obtain ⟨hne, hle⟩ := scale_bounds i.2.1
  refine ⟨n, (eq_div_iff hne).mpr (by linarith), ?_⟩
  have hp : |proj i.1 z| ≤ 2 * ‖z‖ := by
    unfold proj
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa [norm_mul, norm_pow, norm_zeta] using Complex.abs_re_le_norm (zeta ^ i.1.val * z)
  rw [hn]
  apply (abs_sub ..).trans
  rw [abs_mul, abs_of_nonneg hs.1]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hle).trans hp) (by simpa using hs.2.le)

theorem lines_nowhereDense (c : AddCircle (1 : ℝ)) : IsNowhereDense (lines c) := by
  have hc : IsClosed (lines c) := by
    rw [show lines c = ⋃ i, phase i ⁻¹' {c} by ext; simp [lines]]
    exact isClosed_iUnion_of_finite fun i ↦ isClosed_singleton.preimage (continuous_phase i)
  have hm : IsMeagre (lines c) := by
    have h : IsMeagre (⋃ i, ⋃ n, walls {level c i n}) :=
      isMeagre_iUnion fun _ ↦ isMeagre_iUnion fun _ ↦
        (walls_nowhereDense isClosed_singleton (countable_singleton _)).isMeagre
    apply h.mono
    rintro z ⟨i, hi⟩
    obtain ⟨n, hn, -⟩ := at_level hi
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨i.1, hn⟩⟩⟩
  rw [hc.isNowhereDense_iff]
  exact eq_empty_iff_forall_notMem.mpr fun x hx ↦
    not_isMeagre_of_isOpen isOpen_interior ⟨x, hx⟩ (hm.mono interior_subset)

private theorem chord (j : Fin 5) (t R : ℝ) :
    μH[1] (proj j ⁻¹' {t} ∩ closedBall 0 R) ≤ ENNReal.ofReal (2 * R) := by
  let u := zeta ^ j.val
  have hu : ‖u‖ = 1 := by simp [u, norm_pow, norm_zeta]
  let f (y : ℝ) := (↑(t / 2) + ↑y * Complex.I) / u
  have hf : Isometry f := by
    refine isometry_iff_dist_eq.mpr fun x y ↦ ?_
    simp only [f, dist_eq_norm, ← sub_div, add_sub_add_left_eq_sub,
      ← sub_mul, ← Complex.ofReal_sub, norm_div, norm_mul, Complex.norm_real,
      Complex.norm_I, hu, mul_one, div_one]
  have hs : proj j ⁻¹' {t} ∩ closedBall 0 R ⊆ f '' Icc (-R) R := by
    rintro z ⟨(hz : 2 * (u * z).re = t), hm⟩
    rw [mem_closedBall, dist_zero_right] at hm
    have hi : |(u * z).im| ≤ R :=
      (Complex.abs_im_le_norm _).trans (by rwa [norm_mul, hu, one_mul])
    refine ⟨_, abs_le.mp hi, ?_⟩
    unfold f
    rw [← hz, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Complex.re_add_im,
      mul_div_cancel_left₀ _ (by intro h; simp [h] at hu)]
  refine (measure_mono hs).trans ?_
  rw [hf.hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real,
    Real.volume_Icc, sub_neg_eq_add, two_mul]

private theorem length_bound (c : AddCircle (1 : ℝ)) {R : ℝ} (hR : 1 ≤ R) :
    μH[1] (lines c ∩ closedBall 0 R) ≤ ENNReal.ofReal (1800 * R ^ 2) := by
  let N := ⌈3 * R⌉₊
  generalize ht : ((Finset.univ : Finset Index) ×ˢ Finset.Icc (-(N : ℤ)) N) = T
  let arc (p : Index × ℤ) := proj p.1.1 ⁻¹' {level c p.1 p.2} ∩ closedBall 0 R
  have hs : lines c ∩ closedBall 0 R ⊆ ⋃ p ∈ T, arc p := by
    rintro z ⟨⟨i, hi⟩, hz⟩
    obtain ⟨n, hn, hb⟩ := at_level hi
    have hh : |(n : ℝ)| ≤ N := by
      apply le_trans _ (Nat.le_ceil (3 * R))
      rw [mem_closedBall, dist_zero_right] at hz
      linarith
    have hN : -(N : ℤ) ≤ n ∧ n ≤ N := by exact_mod_cast abs_le.mp hh
    have hm : (i, n) ∈ T := by
      simp only [← ht, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
      exact hN
    exact mem_iUnion₂.mpr ⟨(i, n), hm, hn, hz⟩
  have hcard : (T.card : ℝ) ≤ 900 * R := by
    have hI : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by rw [Int.card_Icc]; omega
    rw [← ht, Finset.card_product, hI, Finset.card_univ,
      show Fintype.card Index = 100 by simp [Index]]
    push_cast
    have hn : (N : ℝ) < 3 * R + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  refine (measure_mono hs).trans ((measure_biUnion_finset_le T arc).trans
    ((Finset.sum_le_card_nsmul T _ (ENNReal.ofReal (2 * R))
      (fun _ _ ↦ chord ..)).trans ?_))
  rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hcard
    (show 0 ≤ 2 * R by linarith)).trans_eq (by ring))

/-- A countable addition does not affect the bound, uniform over the circle phase. -/
theorem length_le (c : AddCircle (1 : ℝ)) {P : Set ℂ} (hp : P.Countable)
    {R : ℝ} (hR : 1 ≤ R) :
    μH[1] ((lines c ∪ P) ∩ closedBall 0 R) ≤ ENNReal.ofReal (1800 * R ^ 2) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ one_pos
  rw [union_inter_distrib_right]
  apply (measure_union_le _ _).trans
  rw [(hp.mono (inter_subset_left (t := closedBall 0 R))).measure_zero μH[1], add_zero]
  exact length_bound c hR

end TDCSG.ThinWall.WallPrice

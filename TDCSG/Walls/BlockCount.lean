/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.Golden
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Set.Card

/-!
# Linear counting in a bounded region

Two points with the same affine phase are separated at the reciprocal scale of
their internal bound. A local transverse coordinate then gives a linear count.
-/

@[expose] public section

open Set Metric
open scoped goldenRatio

namespace TDCSG.Five.Label

private theorem constant_projections (m : ℤ) :
    proj (fun _ ↦ m : Label) = 0 ∧ internal (fun _ ↦ m : Label) = 0 := by
  have hs : ∑ i : Fin 5, dir i = 0 := by
    rw [Fin.sum_univ_five, dir_zero, show dir 1 = zeta by simp [dir]]
    exact one_add_zeta_add
  refine ⟨by rw [proj_apply, ← Finset.mul_sum, hs, mul_zero], ?_⟩
  let twice : Fin 5 ≃ Fin 5 :=
    ⟨fun i ↦ i + i, fun i ↦ i + i + i, by decide, by decide⟩
  have hd (i : Fin 5) : dir i ^ 2 = dir (twice i) := by
    change dir i ^ 2 = dir (i + i)
    rw [sq, dir_add]
  change ∑ i : Fin 5, (m : ℂ) * dir i ^ 2 = 0
  simp only [hd, ← Finset.mul_sum, Equiv.sum_comp twice dir, hs, mul_zero]

private theorem weight_zero_separation (M : ℕ) {b : Label} (hw : weight b = 0) (hb : b ≠ 0)
    (hi : ‖internal b‖ ≤ longChord * (10 * (M : ℝ))) :
    shortChord / (10 * ((M : ℝ) + 1)) ≤ ‖proj b‖ := by
  let P := fun k : ℕ ↦ 10 * (M : ℝ) < φ ^ (k + 1)
  have hP : ∃ k, P k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (10 * (M : ℝ)) Real.one_lt_goldenRatio
    exact ⟨k, hk.trans_le (pow_le_pow_right₀ Real.one_lt_goldenRatio.le (Nat.le_succ k))⟩
  let k := Nat.find hP
  have hpk : P k := Nat.find_spec hP
  have hk : φ ^ k ≤ 10 * ((M : ℝ) + 1) := by
    cases h : k with
    | zero =>
      simp only [pow_zero]
      linarith [Nat.cast_nonneg (α := ℝ) M]
    | succ j =>
      have hj : ¬ P j := Nat.find_min hP (show j < k by omega)
      exact (le_of_not_gt hj).trans (by linarith)
  have hp : shortChord * (φ - 1) ^ k ≤ ‖proj b‖ := by
    by_contra! hp
    have hl := (internal_lower_of_proj_lt k hw hb hp).trans hi
    exact hpk.not_ge (le_of_mul_le_mul_left hl longChord_pos)
  have hmul : (φ - 1) * φ = 1 := by nlinarith [Real.goldenRatio_sq]
  have hprod : (φ - 1) ^ k * φ ^ k = 1 := by rw [← mul_pow, hmul, one_pow]
  apply le_trans ?_ hp
  apply (div_le_iff₀ (by positivity)).2
  calc
    shortChord = shortChord * (φ - 1) ^ k * φ ^ k := by rw [mul_assoc, hprod, mul_one]
    _ ≤ shortChord * (φ - 1) ^ k * (10 * ((M : ℝ) + 1)) := by
      exact mul_le_mul_of_nonneg_left hk
        (mul_nonneg shortChord_pos.le (pow_nonneg (sub_nonneg.mpr Real.one_lt_goldenRatio.le) _))

/-- Bounded internal projection gives reciprocal separation for nonzero physical projections. -/
private theorem proj_separation (M : ℕ) {a : Label} (ha : proj a ≠ 0)
    (hi : ‖internal a‖ ≤ 2 * longChord * (M : ℝ)) :
    shortChord / (50 * ((M : ℝ) + 1)) ≤ ‖proj a‖ := by
  let b : Label := 5 • a - fun _ ↦ weight a
  obtain ⟨hp, hu⟩ := constant_projections (weight a)
  have hw : weight b = 0 := by
    dsimp only [b]
    rw [map_sub, map_nsmul, weight_apply (fun _ ↦ weight a : Label)]
    simp
  have hbp : proj b = 5 * proj a := by
    dsimp only [b]
    rw [map_sub, map_nsmul, hp, sub_zero, nsmul_eq_mul]
    norm_num
  have hbi : internal b = 5 * internal a := by
    rw [show b = 5 • a - (fun _ ↦ weight a : Label) from rfl, internal_sub, hu, sub_zero]
    change ∑ i : Fin 5, (((5 : ℕ) • a) i : ℂ) * dir i ^ 2 = _
    simp only [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum]
    rfl
  have hb : b ≠ 0 := by
    intro hb
    exact (mul_ne_zero (by norm_num) ha) (hbp.symm.trans (by rw [hb, map_zero]))
  have hbound : ‖internal b‖ ≤ longChord * (10 * (M : ℝ)) := by
    rw [hbi, norm_mul, Complex.norm_ofNat]
    linarith
  have hsep := weight_zero_separation M hw hb hbound
  rw [hbp, norm_mul, Complex.norm_ofNat] at hsep
  apply (div_le_iff₀ (by positivity)).2
  have h := (div_le_iff₀ (by positivity)).1 hsep
  linarith only [h]

/-- A bounded family with affine label lifts and local transverse separation has at most
linearly many points in the internal budget. -/
theorem exists_linear_bound {S : ℕ → Set ℂ} (v : ℂ) (hv : v ≠ 0) (p : ℂ) (R D C : ℝ)
    (hD : 0 < D) (hC : 0 < C) (hbound : ∀ M, ∀ x ∈ S M, ‖x‖ ≤ R)
    (hlattice : ∀ M, ∀ x ∈ S M, ∃ d : Fin 5, ∃ a : Label,
      x = dir d * p + proj a ∧ ‖internal a‖ ≤ longChord * (M : ℝ))
    (hline : ∀ M, ∀ x ∈ S M, ∀ y ∈ S M,
      ‖x - y‖ < D → ‖x - y‖ ≤ C * |((x - y) / v).im|) :
    ∃ K : ℕ, ∀ M, (S M).Finite ∧ (S M).ncard ≤ K * (M + 1) := by
  classical
  obtain ⟨T, -, hT, hcover⟩ := (isCompact_closedBall (0 : ℂ) R).finite_cover_balls
    (show 0 < D / 2 by positivity)
  let B := |R| / ‖v‖
  let width := shortChord / (50 * C)
  have hwidth : 0 < width := div_pos shortChord_pos (by positivity)
  obtain ⟨L, hL⟩ := exists_nat_gt (2 * B / width)
  refine ⟨5 * T.ncard * L, fun M ↦ ?_⟩
  let step := width / ((M : ℝ) + 1)
  have hstep : 0 < step := by dsimp [step]; positivity
  have hsize (x : S M) : |((x : ℂ) / v).im| ≤ B := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_div]
    exact (div_le_div_iff_of_pos_right (norm_pos_iff.mpr hv)).2
      ((hbound M x x.property).trans (le_abs_self R))
  have hcell (x : S M) : ∃ t : T, (x : ℂ) ∈ ball (t : ℂ) (D / 2) := by
    have hx : (x : ℂ) ∈ closedBall (0 : ℂ) R := by
      simpa only [mem_closedBall, dist_zero_right] using hbound M x x.property
    obtain ⟨t, ht⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨htT, hxt⟩ := mem_iUnion.mp ht
    exact ⟨⟨t, htT⟩, hxt⟩
  choose phase lift hlift hlift_bound using fun x : S M ↦ hlattice M x x.property
  choose cell hcell using hcell
  let scaled (x : S M) := (((x : ℂ) / v).im + B) / step
  have hscaled (x : S M) : 0 ≤ scaled x :=
    div_nonneg (by linarith [(abs_le.mp (hsize x)).1]) hstep.le
  have hbin (x : S M) : ⌊scaled x⌋₊ < L * (M + 1) := by
    apply (Nat.floor_lt (hscaled x)).2
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      scaled x ≤ (2 * B) / step :=
        div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hsize x)).2]) hstep.le
      _ = (2 * B / width) * ((M : ℝ) + 1) := by
        dsimp only [step]
        rw [div_div_eq_mul_div]
        ring
      _ < _ := mul_lt_mul_of_pos_right hL (by positivity)
  let code (x : S M) : Fin 5 × T × Fin (L * (M + 1)) :=
    (phase x, cell x, ⟨⌊scaled x⌋₊, hbin x⟩)
  have hinj : Function.Injective code := by
    intro x y hxy
    have hphase : phase x = phase y := congrArg Prod.fst hxy
    have hcenter : cell x = cell y := congrArg (fun z ↦ z.2.1) hxy
    have hfloor : ⌊scaled x⌋₊ = ⌊scaled y⌋₊ := congrArg (fun z ↦ z.2.2.val) hxy
    by_contra hne
    have hdiff : (x : ℂ) - (y : ℂ) = proj (lift x - lift y) := by
      rw [hlift x, hlift y, hphase, map_sub]
      ring
    have hne' : proj (lift x - lift y) ≠ 0 := by
      rw [← hdiff, sub_ne_zero]
      exact fun h ↦ hne (Subtype.ext h)
    have hi : ‖internal (lift x - lift y)‖ ≤ 2 * longChord * (M : ℝ) := by
      rw [internal_sub]
      exact (norm_sub_le _ _).trans (by linarith [hlift_bound x, hlift_bound y])
    have hsep := proj_separation M hne' hi
    rw [← hdiff] at hsep
    have hsmall : ‖(x : ℂ) - (y : ℂ)‖ < D := by
      have hx := hcell x
      have hy := hcell y
      rw [hcenter] at hx
      rw [mem_ball] at hx hy
      rw [← dist_eq_norm]
      have ht := dist_triangle_right (x : ℂ) (y : ℂ) (cell y : ℂ)
      linarith
    have hperp : |(((x : ℂ) - (y : ℂ)) / v).im| < step := by
      have hx := Nat.floor_le (hscaled x)
      have hy := Nat.floor_le (hscaled y)
      have hx' := Nat.lt_floor_add_one (scaled x)
      have hy' := Nat.lt_floor_add_one (scaled y)
      rw [hfloor] at hx hx'
      have h : |scaled x - scaled y| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      dsimp [scaled] at h
      rw [← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_pos hstep] at h
      rw [sub_div, Complex.sub_im]
      simpa only [div_lt_iff₀ hstep, one_mul] using h
    have hle := hline M x x.property y y.property hsmall
    have hlt := mul_lt_mul_of_pos_left hperp hC
    apply hsep.not_gt (hle.trans_lt (hlt.trans_eq ?_))
    dsimp [step, width]
    field_simp
  let : Finite T := hT.to_subtype
  let : Finite (S M) := Finite.of_injective code hinj
  refine ⟨Set.toFinite (S M), ?_⟩
  simpa only [Nat.card_coe_set_eq, Nat.card_prod, Nat.card_fin, mul_assoc] using
    Nat.card_le_card_of_injective code hinj

end TDCSG.Five.Label

end

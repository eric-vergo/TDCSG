/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MaskSpectrumBasic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A sharp two-point estimate

Pair opposite sites on a line. The second tap cancels from a difference
of products, and each site pays for exactly one residual.
-/

open Filter
open scoped Topology

namespace TDCSG.Walls.MaskPower

/-- Two residuals for each opposite pair give a telescope with a single
boundary product. There is no summability assumption on the line. -/
public theorem pair_telescope {u v : ℂ} {f : ℤ → ℂ} {ε : ℝ} {N : ℕ}
    (he : ∀ k ∈ Finset.Ioc (-(N : ℤ)) N, ‖u * f k + v * f (k - 1)‖ ≤ ε) :
    ‖u * (f 0 * f 0) - u * (f N * f (-(N : ℤ)))‖ ≤
      ε * ∑ j ∈ Finset.range N, (‖f j‖ + ‖f (-(j + 1 : ℤ))‖) := by
  let P (j : ℕ) := u * (f j * f (-(j : ℤ)))
  have step (j : ℕ) (hj : j ∈ Finset.range N) :
      ‖P j - P (j + 1)‖ ≤ ε * (‖f j‖ + ‖f (-(j + 1 : ℤ))‖) := by
    rw [Finset.mem_range] at hj
    have hh := he (-(j : ℤ)) (by rw [Finset.mem_Ioc]; omega)
    rw [show -(j : ℤ) - 1 = -(j + 1 : ℤ) by ring] at hh
    have hh' := he (j + 1) (by rw [Finset.mem_Ioc]; omega)
    rw [add_sub_cancel_right] at hh'
    rw [show P j - P (j + 1) =
        (u * f (-(j : ℤ)) + v * f (-(j + 1 : ℤ))) * f j -
        (u * f (j + 1 : ℤ) + v * f j) * f (-(j + 1 : ℤ)) by unfold P; push_cast; ring]
    apply (norm_sub_le ..).trans
    rw [norm_mul, norm_mul, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hh' (norm_nonneg _))
  rw [← show P 0 = u * (f 0 * f 0) by simp [P]]
  change ‖P 0 - P N‖ ≤ _
  rw [← Finset.sum_range_sub', Finset.mul_sum]
  exact (norm_sum_le ..).trans (Finset.sum_le_sum step)

/-- Absolute mass on the central site and its first `N` pairs of neighbours. -/
@[expose] public noncomputable def lineMass (f : ℤ → ℂ) (N : ℕ) : ℝ :=
  ‖f 0‖ + ∑ j ∈ Finset.range N, (‖f (j + 1 : ℤ)‖ + ‖f (-(j + 1 : ℤ))‖)

/-- With only `2 * N` adjacent tests, the additional error in the squared
estimate is at most the squared mean mass of the noncentral sites, times the tap norm. -/
public theorem pair_crop {u v : ℂ} {f : ℤ → ℂ} {ε : ℝ} {N : ℕ} (hN : 0 < N)
    (he : ∀ k ∈ Finset.Ioc (-(N : ℤ)) N, ‖u * f k + v * f (k - 1)‖ ≤ ε) :
    ‖u‖ * ‖f 0‖ ^ 2 ≤ ε * lineMass f N +
      ‖u‖ * ((lineMass f N - ‖f 0‖) / (2 * N)) ^ 2 := by
  have hε := (norm_nonneg _).trans (he 0 (by rw [Finset.mem_Ioc]; omega))
  let m := (lineMass f N - ‖f 0‖) / (2 * N)
  have hs : ∑ j ∈ Finset.range N, (‖f (j + 1 : ℤ)‖ + ‖f (-(j + 1 : ℤ))‖) ≤
      ∑ _j ∈ Finset.range N, 2 * m := by
    simp only [m, lineMass, add_sub_cancel_left, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    exact le_rfl
  obtain ⟨j, hj, hpair⟩ := Finset.exists_le_of_sum_le
    ⟨0, Finset.mem_range.mpr hN⟩ hs
  let n := j + 1
  have hn : n ≤ N := Finset.mem_range.mp hj
  have hprod : ‖f n‖ * ‖f (-(n : ℤ))‖ ≤ m ^ 2 := by
    have h : ‖f n‖ + ‖f (-(n : ℤ))‖ ≤ 2 * m := by simpa only [n, Nat.cast_add, Nat.cast_one]
      using hpair
    nlinarith [sq_nonneg (‖f n‖ - ‖f (-(n : ℤ))‖), norm_nonneg (f n), norm_nonneg (f (-(n : ℤ)))]
  have hsum : ∑ k ∈ Finset.range n, (‖f k‖ + ‖f (-(k + 1 : ℤ))‖) ≤ lineMass f N := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
      (fun _ _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))) ?_
    have h := Finset.sum_range_succ' (fun k : ℕ ↦ ‖f k‖) N
    rw [Finset.sum_range_succ] at h
    simp only [Nat.cast_zero, Nat.cast_succ] at h
    rw [lineMass, Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith only [h, norm_nonneg (f N)]
  have ht := pair_telescope (u := u) (v := v) (f := f) (N := n) (ε := ε)
    (fun k hk ↦ he k (by rw [Finset.mem_Ioc] at hk ⊢; omega))
  have hb := norm_le_norm_sub_add (u * (f 0 * f 0)) (u * (f n * f (-(n : ℤ))))
  refine le_trans ?_ (hb.trans (add_le_add (ht.trans (mul_le_mul_of_nonneg_left hsum hε)) ?_))
  · simp only [norm_mul, sq, le_refl]
  · rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

/-- Exact adjacent readings force at least `2 * N + 1` times the central
mass in the crop, even for unequal tap moduli. -/
public theorem pair_crop_zero {u v : ℂ} {f : ℤ → ℂ} {N : ℕ} (hN : 0 < N) (hu : u ≠ 0)
    (he : ∀ k ∈ Finset.Ioc (-(N : ℤ)) N, u * f k + v * f (k - 1) = 0) :
    (2 * N + 1 : ℝ) * ‖f 0‖ ≤ lineMass f N := by
  have h := pair_crop (f := f) (u := u) (v := v) (ε := 0) hN
    (fun k hk ↦ by rw [he k hk, norm_zero])
  rw [zero_mul, zero_add, mul_le_mul_iff_right₀ (norm_pos_iff.mpr hu)] at h
  have hs : 0 ≤ lineMass f N - ‖f 0‖ := by
    rw [lineMass, add_sub_cancel_left]
    exact Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hl := le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0 : ℕ)) (by positivity) h
  linarith [(le_div_iff₀ (by positivity : 0 < 2 * (N : ℝ))).mp hl]

/-- Each tap of an arbitrary weighted pair obeys the sharp squared bound.
The weights may have different moduli or vanish. -/
public theorem pair {a b u v : ℂ} (hab : a ≠ b) {c : ℂ → ℂ} (hc : Summable c)
    {ε : ℝ} (he : ∀ z, ‖u * c (z - a) + v * c (z - b)‖ ≤ ε) (x : ℂ) :
    ‖u‖ * ‖c x‖ ^ 2 ≤ ε * ∑' z, ‖c z‖ := by
  have hε := (norm_nonneg _).trans (he x)
  let y (k : ℤ) := x - k * (a - b)
  have hi : Function.Injective y := by
    intro j k hjk
    exact Int.cast_injective (mul_right_cancel₀ (sub_ne_zero.mpr hab) (sub_right_inj.mp hjk))
  let f (k : ℤ) := c (y k)
  have hf : Summable f := hc.comp_injective hi
  have hp : Summable (fun j : ℕ ↦ f j) := hf.comp_injective Nat.cast_injective
  have hn : Summable (fun j : ℕ ↦ f (-(j + 1 : ℤ))) := hf.comp_injective
    (show Function.Injective (fun j : ℕ ↦ -(j + 1 : ℤ)) by intros i j h; simpa using h)
  have hmass : ∑' j : ℕ, (‖f j‖ + ‖f (-(j + 1 : ℤ))‖) ≤ ∑' z, ‖c z‖ := by
    rw [hp.norm.tsum_add hn.norm,
      ← tsum_of_nat_of_neg_add_one (f := fun j ↦ ‖f j‖) hp.norm hn.norm]
    exact hf.norm.tsum_le_tsum_of_inj y hi (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) hc.norm
  let P (j : ℕ) := u * (f j * f (-(j : ℤ)))
  have h (k : ℤ) : ‖u * f k + v * f (k - 1)‖ ≤ ε := by
    have hh := he (y k + a)
    rw [add_sub_cancel_right, show y k + a - b = y (k - 1) by unfold y; push_cast; ring] at hh
    exact hh
  have hn' : Summable (fun j : ℕ ↦ f (-(j : ℤ))) :=
    hf.comp_injective (show Function.Injective (fun j : ℕ ↦ -(j : ℤ)) by
      intros i j h; simpa using h)
  have hlim : Tendsto P atTop (𝓝 0) := by
    simpa only [P, mul_zero] using
      (hp.tendsto_atTop_zero.mul hn'.tendsto_atTop_zero).const_mul u
  have hh := (tendsto_const_nhds (x := P 0) |>.sub hlim).norm
  rw [sub_zero, show ‖P 0‖ = ‖u‖ * ‖c x‖ ^ 2 by simp [P, f, y, sq]] at hh
  apply le_of_tendsto hh
  refine .of_forall fun n ↦ ?_
  rw [show P 0 = u * (f 0 * f 0) by simp [P]]
  refine (pair_telescope (N := n) (fun k _ ↦ h k)).trans ?_
  exact mul_le_mul_of_nonneg_left (((hp.norm.add hn.norm).sum_le_tsum _ (fun _ _ ↦
    add_nonneg (norm_nonneg _) (norm_nonneg _))).trans hmass) hε

end TDCSG.Walls.MaskPower

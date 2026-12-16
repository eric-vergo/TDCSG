/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.TriangleFilterAction
public import TDCSG.Walls.TriangleMajorant
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Finite lower witnesses for strict triangles
-/

@[expose] public section

namespace TDCSG.Walls.TriangleFilter

open Finset AddMonoidAlgebra
open scoped ComplexConjugate

noncomputable section

variable {a b c : ℝ} {p q u v w : ℂ}

/-- Three prescribed magnitudes can cancel at a common phase point. -/
theorem cancellation (hab : c < a + b) (hac : b < a + c) (hbc : a < b + c) :
    ∃ u v w : ℂ, ‖u‖ = a ∧ ‖v‖ = b ∧ ‖w‖ = c ∧ u + v + w = 0 := by
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have hc : 0 < c := by linarith
  obtain ⟨z, hz, _, he⟩ := unit_root ha hb hc hab hac hbc
  refine ⟨a, b * z, -(a + b * z), by simp [abs_of_pos ha], by simp [hz, abs_of_pos hb], ?_,
    add_neg_cancel _⟩
  rw [norm_neg]
  have hz' : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
  apply (sq_eq_sq₀ (norm_nonneg _) hc.le).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  linear_combination b ^ 2 * hz' + he

private theorem character
    (hab : ‖w‖ < ‖u‖ + ‖v‖) (hac : ‖v‖ < ‖u‖ + ‖w‖) (hbc : ‖u‖ < ‖v‖ + ‖w‖) :
    ∃ α β : ℂ, ‖α‖ = 1 ∧ ‖β‖ = 1 ∧ u + v * α + w * β = 0 := by
  have hu : 0 < ‖u‖ := by linarith
  have hv : 0 < ‖v‖ := by linarith
  have hw : 0 < ‖w‖ := by linarith
  obtain ⟨r, s, t, hr, hs, ht, he⟩ := cancellation hab hac hbc
  have hr₀ := norm_pos_iff.mp (hr.symm ▸ hu : 0 < ‖r‖)
  have hv₀ := norm_pos_iff.mp hv
  have hw₀ := norm_pos_iff.mp hw
  refine ⟨s * u / (r * v), t * u / (r * w), ?_, ?_, ?_⟩
  · rw [norm_div, norm_mul, norm_mul, hs, hr, mul_comm, div_self (by positivity)]
  · rw [norm_div, norm_mul, norm_mul, ht, hr, mul_comm, div_self (by positivity)]
  field_simp
  linear_combination u * he

private def roof (n : ℕ) (i : Index) : ℕ := n - (i.1.natAbs + i.2.natAbs)

private theorem roof_diff {n : ℕ} {i j : Index}
    (h : j = i + (1, 0) ∨ j = i + (0, 1)) :
    ‖(roof n j : ℂ) - (roof n i : ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast (roof n i), ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_le]
  have hd : roof n j ≤ roof n i + 1 ∧ roof n i ≤ roof n j + 1 := by
    rcases h with rfl | rfl <;> simp only [roof, Prod.fst_add, Prod.snd_add] <;> omega
  constructor
  · rw [le_sub_iff_add_le]
    linarith [show (roof n i : ℝ) ≤ roof n j + 1 by exact_mod_cast hd.2]
  · rw [sub_le_iff_le_add, add_comm]
    exact_mod_cast hd.1

private theorem bound_diff {X Y Z : ℂ} (he : u + v + w = 0)
    {δ η : ℝ} (hy : ‖Y - X‖ ≤ δ) (hz : ‖Z - X‖ ≤ η) :
    ‖u * X + v * Y + w * Z‖ ≤ ‖v‖ * δ + ‖w‖ * η := by
  rw [show u * X + v * Y + w * Z = v * (Y - X) + w * (Z - X) by linear_combination X * he]
  apply (norm_add_le ..).trans
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hz (norm_nonneg _))

/-- At every independent placement and *every* choice of phases there
are finite signals with peak `n`, mass at most `n (2n+1)²` and bounded residual. -/
theorem tent (hi : Function.Injective (address p q))
    (hab : ‖w‖ < ‖u‖ + ‖v‖) (hac : ‖v‖ < ‖u‖ + ‖w‖) (hbc : ‖u‖ < ‖v‖ + ‖w‖) (n : ℕ) :
    ∃ f : ℂ → ℂ, (Function.support f).Finite ∧ Summable f ∧ ‖f 0‖ = n ∧
      (∑' z, ‖f z‖) ≤ (2 * (n : ℝ) + 1) ^ 2 * n ∧
      ∀ z, ‖u * f z + v * f (z + p) + w * f (z + q)‖ ≤ ‖v‖ + ‖w‖ := by
  classical
  obtain ⟨α, β, hα, hβ, he⟩ := character hab hac hbc
  have hα₀ : α ≠ 0 := norm_ne_zero_iff.mp (hα ▸ one_ne_zero)
  have hβ₀ : β ≠ 0 := norm_ne_zero_iff.mp (hβ ▸ one_ne_zero)
  let g (i : Index) := (α ^ i.1 * β ^ i.2) * roof n i
  let f := Function.extend (address p q) g (fun _ ↦ 0)
  have hfi (i : Index) : f (address p q i) = g i := hi.extend_apply ..
  have hf (i : Index) : ‖f (address p q i)‖ = roof n i := by
    simp [hfi, g, norm_zpow, hα, hβ]
  let S := (box n).image (address p q)
  have hs (z : ℂ) (hz : z ∉ S) : f z = 0 := by
    by_cases h : ∃ i, address p q i = z
    · obtain ⟨i, rfl⟩ := h
      have hn : i ∉ box n := fun h ↦ hz (mem_image_of_mem _ h)
      simp only [box, mem_product, mem_Icc] at hn
      have hr : roof n i = 0 := by unfold roof; omega
      simp [hfi, g, hr]
    · exact Function.extend_apply' _ _ _ h
  refine ⟨f, S.finite_toSet.subset (Function.support_subset_iff.mpr
    fun z hz ↦ by_contra fun hn ↦ hz (hs z hn)), summable_of_ne_finset_zero hs, ?_, ?_, ?_⟩
  · simpa [address, roof] using hf 0
  · rw [tsum_eq_sum (s := S) (fun z hz ↦ by rw [hs z hz, norm_zero])]
    unfold S
    rw [sum_image hi.injOn]
    apply (sum_le_sum (g := fun _ ↦ (n : ℝ)) (fun i _ ↦ ?_)).trans
    · rw [sum_const, nsmul_eq_mul, box, card_product, card_interval]
      push_cast
      exact le_of_eq (by ring)
    · rw [hf]
      exact_mod_cast Nat.sub_le n _
  intro z
  have hp (i : Index) : address p q (i + (1, 0)) = address p q i + p := by
    simp [address, add_smul, add_right_comm]
  have hq (i : Index) : address p q (i + (0, 1)) = address p q i + q := by
    simp [address, add_smul, add_assoc]
  by_cases h : ∃ i, address p q i = z
  · obtain ⟨i, rfl⟩ := h
    rw [← hp, ← hq, hfi, hfi, hfi]
    have hr := bound_diff he (roof_diff (n := n) (i := i) (Or.inl rfl))
      (roof_diff (n := n) (i := i) (Or.inr rfl))
    rw [norm_mul, norm_mul, hα, hβ, mul_one, mul_one, mul_one, mul_one] at hr
    rw [show u * g i + v * g (i + (1, 0)) + w * g (i + (0, 1)) =
        (α ^ i.1 * β ^ i.2) * (u * roof n i + v * α * roof n (i + (1, 0)) +
          w * β * roof n (i + (0, 1))) by
      simp only [g, Prod.fst_add, Prod.snd_add, zpow_add₀ hα₀, zpow_add₀ hβ₀, zpow_one,
        zpow_zero]
      ring, norm_mul, norm_mul, norm_zpow, norm_zpow, hα, hβ, one_zpow, one_zpow, one_mul,
      one_mul]
    exact hr
  · have hz : f z = 0 := Function.extend_apply' _ _ _ h
    have hz₁ : f (z + p) = 0 := by
      apply Function.extend_apply'
      rintro ⟨i, hi'⟩
      exact h ⟨i - (1, 0), add_right_cancel (by rw [← hp, sub_add_cancel, hi'])⟩
    have hz₂ : f (z + q) = 0 := by
      apply Function.extend_apply'
      rintro ⟨i, hi'⟩
      exact h ⟨i - (0, 1), add_right_cancel (by rw [← hq, sub_add_cancel, hi'])⟩
    rw [hz, hz₁, hz₂, mul_zero, mul_zero, mul_zero, add_zero, add_zero, norm_zero]
    positivity

/-- Three distinct sites on a line have the corresponding one-dimensional
tent obstruction whenever the weights add to zero. -/
theorem line_tent (he : u + v + w = 0) (n : ℕ) :
    ∃ f : ℂ → ℂ, (Function.support f).Finite ∧ Summable f ∧ ‖f 0‖ = n ∧
      (∑' z, ‖f z‖) ≤ (2 * (n : ℝ) + 1) * n ∧
      ∀ z, ‖u * f z + v * f (z + 1) + w * f (z + 2)‖ ≤ ‖v‖ + 2 * ‖w‖ := by
  classical
  let a : ℤ → ℂ := Int.cast
  let f := Function.extend a (fun i ↦ (roof n (i, 0) : ℂ)) (fun _ ↦ 0)
  have hi : Function.Injective a := Int.cast_injective
  have hf (i : ℤ) : f (a i) = roof n (i, 0) := hi.extend_apply ..
  let S := (Icc (-(n : ℤ)) n).image a
  have hs (z : ℂ) (hz : z ∉ S) : f z = 0 := by
    by_cases h : ∃ i, a i = z
    · obtain ⟨i, rfl⟩ := h
      have hn : i ∉ Icc (-(n : ℤ)) n := fun h ↦ hz (mem_image_of_mem _ h)
      simp only [mem_Icc] at hn
      have hr : roof n (i, 0) = 0 := by simp only [roof]; omega
      simp [hf, hr]
    · exact Function.extend_apply' _ _ _ h
  have hd (z : ℂ) : ‖f (z + 1) - f z‖ ≤ 1 := by
    by_cases h : ∃ i, a i = z
    · obtain ⟨i, rfl⟩ := h
      rw [show a i + 1 = a (i + 1) by simp [a], hf, hf]
      exact roof_diff (i := (i, 0)) (Or.inl rfl)
    · have hz : f z = 0 := Function.extend_apply' _ _ _ h
      have hz' : f (z + 1) = 0 := by
        apply Function.extend_apply'
        rintro ⟨i, hi'⟩
        exact h ⟨i - 1, by rw [show a (i - 1) = a i - 1 by simp [a], hi', add_sub_cancel_right]⟩
      simp [hz, hz']
  refine ⟨f, S.finite_toSet.subset (Function.support_subset_iff.mpr
    fun z hz ↦ by_contra fun hn ↦ hz (hs z hn)), summable_of_ne_finset_zero hs, ?_, ?_, ?_⟩
  · have h := hf 0
    simp only [a, Int.cast_zero] at h
    simp [h, roof]
  · rw [tsum_eq_sum (s := S) (fun z hz ↦ by rw [hs z hz, norm_zero])]
    unfold S
    rw [sum_image hi.injOn]
    apply (sum_le_sum (g := fun _ ↦ (n : ℝ)) (fun i _ ↦ ?_)).trans
    · rw [sum_const, nsmul_eq_mul, card_interval]
      push_cast
      exact le_rfl
    · rw [hf, Complex.norm_natCast]
      exact_mod_cast Nat.sub_le n _
  intro z
  have h₂ : ‖f (z + 2) - f z‖ ≤ 2 := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (f (z + 1)) _).trans
    rw [show z + 2 = z + 1 + 1 by ring]
    linarith [hd z, hd (z + 1)]
  simpa only [mul_one, mul_comm (2 : ℝ)] using bound_diff he (hd z) h₂

/-- Failure of a proposed power estimate at unit mass, on finite inputs. -/
def Obstruction (p q u v w : ℂ) (m d : ℕ) : Prop :=
  ∀ K : ℝ, 0 < K → ∃ (f : ℂ → ℂ) (ε : ℝ), (Function.support f).Finite ∧ Summable f ∧
    (∑' z, ‖f z‖) ≤ 1 ∧ (∀ z, ‖u * f z + v * f (z + p) + w * f (z + q)‖ ≤ ε) ∧
    K * ε ^ d < ‖f 0‖ ^ m

private theorem obstruction {r m d : ℕ} (h : r * m < (r + 1) * d)
    {B : ℝ} (hb : 0 ≤ B)
    (raw : ∀ n : ℕ, ∃ f : ℂ → ℂ, (Function.support f).Finite ∧ Summable f ∧ ‖f 0‖ = n ∧
      (∑' z, ‖f z‖) ≤ (2 * (n : ℝ) + 1) ^ r * n ∧
      ∀ z, ‖u * f z + v * f (z + p) + w * f (z + q)‖ ≤ B) :
    Obstruction p q u v w m d := by
  intro K hk
  let A : ℝ := 3 ^ r
  have ha : 1 ≤ A := one_le_pow₀ (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (K * B ^ d * A ^ m)
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  have hn₁ : 1 ≤ (n : ℝ) := by
    have h₀ : 0 < n := by exact_mod_cast hn'
    exact_mod_cast h₀
  let D := A * (n : ℝ) ^ (r + 1)
  have hd : 0 < D := by unfold D; positivity
  have hd' : ‖(D : ℂ)‖ = D := by simp [abs_of_pos hd]
  obtain ⟨f, hfin, hf, hpeak, hm, he⟩ := raw n
  refine ⟨fun z ↦ f z / D, B / D, hfin.subset (Function.support_subset_iff.mpr
    fun z hz ↦ by exact fun h₀ ↦ hz (by rw [h₀, zero_div])), hf.div_const _, ?_, ?_, ?_⟩
  · simp only [norm_div, hd', tsum_div_const]
    rw [div_le_iff₀ hd, one_mul]
    apply hm.trans
    unfold D A
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) r) hn'.le
  · intro z
    simp only [← mul_div_assoc, ← add_div, norm_div, hd']
    exact div_le_div_of_nonneg_right (he _) hd.le
  rw [norm_div, hd', hpeak, show (n : ℝ) / D = 1 / (A * (n : ℝ) ^ r) by
    unfold D
    rw [pow_succ]
    field_simp]
  rw [div_pow, div_pow, one_pow, ← mul_div_assoc,
    div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  unfold D
  rw [mul_pow, mul_pow, ← pow_mul (n : ℝ), ← pow_mul (n : ℝ), ← mul_assoc]
  calc
    _ < (n : ℝ) * n ^ (r * m) := mul_lt_mul_of_pos_right hn (by positivity)
    _ = (n : ℝ) ^ (r * m + 1) := (pow_succ' _ _).symm
    _ ≤ (n : ℝ) ^ ((r + 1) * d) := pow_le_pow_right₀ hn₁ h
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ ha (n := d))

theorem line_lower (he : u + v + w = 0) {m d : ℕ} (h : m < 2 * d) :
    Obstruction 1 2 u v w m d :=
  obstruction (r := 1) (B := ‖v‖ + 2 * ‖w‖) (by omega) (by positivity)
    (fun n ↦ by simpa only [pow_one] using line_tent he n)

theorem independent_lower (hi : Function.Injective (address p q))
    (hab : ‖w‖ < ‖u‖ + ‖v‖) (hac : ‖v‖ < ‖u‖ + ‖w‖) (hbc : ‖u‖ < ‖v‖ + ‖w‖)
    {m d : ℕ} (h : 2 * m < 3 * d) :
    Obstruction p q u v w m d :=
  obstruction (r := 2) h (by positivity) (tent hi hab hac hbc)

end

end TDCSG.Walls.TriangleFilter

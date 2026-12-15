/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MaskPowerWave
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Reducing the size of a weighted mask

Convolving with a modulated copy of the input gives two equations.
Their difference eliminates any chosen tap.
-/

namespace TDCSG.Walls.MaskPower

noncomputable section

/-- Convolution by a weighted translation mask. -/
@[expose] public def mask (A : Finset ℂ) (w c : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ a ∈ A, w a * c (z - a)

private def conv (c g : ℂ → ℂ) (z : ℂ) := ∑' x, c (z - x) * g x

variable {A : Finset ℂ} {a b : ℂ} {c g w : ℂ → ℂ} {M ε : ℝ}

private theorem conv_summable (hc : Summable c) (hg : Summable g) (z : ℂ) :
    Summable (fun x ↦ c (z - x) * g x) := by
  refine .of_norm_bounded (hg.norm.mul_left (∑' y, ‖c y‖)) fun x ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hc.norm.le_tsum (z - x) (fun _ _ ↦ norm_nonneg _))
    (norm_nonneg _)

private theorem conv_mass (hc : Summable c) (hg : Summable g) :
    Summable (conv c g) ∧ (∑' z, ‖conv c g z‖) ≤ (∑' z, ‖c z‖) * ∑' x, ‖g x‖ := by
  let F (x z : ℂ) := ‖c (z - x)‖ * ‖g x‖
  have hs (x) : Summable (F x) := ((Equiv.subRight x).summable_iff.mpr hc.norm).mul_right _
  have he (x) : ∑' z, F x z = (∑' z, ‖c z‖) * ‖g x‖ := by
    rw [show F x = fun z ↦ ‖c (z - x)‖ * ‖g x‖ from rfl, tsum_mul_right]
    exact congrArg (· * ‖g x‖) ((Equiv.subRight x).tsum_eq (fun z ↦ ‖c z‖))
  have hf : Summable (Function.uncurry F) := by
    apply (summable_prod_of_nonneg (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    exact ⟨hs, (hg.norm.mul_left _).congr fun x ↦ (he x).symm⟩
  have hb : Summable (fun z ↦ ∑' x, F x z) :=
    ((summable_prod_of_nonneg (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
      hf.prod_symm).2
  have hl (z) : ‖conv c g z‖ ≤ ∑' x, F x z := by
    simpa only [F, conv, norm_mul] using norm_tsum_le_tsum_norm (conv_summable hc hg z).norm
  have ht : Summable (conv c g) := .of_norm_bounded hb hl
  refine ⟨ht, (ht.norm.tsum_le_tsum hl hb).trans_eq ?_⟩
  rw [hf.tsum_comm]
  simp only [he, tsum_mul_left]

private theorem mask_conv (hc : Summable c) (hg : Summable g)
    (he : ∀ z, ‖mask A w c z‖ ≤ ε) (z : ℂ) :
    ‖mask A w (conv c g) z‖ ≤ ε * ∑' x, ‖g x‖ := by
  let F (j x : ℂ) := w j * (c (z - j - x) * g x)
  have hf (j : ℂ) (_ : j ∈ A) : Summable (F j) := (conv_summable hc hg _).mul_left _
  have hh : mask A w (conv c g) z = ∑' x, ∑ j ∈ A, F j x := by
    rw [Summable.tsum_finsetSum hf]
    simp only [F, mask, conv, tsum_mul_left]
  rw [hh, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm (summable_sum hf).norm).trans
    ((summable_sum hf).norm.tsum_le_tsum (fun x ↦ ?_) (hg.norm.mul_left _))
  have h : ∑ j ∈ A, F j x = mask A w c (z - x) * g x := by
    rw [mask, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [F]
    rw [sub_right_comm, mul_assoc]
  rw [h, norm_mul]
  exact mul_le_mul_of_nonneg_right (he _) (norm_nonneg _)

private theorem reduced (hc : Summable c) (hm : (∑' x, ‖c x‖) ≤ M)
    (he : ∀ z, ‖mask A w c z‖ ≤ ε) (a : ℂ) (p : ℂ →+ ℝ) :
    let f := fun x ↦ c x * wave p x
    let v := fun j ↦ w j * (wave p j - wave p a)
    Summable (conv c f) ∧ (∑' z, ‖conv c f z‖) ≤ M ^ 2 ∧
      ∀ z, ‖mask A v (conv c f) z‖ ≤ 2 * ε * M := by
  intro f v
  have hM := (tsum_nonneg (fun x ↦ norm_nonneg (c x))).trans hm
  have hε := (norm_nonneg _).trans (he 0)
  have hf : Summable f := .of_norm_bounded hc.norm fun x ↦ by simp [f, wave_norm]
  have hm' : ∑' x, ‖f x‖ ≤ M := by simpa [f, wave_norm] using hm
  have hh := conv_mass hc hf
  refine ⟨hh.1, hh.2.trans (by rw [sq]; gcongr), ?_⟩
  let u (j : ℂ) := w j * wave p j
  have hu (z) : ‖mask A u f z‖ ≤ ε := by
    have h : mask A u f z = mask A w c z * wave p z := by
      rw [mask, mask, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hw : wave p j * wave p (z - j) = wave p z := by
        rw [← wave_add, add_sub_cancel]
      unfold u f
      rw [← hw]
      ring
    rw [h, norm_mul, wave_norm, mul_one]
    exact he z
  have hcomm : conv f c = conv c f := by
    funext z
    rw [conv, conv, ← (Equiv.subLeft z).tsum_eq]
    refine tsum_congr fun x ↦ ?_
    change f (z - (z - x)) * c (z - x) = _
    rw [sub_sub_cancel, mul_comm]
  intro z
  have h : mask A v (conv c f) z =
      mask A u (conv f c) z - wave p a * mask A w (conv c f) z := by
    rw [hcomm, mask, mask, mask, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold v u
    ring
  rw [h]
  apply (norm_sub_le ..).trans
  rw [norm_mul, wave_norm, one_mul, mul_assoc, two_mul]
  exact add_le_add ((mask_conv hf hc hu z).trans (mul_le_mul_of_nonneg_left hm hε))
    ((mask_conv hc hf he z).trans (mul_le_mul_of_nonneg_left hm' hε))

/-- A uniform estimate at one distinguished tap for all weights and inputs. -/
@[expose] public def Control (A : Finset ℂ) (b : ℂ) (r : ℕ) (K : ℝ) : Prop :=
  ∀ (w c : ℂ → ℂ) (M ε : ℝ), Summable c → (∑' x, ‖c x‖) ≤ M →
    (∀ z, ‖mask A w c z‖ ≤ ε) → ∀ x, ‖w b‖ * ‖c x‖ ^ r ≤ K * ε * M ^ (r - 1)

private theorem step_zero {r : ℕ} {K : ℝ} (hr : 2 ≤ r) (hK : 0 ≤ K)
    (hab : a ≠ b) (ha : a ∈ A)
    (ih : Control (A.erase a) b r K)
    (hc : Summable c) (hm : (∑' x, ‖c x‖) ≤ M) (he : ∀ z, ‖mask A w c z‖ ≤ ε) :
    ‖w b‖ * ‖c 0‖ ^ (2 * r) ≤ (2 * K * 4 ^ r) * ε * M ^ (2 * r - 1) := by
  have hM := (tsum_nonneg (fun x ↦ norm_nonneg (c x))).trans hm
  have hε := (norm_nonneg _).trans (he 0)
  by_cases hb : ‖w b‖ = 0
  · rw [hb, zero_mul]
    positivity
  have hb' := (norm_nonneg _).lt_of_ne (Ne.symm hb)
  let h (z : ℂ) := c (-z) * c z
  have hs : Summable h := by
    simpa only [zero_sub] using conv_summable hc hc 0
  let L := K * (2 * ε * M) * (M ^ 2) ^ (r - 1)
  have hl : 0 ≤ L := by unfold L; positivity
  have hf (p : ℂ →+ ℝ) : ‖1 - wave p (a - b)‖ * ‖reading h p‖ ^ r ≤ L / ‖w b‖ := by
    let v (j) := w j * (wave p j - wave p a)
    let f (x) := c x * wave p x
    obtain ⟨hg, hgm, hgε⟩ := reduced hc hm he a p
    have hmask (z) : mask (A.erase a) v (conv c f) z = mask A v (conv c f) z := by
      rw [mask, mask, Finset.sum_erase_eq_sub ha]
      simp [v]
    have ht := ih v (conv c f) (M ^ 2) (2 * ε * M) hg hgm (fun z ↦ hmask z ▸ hgε z) 0
    have hw : ‖v b‖ = ‖w b‖ * ‖1 - wave p (a - b)‖ := by
      have h₁ : wave p b * (1 - wave p (a - b)) = wave p b - wave p a := by
        rw [mul_sub, mul_one, ← wave_add, add_sub_cancel]
      rw [show v b = _ from rfl, norm_mul, ← h₁, norm_mul, wave_norm, one_mul]
    have hx : conv c f 0 = reading h p := by
      simp only [conv, reading, h, f, zero_sub, mul_assoc]
    rw [hw, hx] at ht
    rw [le_div_iff₀ hb', mul_comm _ ‖w b‖, ← mul_assoc]
    exact ht
  have ht := weighted_atom hs (sub_ne_zero.mpr hab) hr (div_nonneg hl hb'.le) hf
  rw [show h 0 = c 0 * c 0 by simp [h], norm_mul, ← sq, ← pow_mul] at ht
  rw [mul_comm ‖w b‖]
  refine ((le_div_iff₀ hb').mp (ht.trans_eq (mul_div_assoc _ _ _).symm)).trans_eq ?_
  unfold L
  rw [← pow_mul, show 2 * r - 1 = 2 * (r - 1) + 1 by omega, pow_succ]
  ring

/-- Eliminating one tap doubles the exponent in a uniform estimate. -/
public theorem step {r : ℕ} {K : ℝ} (hr : 2 ≤ r) (hK : 0 ≤ K)
    (hab : a ≠ b) (ha : a ∈ A) (ih : Control (A.erase a) b r K) :
    Control A b (2 * r) (2 * K * 4 ^ r) := by
  intro w c M ε hc hm he x
  have hs : Summable (fun z ↦ c (z + x)) := (Equiv.addRight x).summable_iff.mpr hc
  have hm' : ∑' z, ‖c (z + x)‖ ≤ M := ((Equiv.addRight x).tsum_eq (fun z ↦ ‖c z‖)).trans_le hm
  have he' (z) : ‖mask A w (fun z ↦ c (z + x)) z‖ ≤ ε := by
    simpa only [mask, sub_add_eq_add_sub] using he (z + x)
  simpa only [zero_add] using step_zero hr hK hab ha ih hs hm' he'

end

end TDCSG.Walls.MaskPower

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.SpinReferenceBasic
import all TDCSG.Tiling.SpinFlipExample

/-! # The recovered six-word channel on logical matrix units -/

@[expose] public noncomputable section

open scoped ComplexConjugate InnerProductSpace
open TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower TDCSG.Tiling.SpinFlip

namespace TDCSG.Tiling.SpinReference

/-- The corrected channel on |i⟩⟨j| has an identity term and a trace term. -/
def Channel : Prop :=
  ∀ t : Fin 3, ∃ D : Decoder (Fin 2) (Kept t) Bool,
    (∀ i e, (D (WithLp.toLp 2 (branch sixWordCode {t} i e))).fst = 0) ∧
    bell sixWordCode t D = (2 + Real.sqrt 3) / 4 ∧
    ∀ i j k l, ⟪env D (branch sixWordCode {t}) j l, env D (branch sixWordCode {t}) i k⟫_ℂ =
      (if i = k ∧ j = l then (1 + (Real.sqrt 3 : ℂ)) / 3 else 0) +
      (if i = j ∧ k = l then (2 - (Real.sqrt 3 : ℂ)) / 6 else 0)

variable {t : Fin 3} {B : Type} [Fintype B]

/-- The Bell test is the sum of the corresponding four channel entries divided by four. -/
theorem bell_entries (V : Code) (D : Decoder (Fin 2) (Kept t) B) :
    4 * bell V t D =
      ∑ i, ∑ j, (⟪env D (branch V {t}) j j, env D (branch V {t}) i i⟫_ℂ).re := by
  rw [bell, mul_div_cancel₀ _ (by norm_num), norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [Fin.sum_univ_two, inner_add_left, inner_add_right]
  rfl

private def others (t : Fin 3) (p : Bool × Bool) : Kept t :=
  fun j ↦ if j.val = t + 1 then p.1 else p.2

private def pair (t : Fin 3) : Bool × Bool ≃ Kept t :=
  Equiv.ofBijective (others t) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · unfold Function.Injective
      fin_cases t <;> decide
    · simp [Kept, Fintype.card_subtype_compl])

private def bit (t : Fin 3) : Bool ≃ (({t} : Finset (Fin 3)) → Bool) where
  toFun b _ := b
  invFun e := e ⟨t, by simp⟩
  left_inv _ := rfl
  right_inv e := funext fun j ↦ congrArg e (Subtype.ext (Finset.mem_singleton.mp j.property).symm)

private def ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

private def p : Fin 3 → ℂ := ![1, ω, ω ^ 2]

private def q : ℂ := ((Real.sqrt 3 / 3 : ℝ) : ℂ)

/-- Survivor coordinates in cyclic order after the lost bit. -/
private def row (t : Fin 3) (i : Fin 2) (a b c : Bool) : ℂ :=
  if i = 0 then
    if a then (if b || c then 0 else q) else (if b = c then 0 else q)
  else if a then
    if b = c then 0 else if c then q * p (t + 1) else q * p (t + 2)
  else if b && c then q * p t else 0

private theorem coordinates (t : Fin 3) (i : Fin 2) (a b c : Bool) :
    branch sixWordCode {t} i (bit t a) (pair t (b, c)) = row t i a b c := by
  fin_cases t <;> fin_cases i <;> cases a <;> cases b <;> cases c <;> rfl

private theorem unit (t : Fin 3) : p t * conj (p t) = 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h : ω * conj ω = 1 := by
    apply Complex.ext <;> simp [ω, Complex.mul_re, Complex.mul_im] <;> nlinarith
  fin_cases t <;> simp [p, h, ← mul_pow]

private theorem cycle (t : Fin 3) : p (t + 1) + p (t + 2) = -p t := by
  have h : 1 + ω + ω ^ 2 = 0 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    apply Complex.ext <;> simp [ω, pow_two, Complex.mul_re, Complex.mul_im] <;> nlinarith
  fin_cases t
  · change ω + ω ^ 2 = -1
    linear_combination h
  · change ω ^ 2 + 1 = -ω
    linear_combination h
  · change 1 + ω = -(ω ^ 2)
    linear_combination h

private theorem qsq : q ^ 2 = 1 / 3 := by
  have h : (Real.sqrt 3 / 3) ^ 2 = 1 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [q, ← Complex.ofReal_pow, h]
  norm_num

private def u := (1 + q) / 2
private def v := (1 - q) / 2

/-- The two aligned coordinates mix, the other two are diagonal. -/
private def output (t : Fin 3) (i : Fin 2) (a : Bool) (z : Fin 2 × Bool) : ℂ :=
  if (i == 1) = a then
    if (z.1 == 1) = z.2 then
      if i = z.1 then u else -(if a then p t else conj (p t)) * v
    else 0
  else if z = (i, a) then q else 0

private def input (t : Fin 3) (x : Fin 2 × Bool) : EuclideanSpace ℂ (Kept t) :=
  WithLp.toLp 2 (branch sixWordCode {t} x.1 (bit t x.2))

private def image (t : Fin 3) (x : Fin 2 × Bool) : EuclideanSpace ℂ (Fin 2 × Bool) :=
  WithLp.toLp 2 (output t x.1 x.2)

set_option linter.flexible false in
private theorem same_gram (t : Fin 3) (x y : Fin 2 × Bool) :
    ⟪input t x, input t y⟫_ℂ = ⟪image t x, image t y⟫_ℂ := by
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  simp only [input, image, PiLp.inner_apply, RCLike.inner_apply]
  rw [← (pair t).sum_comp]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, coordinates]
  have hq : conj q = q := Complex.conj_ofReal _
  have hu : conj u = u := by simp [u, hq, map_ofNat]
  have hv : conj v = v := by simp [v, hq, map_ofNat]
  fin_cases i <;> fin_cases j <;> cases a <;> cases b <;> simp [output, row, hq, hu, hv]
  · unfold u v
    linear_combination 3 / 2 * qsq - ((1 - q) / 2) ^ 2 * unit t
  · unfold u v
    linear_combination q ^ 2 * cycle t - 3 / 2 * p t * qsq
  · have h := congrArg (starRingEnd ℂ) (cycle t)
    rw [map_add, map_neg] at h
    unfold u v
    linear_combination q ^ 2 * h - 3 / 2 * conj (p t) * qsq
  · linear_combination q ^ 2 * unit t
  · unfold u v
    linear_combination q ^ 2 * (unit (t + 2) + unit (t + 1)) -
      ((1 - q) / 2) ^ 2 * unit t + 3 / 2 * qsq

set_option linter.flexible false in
theorem channel : Channel := by
  intro t
  obtain ⟨D, hD⟩ := (TDCSG.Physics.SiteDecoder.gram_iff_isometry (input t) (image t)).mp
    (same_gram t)
  refine ⟨D, ?_, ?_⟩
  · intro i e
    obtain ⟨a, rfl⟩ := (bit t).surjective e
    exact congrArg (fun z ↦ z.fst) (hD (i, a))
  have he (i k : Fin 2) (a b : Bool) :
      env D (branch sixWordCode {t}) i k (bit t a, b) = output t i a (k, b) :=
    congrArg (fun z ↦ z.snd (k, b)) (hD (i, a))
  suffices h :
      ∀ i j k l, ⟪env D (branch sixWordCode {t}) j l, env D (branch sixWordCode {t}) i k⟫_ℂ =
        (if i = k ∧ j = l then (1 + (Real.sqrt 3 : ℂ)) / 3 else 0) +
        (if i = j ∧ k = l then (2 - (Real.sqrt 3 : ℂ)) / 6 else 0) by
    refine ⟨?_, h⟩
    have hb := bell_entries sixWordCode D
    norm_num [Fin.sum_univ_two, h, Complex.div_re, Complex.div_im] at hb
    linarith
  intro i j k l
  rw [PiLp.inner_apply, Fintype.sum_prod_type, ← (bit t).sum_comp]
  have hq : conj q = q := Complex.conj_ofReal _
  have hu : conj u = u := by simp [u, hq, map_ofNat]
  have hv : conj v = v := by simp [v, hq, map_ofNat]
  simp only [Fintype.sum_bool, RCLike.inner_apply, he]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [output, hq, hu, hv]
  all_goals
    rw [show (Real.sqrt 3 : ℂ) = 3 * q by simp [q]; ring]
    simp only [u, v]
  · linear_combination 5 / 4 * qsq
  · linear_combination qsq / 4 + ((1 - q) / 2) ^ 2 * unit t
  · linear_combination qsq
  · linear_combination qsq
  · linear_combination qsq / 4 + ((1 - q) / 2) ^ 2 * unit t
  · linear_combination 5 / 4 * qsq

end TDCSG.Tiling.SpinReference

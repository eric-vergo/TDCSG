/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A one-sided zero bound for exponential sums

A nonnegative combination of real exponentials agreeing with a sum of `m`
arbitrary real exponentials at more than `2 * m` real nodes agrees everywhere.
The frequencies may coincide, and zero coefficients are allowed.
-/

@[expose] public section

open Finset Real

namespace TDCSG.Continuation.FiniteClock

noncomputable section

private theorem rolle {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    {s : Finset ℝ} (h : ∀ x ∈ s, f x = 0) :
    ∃ t : Finset ℝ, s.card ≤ t.card + 1 ∧ ∀ x ∈ t, g x = 0 := by
  classical
  let gaps := (s ×ˢ s).filter fun p ↦ p.1 < p.2
  have hg (p : ℝ × ℝ) (hp : p ∈ gaps) : ∃ z, z ∈ Set.Ioo p.1 p.2 ∧ g z = 0 := by
    obtain ⟨hp, hlt⟩ := mem_filter.mp hp
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    exact exists_hasDerivAt_eq_zero hlt (continuous_iff_continuousAt.mpr
      (fun x ↦ (hd x).continuousAt)).continuousOn ((h _ hx).trans (h _ hy).symm)
      fun x _ ↦ hd x
  choose! z hz hz' using hg
  refine ⟨gaps.image z, card_le_of_interleaved ?_, ?_⟩
  · intro x hx y hy hxy _
    have hxy' : (x, y) ∈ gaps := mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hxy⟩
    exact ⟨_, mem_image_of_mem z hxy', hz _ hxy'⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact hz' _ hp

private theorem zero_of_deriv {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, g x = 0) {s : Finset ℝ} (hs : 0 < s.card) (h : ∀ x ∈ s, f x = 0) :
    ∀ x, f x = 0 := by
  obtain ⟨y, hy⟩ := card_pos.mp hs
  intro x
  exact (is_const_of_deriv_eq_zero (fun z ↦ (hd z).differentiableAt)
    (fun z ↦ (hd z).deriv.trans (hg z)) x y).trans (h y hy)

variable {ι κ : Type*}

/-- A finite sum of real exponentials with coefficients `c` and frequencies `a`. -/
def expSum (s : Finset ι) (c a : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, c i * exp (a i * x)

private theorem shift (s : Finset ι) (c a : ι → ℝ) (u x : ℝ) :
    expSum s c (fun i ↦ a i - u) x = expSum s c a x / exp (u * x) := by
  simp only [expSum, sub_mul, exp_sub, div_eq_mul_inv, sum_mul, mul_assoc]

private theorem diff (s : Finset ι) (c a : ι → ℝ) (x : ℝ) :
    HasDerivAt (expSum s c a) (expSum s (fun i ↦ c i * a i) a x) x := by
  apply HasDerivAt.fun_sum (A := fun i y ↦ c i * exp (a i * y))
  intro i _
  convert ((((hasDerivAt_id' x).const_mul (a i)).exp).const_mul (c i)) using 1
  ring

/-- Agreement of a nonnegative exponential sum with a second exponential sum
on more than twice as many nodes as the latter has terms forces an identity. -/
theorem expSum_eq {s : Finset ι} {t : Finset κ} {c a : ι → ℝ} {d b : κ → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i) {p : Finset ℝ} (hp : 2 * t.card < p.card)
    (h : ∀ x ∈ p, expSum s c a x = expSum t d b x) :
    ∀ x, expSum s c a x = expSum t d b x := by
  classical
  induction t using Finset.induction_on generalizing c a d b p with
  | empty =>
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < p.card by omega)
    have he := h y hy
    simp only [expSum, sum_empty] at he ⊢
    have hz := (sum_eq_zero_iff_of_nonneg fun i hi ↦
      mul_nonneg (hc i hi) (exp_pos (a i * y)).le).mp he
    intro x
    refine sum_eq_zero fun i hi ↦ ?_
    rw [(mul_eq_zero.mp (hz i hi)).resolve_right (exp_pos _).ne', zero_mul]
  | @insert j t hj ih =>
    let A (i : ι) := a i - b j
    let B (i : κ) := b i - b j
    let f (x : ℝ) := expSum s c A x - expSum (insert j t) d B x
    have hf (x) (hx : x ∈ p) : f x = 0 := by
      unfold f A B
      rw [shift, shift, h x hx, sub_self]
    have df (x) := (diff s c A x).sub (diff (insert j t) d B x)
    have ddf (x) := (diff s (fun i ↦ c i * A i) A x).sub
      (diff (insert j t) (fun i ↦ d i * B i) B x)
    obtain ⟨q, hq, hq'⟩ := rolle df hf
    obtain ⟨r, hr, hr'⟩ := rolle ddf hq'
    rw [card_insert_of_notMem hj] at hp
    have h₂ := ih (c := fun i ↦ c i * A i * A i) (a := A)
      (d := fun i ↦ d i * B i * B i) (b := B)
      (fun i hi ↦ by rw [mul_assoc]; exact mul_nonneg (hc i hi) (mul_self_nonneg _))
      (p := r) (by omega) (fun x hx ↦ by
        have he := sub_eq_zero.mp (hr' x hx)
        simpa only [expSum, sum_insert hj, B, sub_self, mul_zero, zero_mul, zero_add] using he)
    have hg := zero_of_deriv ddf (fun x ↦ by
      apply sub_eq_zero.mpr
      simpa only [expSum, sum_insert hj, B, sub_self, mul_zero, zero_mul, zero_add] using h₂ x)
      (by omega) hq'
    intro x
    have he := sub_eq_zero.mp (zero_of_deriv df hg (by omega) hf x)
    unfold A B at he
    rw [shift, shift] at he
    exact (div_left_inj₀ (exp_pos _).ne').mp he

end

end TDCSG.Continuation.FiniteClock

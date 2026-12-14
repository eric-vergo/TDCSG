/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.FiniteClockProfile
public import TDCSG.Continuation.FiniteClockZeros

/-!
# Five samples of a single-cut profile

Clearing the denominators leaves three products of two hyperbolic cosines.
Two coefficients have the same weak sign. After a possible global sign change,
the remaining product supplies the four unrestricted exponential terms.
-/

@[expose] public section

open Finset Real

namespace TDCSG.Continuation.FiniteClock

noncomputable section

private def pair (P : ℝ × ℝ) (x : ℝ) : ℝ := cosh (P.1 * x) * cosh (P.2 * x)

private def freq (P : ℝ × ℝ) (i : Bool × Bool) : ℝ :=
  (if i.1 then P.1 else -P.1) + (if i.2 then P.2 else -P.2)

private theorem expansion (P : ℝ × ℝ) (k x : ℝ) :
    expSum univ (fun _ ↦ k / 4) (freq P) x = k * pair P x := by
  simp [expSum, Fintype.sum_prod_type, freq, pair, cosh_eq,
    add_mul, exp_add, neg_mul]
  ring

private theorem two_nonneg {P Q R : ℝ × ℝ} {k l r : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l)
    {s : Finset ℝ} (hs : 8 < s.card)
    (he : ∀ x ∈ s, k * pair P x + l * pair Q x + r * pair R x = 0) :
    ∀ x, k * pair P x + l * pair Q x + r * pair R x = 0 := by
  let c (i : Bool × Bool × Bool) := if i.1 then k / 4 else l / 4
  let a (i : Bool × Bool × Bool) := if i.1 then freq P i.2 else freq Q i.2
  have hc (i) (_ : i ∈ univ) : 0 ≤ c i := by unfold c; split <;> positivity
  have heq (x) : expSum univ c a x = k * pair P x + l * pair Q x := by
    rw [← expansion, ← expansion]
    unfold expSum
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [c, a]
  have h := expSum_eq (a := a) (t := univ) (b := freq R) (d := fun _ ↦ -r / 4)
    hc (p := s) (by simpa using hs) (fun x hx ↦ by
      rw [heq, expansion, neg_mul]
      exact eq_neg_of_add_eq_zero_left (he x hx))
  intro x
  have hx := h x
  rw [heq, expansion, neg_mul] at hx
  exact add_eq_zero_iff_eq_neg.mpr hx

private theorem same_sign {P Q R : ℝ × ℝ} {k l r : ℝ} (hkl : 0 ≤ k * l)
    {s : Finset ℝ} (hs : 8 < s.card)
    (he : ∀ x ∈ s, k * pair P x + l * pair Q x + r * pair R x = 0) :
    ∀ x, k * pair P x + l * pair Q x + r * pair R x = 0 := by
  rcases mul_nonneg_iff.mp hkl with h | h
  · exact two_nonneg h.1 h.2 hs he
  · have hneg (x) (hx : x ∈ s) : -k * pair P x + -l * pair Q x + -r * pair R x = 0 := by
      simp only [neg_mul, ← neg_add, he x hx, neg_zero]
    simpa only [neg_mul, ← neg_add, neg_eq_zero] using
      two_nonneg (neg_nonneg.mpr h.1) (neg_nonneg.mpr h.2) hs hneg

private theorem three_pairs {P Q R : ℝ × ℝ} {k l r : ℝ}
    {s : Finset ℝ} (hs : 8 < s.card)
    (he : ∀ x ∈ s, k * pair P x + l * pair Q x + r * pair R x = 0) :
    ∀ x, k * pair P x + l * pair Q x + r * pair R x = 0 := by
  by_cases h : 0 ≤ k * l
  · exact same_sign h hs he
  by_cases h' : 0 ≤ k * r
  · have he' (x) (hx : x ∈ s) : k * pair P x + r * pair R x + l * pair Q x = 0 := by
      rw [add_right_comm, he x hx]
    intro x
    rw [add_right_comm, same_sign h' hs he']
  have hlr : 0 ≤ l * r := by
    have hpos := mul_pos_of_neg_of_neg (lt_of_not_ge h) (lt_of_not_ge h')
    rw [mul_mul_mul_comm] at hpos
    exact (pos_of_mul_pos_right hpos (mul_self_nonneg _)).le
  have he' (x) (hx : x ∈ s) : l * pair Q x + r * pair R x + k * pair P x = 0 := by
    rw [add_comm, ← add_assoc, he x hx]
  intro x
  rw [add_assoc, add_comm, same_sign hlr hs he']

/-- Five distinct positive samples determine the calibration and the two
frequencies of a single cut. The sample nodes need no spacing assumption. -/
theorem five_samples {A B C D u g v h : ℝ} (hb : 0 ≤ B) (ha : B < A)
    (hd : 0 ≤ D) (hc : D < C) (hg : g ≠ 0) {p : Finset ℝ} (hp : 5 ≤ p.card)
    (hpos : ∀ x ∈ p, 0 < x)
    (he : ∀ x ∈ p, u + g * profile A B x = v + h * profile C D x) :
    u = v ∧ g = h ∧ A = C ∧ B = D := by
  classical
  have hdj : Disjoint p (p.image Neg.neg) := by
    refine disjoint_left.mpr fun x hx hx' ↦ ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
    exact (not_lt_of_ge (neg_nonpos.mpr (hpos y hy).le)) (hpos _ hx)
  have hcard : 8 < (p ∪ p.image Neg.neg).card := by
    rw [card_union_of_disjoint hdj, card_image_of_injective _ neg_injective]
    omega
  have clear (x) : u + g * profile A B x = v + h * profile C D x ↔
      (u - v) * pair (A, C) x + g * pair (B, C) x + -h * pair (D, A) x = 0 := by
    simp only [profile, pair]
    have hA := (cosh_pos (A * x)).ne'
    have hC := (cosh_pos (C * x)).ne'
    field_simp
    constructor <;> intro hh <;> linarith
  apply identify hb ha hd hc hg
  simp_rw [clear]
  apply three_pairs hcard
  intro x hx
  rw [← clear]
  rcases mem_union.mp hx with hx | hx
  · exact he x hx
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    simpa only [profile, mul_neg, cosh_neg] using he y hy

end

end TDCSG.Continuation.FiniteClock

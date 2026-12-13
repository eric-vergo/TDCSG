/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CyclotomicSize
public import TDCSG.CriticalRadius.ThinAnnulus

/-!
# Thin annuli for cyclotomic point differences

The two nonvanishing bounds for a thin annulus follow from a single bound on all
conjugates of the point differences. The resulting circle need not have the center
of the annulus.
-/

@[expose] public section

open Complex Metric Set
open scoped ComplexConjugate

namespace TDCSG.CriticalRadius

variable {n : ℕ} {H : ℝ} {u v w : ℂ}

/-- A uniform bound for all conjugates of the circumcenter numerator. -/
theorem CyclotomicSize.circumcenterNum (hu : CyclotomicSize n H u)
    (hv : CyclotomicSize n H v) (hH : 1 ≤ H) :
    CyclotomicSize n (6 * H ^ 4) (circumcenterNum u v) := by
  apply (((hu.mul hu.conj).mul hv).sub ((hv.mul hv.conj).mul hu)).mono
  calc
    _ = 2 * H ^ 3 := by ring
    _ ≤ 6 * H ^ 4 := by gcongr <;> norm_num

/-- A uniform bound for all conjugates of the concyclicity determinant. -/
theorem CyclotomicSize.concyclicDet (hu : CyclotomicSize n H u)
    (hv : CyclotomicSize n H v) (hw : CyclotomicSize n H w) :
    CyclotomicSize n (6 * H ^ 4) (concyclicDet u v w) := by
  have h₁ := ((hu.conj.mul hv).sub (hv.conj.mul hu)).mul (hw.mul hw.conj)
  have h₂ := ((hv.conj.mul hw).sub (hw.conj.mul hv)).mul (hu.mul hu.conj)
  have h₃ := ((hw.conj.mul hu).sub (hu.conj.mul hw)).mul (hv.mul hv.conj)
  exact ((h₁.add h₂).add h₃).mono (le_of_eq (by ring))

/-- Points in a sufficiently thin annulus with uniformly bounded cyclotomic differences lie
on one circle. -/
theorem exists_sphere_of_thin_annulus_of_cyclotomicSize {S : Set ℂ} {p a b c : ℂ}
    {R B δ : ℝ} (hn : 3 ≤ n) (hB : 1 ≤ B) (hR : R ≤ B) (hH : 1 ≤ H)
    (hs : ∀ x ∈ S, R ^ 2 - δ < dist p x ^ 2 ∧ dist p x ≤ R)
    (hsize : ∀ x ∈ S, ∀ y ∈ S, CyclotomicSize n H (y - x))
    (hsmall : 24 * B ^ 2 * δ * (6 * H ^ 4) ^ (Nat.totient n / 2 - 1) < 1)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ z : ℂ, ∃ r : ℝ, S ⊆ sphere z r := by
  have hbound (x : ℂ) (hx : CyclotomicSize n (6 * H ^ 4) x) (hne : x ≠ 0) :
      24 * B ^ 2 * δ < ‖x‖ := by
    by_contra! hle
    exact hsmall.not_ge ((CyclotomicSize.one_le_mul_pow hn hne hx).trans
      (mul_le_mul_of_nonneg_right hle (by positivity)))
  refine exists_sphere_of_thin_annulus hB hR hs ?_ ?_ ha hb hc hab hac hbc
  · intro x hx y hy z hz
    exact hbound _ ((hsize x hx y hy).circumcenterNum (hsize x hx z hz) hH)
  · intro x hx y hy z hz w hw
    exact hbound _ ((hsize x hx y hy).concyclicDet (hsize x hx z hz) (hsize x hx w hw))

end TDCSG.CriticalRadius

end

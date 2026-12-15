/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.ProjectionHeight
public import TDCSG.Continuation.Cost
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# An arithmetic gap around a disk test

The squared radius lies in the rotation field and is not an algebraic integer.
After clearing a denominator we bound its conjugates. Keeping the physical
conjugate pair in the norm gives a gap with denominator of degree
`φ(N) - 2` in the length bound.
-/

@[expose] public section

open Complex Metric
open scoped ComplexConjugate

namespace TDCSG.CriticalRadius.WordMargin

/-- The denominator `Q` clears the squared radius. The bound `P` holds at all
embeddings of the cleared value. For rational squares use `Radius.of_ratio`. -/
structure Radius (N P Q : ℕ) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  two_le : 2 ≤ Q
  size : CyclotomicSize N P ((Q : ℂ) * (r : ℂ) ^ 2)
  nonintegral : ¬ IsIntegral ℤ ((r : ℂ) ^ 2)

/-- Common radial clearance for conjugate bound `H` and depth `L`. -/
noncomputable def gap (N P Q L : ℕ) (H r : ℝ) : ℝ :=
  1 / ((Q : ℝ) * (2 * r + 1) * ((P : ℝ) + Q * (H + 2 * L + 1) ^ 2) ^ (N.totient / 2 - 1))

variable {N P Q L : ℕ} {r H : ℝ} {z x y : ℂ}

private theorem nat_size (N a : ℕ) : CyclotomicSize N a a :=
  ⟨a, by simp, isIntegral_natCast a, fun φ ↦ by simp⟩

/-- Any nonintegral rational square works, even with an unreduced denominator. -/
theorem Radius.of_ratio (hr : 0 ≤ r) (hq : 0 < Q) (hnd : ¬ Q ∣ P)
    (he : (Q : ℝ) * r ^ 2 = P) : Radius N P Q r := by
  have hc : (Q : ℂ) * (r : ℂ) ^ 2 = P := by exact_mod_cast congrArg ofReal he
  have hq' : Q ≠ 1 := by rintro rfl; exact hnd (one_dvd _)
  refine ⟨hr, by omega, hc.symm ▸ nat_size N P, ?_⟩
  intro hi
  have hrat : (r : ℂ) ^ 2 ∈ Set.range Rat.cast := by
    refine ⟨(P : ℚ) / Q, ?_⟩
    push_cast
    rw [div_eq_iff (Nat.cast_ne_zero.mpr hq.ne'), mul_comm, hc]
  obtain ⟨k, hk⟩ := hi.mem_range_ratCast_iff.mp hrat
  apply hnd
  refine Int.natCast_dvd_natCast.mp ⟨k, ?_⟩
  have : (P : ℂ) = Q * (k : ℂ) := by rw [hk, hc]
  exact_mod_cast this

private theorem two_le_factor (hr : Radius N P Q r) : 2 ≤ (Q : ℝ) * (2 * r + 1) := by
  have hq : 2 ≤ (Q : ℝ) := by exact_mod_cast hr.two_le
  exact hq.trans (le_mul_of_one_le_right (by positivity) (by linarith [hr.nonneg]))

private theorem one_le_base (hr : Radius N P Q r) (hh : 0 ≤ H) (L : ℕ) :
    1 ≤ (P : ℝ) + Q * (H + 2 * L + 1) ^ 2 := by
  have hq : 2 ≤ (Q : ℝ) := by exact_mod_cast hr.two_le
  have h : 1 ≤ H + 2 * L + 1 := by linarith [(Nat.cast_nonneg (α := ℝ) L)]
  exact le_add_of_nonneg_of_le (by positivity)
    (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ h))

theorem gap_pos (hr : Radius N P Q r) (hh : 0 ≤ H) (L : ℕ) :
    0 < gap N P Q L H r := by
  have hf := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (two_le_factor hr)
  have hb := zero_lt_one.trans_le (one_le_base hr hh L)
  unfold gap
  positivity

private theorem sq_gap (hn : 3 ≤ N) (hr : Radius N P Q r) {D : ℝ}
    (hz : CyclotomicSize N D z) :
    1 ≤ (Q : ℝ) * |‖z‖ ^ 2 - r ^ 2| * ((P : ℝ) + Q * D ^ 2) ^ (N.totient / 2 - 1) := by
  have hs : CyclotomicSize N (D ^ 2) ((‖z‖ : ℂ) ^ 2) := by
    rw [← mul_conj', sq]
    exact hz.mul hz.conj
  have hne : (‖z‖ : ℂ) ^ 2 ≠ (r : ℂ) ^ 2 := by
    obtain ⟨a, ha, hi, -⟩ := hs
    intro he
    apply hr.nonintegral
    rw [← he, ← ha]
    exact hi.map ((cyclotomicField N).val.restrictScalars ℤ)
  have hq : 0 < Q := by have := hr.two_le; omega
  have hb := ((nat_size N Q).mul hs).sub hr.size
  rw [add_comm, ← mul_sub] at hb
  have h := hb.one_le_mul_pow hn (mul_ne_zero (Nat.cast_ne_zero.mpr hq.ne') (sub_ne_zero.mpr hne))
  rwa [norm_mul, Complex.norm_natCast, ← ofReal_pow, ← ofReal_pow, ← ofReal_sub, norm_real,
    Real.norm_eq_abs] at h

private theorem norm_gap (hn : 3 ≤ N) (hr : Radius N P Q r) (hh : 0 ≤ H + 2 * L)
    (hz : CyclotomicSize N (H + 2 * L + 1) z) :
    gap N P Q L H r ≤ |‖z‖ - r| := by
  have hb : 1 ≤ (P : ℝ) + Q * (H + 2 * L + 1) ^ 2 := by
    simpa using one_le_base hr hh 0
  have hf := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (two_le_factor hr)
  unfold gap
  rw [div_le_iff₀ (mul_pos hf (pow_pos (zero_lt_one.trans_le hb) _))]
  by_cases h : |‖z‖ - r| ≤ 1
  · have hsum : |‖z‖ + r| ≤ 2 * r + 1 := by
      rw [abs_of_nonneg (add_nonneg (norm_nonneg _) hr.nonneg)]
      linarith [(le_abs_self (‖z‖ - r)).trans h]
    have hsq := sq_gap hn hr hz
    rw [sq_sub_sq, abs_mul] at hsq
    refine hsq.trans ?_
    rw [show |‖z‖ - r| * ((Q : ℝ) * (2 * r + 1) *
      ((P : ℝ) + Q * (H + 2 * L + 1) ^ 2) ^ (N.totient / 2 - 1)) =
      Q * ((2 * r + 1) * |‖z‖ - r|) *
      ((P : ℝ) + Q * (H + 2 * L + 1) ^ 2) ^ (N.totient / 2 - 1) by ring]
    gcongr
  · exact one_le_mul_of_one_le_of_one_le (not_le.mp h).le
      (one_le_mul_of_one_le_of_one_le (one_le_two.trans (two_le_factor hr)) (one_le_pow₀ hb))

theorem center_size (N : ℕ) (l : Letter) : CyclotomicSize N 1 l.center := by
  cases l <;> first | exact (CyclotomicSize.one N).neg | exact .one N

/-- The estimate applies on both sides of the rim. -/
theorem test_gap (hn : 3 ≤ N) (hr : Radius N P Q r)
    (hz : CyclotomicSize N (H + 2 * L) z) (l : Letter) :
    gap N P Q L H r ≤ |dist z l.center - r| := by
  rw [dist_eq_norm]
  exact norm_gap hn hr hz.nonneg (hz.sub (center_size _ _))

theorem gap_le_radius (hn : 3 ≤ N) (hr : Radius N P Q r) (hh : 0 ≤ H) (L : ℕ) :
    gap N P Q L H r ≤ r := by
  have hz := norm_gap (H := H) (L := L) hn hr (by positivity)
    ((CyclotomicSize.zero N).mono (by positivity))
  simpa [abs_of_nonneg hr.nonneg] using hz

/-- The same constant also protects distinct endpoint labels under a displacement
strictly smaller than the gap at each point. -/
theorem two_gap_le_dist (hn : 3 ≤ N) (hr : Radius N P Q r)
    (hx : CyclotomicSize N (H + 2 * L) x) (hy : CyclotomicSize N (H + 2 * L) y)
    (hne : x ≠ y) : 2 * gap N P Q L H r ≤ dist x y := by
  have hf := two_le_factor hr
  have hh := hx.nonneg
  have hq : 2 ≤ (Q : ℝ) := by exact_mod_cast hr.two_le
  have hD : H + 2 * L + (H + 2 * L) ≤ (P : ℝ) + Q * (H + 2 * L + 1) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hq (sq_nonneg (H + 2 * L + 1)),
      sq_nonneg (H + 2 * L), Nat.cast_nonneg (α := ℝ) P]
  have hp : 0 < (P : ℝ) + Q * (H + 2 * L + 1) ^ 2 := by
    have : 0 < (Q : ℝ) := by linarith
    positivity
  have h := ((hx.sub hy).mono hD).one_le_mul_pow hn (sub_ne_zero.mpr hne)
  rw [dist_eq_norm, gap, ← mul_div_assoc, mul_one,
    div_le_iff₀ (mul_pos (lt_of_lt_of_le (by norm_num) hf) (pow_pos hp _)), mul_left_comm]
  exact hf.trans (le_mul_of_one_le_right (by linarith) h)

end TDCSG.CriticalRadius.WordMargin

end

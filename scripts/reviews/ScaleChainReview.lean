/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-!
# Independent controls for Sturmian scale and Mahler chains
-/

namespace ScaleChainReview

open Set Polynomial Filter TDCSG TDCSG.CriticalRadius TDCSG.CriticalRadius.Sturmian
open TDCSG.Family TDCSG.Continuation.Mahler TDCSG.Continuation.PrincipalFloor CubicRank Scale

/-- Two half-turns in opposite orders pass the geometric test, yet no infinite track exists. -/
theorem rational_scale :
    (∃ r, AtScale 2 (1 / 2) r 8) ∧ ∀ r, ¬ Supports 2 (1 / 2) r := by
  constructor
  · let w : Bool → List Letter := fun b ↦ if b then [.b, .a] else [.a, .b]
    refine ⟨selectedCost 2 w (1 / 2) 0 8, by norm_num, w, 0, ?_, le_rfl⟩
    have ha : Letter.factor 2 .a = -1 := by
      rw [Letter.factor, show 2 * Real.pi * Complex.I / (↑(2 : ℕ) : ℂ) =
        Real.pi * Complex.I by push_cast; ring, Complex.exp_neg_pi_mul_I]
    have hb : Letter.factor 2 .b = -1 := ha
    rintro (_ | _) y <;>
      norm_num [w, globalWord, Letter.glob, Letter.center, ha, hb, leftCenter, rightCenter,
        Complex.real_smul] <;> ring
  · rintro r ⟨w, hw⟩
    obtain ⟨z, _, hs, hi⟩ := hw 0
    have hm (i : ℕ) : z i ∈ orbit 2 2 r r (z 0) := by
      induction i with
      | zero => exact mem_orbit_self _ _ _ _ _
      | succ i ih => rw [hs]; exact applyWord_mem_orbit _ ih
    have ho := hi.mono (range_subset_iff.mpr hm)
    exact not_finite_iff_infinite.mpr (infinite_GG_of_infinite_orbit ho) (finite_GG (by decide) r r)

/-- At target slope one even the initial bit at phase zero cannot be matched. -/
theorem excluded_endpoint :
    bit 1 0 0 = true ∧ ∀ b ∈ Ioo (0 : ℝ) 1, bit b 0 0 = false := by
  refine ⟨by norm_num [bit], fun b hb ↦ Bool.eq_false_iff.mpr ?_⟩
  rw [ne_eq, bit_eq_true hb.1 hb.2]
  simpa only [Nat.cast_zero, zero_mul, add_zero, Int.fract_zero, not_le] using sub_pos.mpr hb.2

/-- A positive lower bound on displacement suffices even if the slope varies with the radius. -/
theorem varying_scale {n : ℕ} {ε : ℝ} (hn : n ≠ 0) (hε : 0 < ε)
    (h : ∀ t > criticalRadius n, ∃ a ∈ Ioo (0 : ℝ) 1, Irrational a ∧
      ∃ d, ε ≤ ‖d‖ ∧ AtScale n a t d) :
    IsAlgebraic ℚ (criticalRadius n) ∧ (criticalRadius n : ℂ) ^ 2 ∈ cyclotomicField n := by
  obtain ⟨t, ht, hp⟩ := persist hn hε
  obtain ⟨a, ha, hi, d, hd, hs⟩ := h t ht
  exact ((supports_iff hn hi ha).mpr ⟨d, hp a hi ha d hd hs⟩).algebraic hn hi ha

/-- Limiting returns at moving enlarged seeds suffice if their factors violate the gcd bound. -/
theorem moving_returns {n : ℕ} (hn : 3 ≤ n) (hd : n.totient = 6)
    (h : ∀ s > criticalRadius n, ∃ p u, (orbit n n s s p).Infinite ∧
      p ∈ closure (frameEndpoints n s p u) ∧ u ^ (n.gcd 6) ≠ 1) :
    Placement n := by
  by_contra hg
  obtain ⟨ε, hε, he⟩ := thick_holonomy hn hd hg
  obtain ⟨s, hs, hr⟩ := (eventually_mem_nhdsWithin.and he).exists
  obtain ⟨p, u, hp, hu, hne⟩ := h s hs
  obtain ⟨q, hq, hdist⟩ := Metric.mem_closure_iff.mp hu ε hε
  have hf := FrameChain.frame (δ := ε) hp hq
  have hc : FrameChain n s ε p p u := by
    simpa using hf.trans (.jump hf.infinite_right hp (by rwa [dist_comm]))
  exact hne (orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd
    (orderOf_dvd_of_pow_eq_one hc.pow_eq_one) (orderOf_dvd_of_pow_eq_one (hr p u hc))))

/-- A too-small column bound can erase an entire transcendental reading. -/
theorem truncated_column :
    chainColumn 2 1 (X ^ 3) = 0 ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, IsAlgebraic ℚ x → Transcendental ℚ (weighted 2 (X ^ 3) x) := by
  have hc (m : ℕ) := chainCoeff_X_pow_of_not_dvd (b := 2) (n := 3) (m := m) (by decide)
  constructor
  · funext m
    have hm : (m : ℕ) ≠ 3 := by omega
    simp [chainColumn, hc, hm]
  intro x hx hax hy
  have hr : (X ^ 3 : ℚ[X]).coeff 0 = 0 := by simp [coeff_X_pow]
  have ht := (isAlgebraic_weighted_iff_chainTest (by decide) hr hx hax).mp hy
  have h := (chainTest_eq_true_iff (by decide)).mp ht 3 (by decide) (by decide)
  simp [hc] at h

/-- Even a zero column can give a nonzero class at the principal tie threshold. -/
theorem threshold_column :
    chainColumn 2 2 (X - X ^ 2) = 0 ∧ modAlgebraic (weighted 2 (X - X ^ 2) threshold) ≠ 0 := by
  have he : (X - X ^ 2 : ℚ[X]) = X - X.comp (X ^ 2) := by simp
  constructor
  · have h := (chainTest_eq_true_iff (by decide)).mp (chainTest_of_coboundary (by decide) he)
    funext m
    unfold chainColumn
    split
    next hm => exact h m hm.1 hm.2
    next => rfl
  · rw [ne_eq, modAlgebraic_eq_zero_iff, weighted_of_coboundary (by decide) he threshold_mem]
    simpa [Transcendental] using transcendental_threshold

/-- The same two exponents cancel at base two and survive at base four. -/
theorem change_base {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (ha : IsAlgebraic ℚ x) :
    weighted 2 (X ^ 2 - X ^ 4) x = x ^ 2 ∧ Transcendental ℚ (weighted 4 (X ^ 2 - X ^ 4) x) := by
  constructor
  · have he : (X ^ 2 - X ^ 4 : ℚ[X]) = X ^ 2 - (X ^ 2).comp (X ^ 2) := by
      rw [pow_comp, X_comp, ← pow_mul]
    simp [weighted_of_coboundary (by decide) he hx]
  intro hy
  have hr : (X ^ 2 - X ^ 4 : ℚ[X]).coeff 0 = 0 := by simp [coeff_X_pow]
  have ht := (isAlgebraic_weighted_iff_chainTest (by decide) hr hx ha).mp hy
  have h := (chainTest_eq_true_iff (by decide)).mp ht 2 (by decide) (by decide)
  have hD : (X ^ 2 - X ^ 4 : ℚ[X]).natDegree ≤ 4 :=
    natDegree_sub_le _ _ |>.trans (by simp)
  rw [chainCoeff_eq_chainSumUpTo (by decide) (by decide) hD] at h
  simp only [chainSumUpTo, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [coeff_sub, coeff_X_pow] at h

/-- At one transcendental input both directions of the algebraicity test fail.
This input is also excluded as an exact slope at every nonzero order. -/
theorem transcendental_input :
    ∃ x ∈ Ioo (0 : ℝ) 1, Transcendental ℚ x ∧
      chainTest 2 X = false ∧ weighted 2 X x = 1 / 2 ∧
      chainTest 2 (X - X ^ 2) = true ∧ weighted 2 (X - X ^ 2) x = x ∧
      ∀ n : ℕ, n ≠ 0 → ∀ r, ¬ Supports n x r := by
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hc : ContinuousOn dyadic (Icc 0 (1 / 2 : ℝ)) := by
    refine continuousOn_tsum (f := fun i : ℕ ↦ fun y : ℝ ↦ y ^ (2 ^ i : ℕ))
      (fun i ↦ by fun_prop) (hasSum_dyadic hm).summable ?_
    intro i y hy
    rw [Real.norm_of_nonneg (pow_nonneg hy.1 _)]
    exact pow_le_pow_left₀ hy.1 hy.2 _
  have h0 : dyadic 0 < 1 / 2 := by
    simp [dyadic, zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))]
  have h1 : 1 / 2 < dyadic (1 / 2) := by
    refine lt_of_lt_of_le ?_ (dyadic_bounds hm 2).1
    norm_num [Finset.sum_range_succ]
  obtain ⟨x, h, he⟩ := intermediate_value_Ioo hm.1.le hc ⟨h0, h1⟩
  have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨h.1, h.2.trans hm.2⟩
  have hx' : weighted 2 X x = 1 / 2 := by simpa [weighted, dyadic] using he
  have hf : chainTest 2 X = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    have hv := (chainTest_eq_true_iff (by decide)).mp ht 1 (by decide) (by decide)
    have hn := chainCoeff_X_pow_of_not_dvd (b := 2) (n := 1) (m := 1) (by decide)
    simp [hv] at hn
  have htr : Transcendental ℚ x := by
    intro ha
    have ht := (isAlgebraic_weighted_iff_chainTest (b := 2) (by decide) coeff_X_zero hx ha).mp
    rw [hx', hf] at ht
    exact Bool.false_ne_true (ht (by simpa using isAlgebraic_algebraMap (A := ℝ) (1 / 2 : ℚ)))
  have hq : (X - X ^ 2 : ℚ[X]) = X - X.comp (X ^ 2) := by simp
  refine ⟨x, hx, htr, hf, hx', chainTest_of_coboundary (by decide) hq, ?_, ?_⟩
  · simp [weighted_of_coboundary (by decide) hq hx]
  · intro n hn r hs
    exact htr (isAlgebraic_re (isAlgebraic_of_mem_cyclotomicField (hs.slope hn htr.irrational hx)))

#print axioms rational_scale
#print axioms excluded_endpoint
#print axioms varying_scale
#print axioms moving_returns
#print axioms truncated_column
#print axioms threshold_column
#print axioms change_base
#print axioms transcendental_input

end ScaleChainReview

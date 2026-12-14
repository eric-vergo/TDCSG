/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.ExitWalk
public import TDCSG.Continuation.ReturnResolventSeries

/-!
# The triangular transform of first-hit moments

Expand the probability generating function just to the right of one. All terms
of the double sum are nonnegative. Uniqueness on a real half-interval then
identifies its coefficients with the actual marked counts.
-/

@[expose] public section

open Filter Topology Finset TDCSG.Physics.DyadicReturn TDCSG.Continuation.ReturnResolvent

namespace TDCSG.Continuation.ExitWalk

noncomputable section

variable {N j n a : ℕ} {y : ℝ}

/-- Coefficient of degree `p + 1` in the Cayley power of exponent `t`. -/
def coefficient (t p : ℕ) : ℝ :=
  ∑ k ∈ range (p + 1), 2 ^ (k + 1) * (p.choose k : ℝ) * t.choose (k + 1)

theorem coefficient_nonneg (t p : ℕ) : 0 ≤ coefficient t p :=
  sum_nonneg fun _ _ ↦ by positivity

private theorem coefficient_eq (t p : ℕ) :
    coefficient t p = ∑ k ∈ range t, 2 ^ (k + 1) * (p.choose k : ℝ) * t.choose (k + 1) := by
  unfold coefficient
  rcases le_total (p + 1) t with h | h
  · apply sum_subset (range_mono h)
    intro k _ hk
    simp only [mem_range] at hk
    simp [Nat.choose_eq_zero_of_lt (show p < k by omega)]
  · symm
    apply sum_subset (range_mono h)
    intro k _ hk
    simp only [mem_range] at hk
    simp [Nat.choose_eq_zero_of_lt (show t < k + 1 by omega)]

private theorem hasSum_term (hy : ‖y‖ < 1) (t k : ℕ) :
    HasSum (fun p ↦ 2 ^ (k + 1) * (p.choose k : ℝ) * t.choose (k + 1) * y ^ (p + 1))
      ((2 * y / (1 - y)) ^ (k + 1) * t.choose (k + 1)) := by
  rw [← hasSum_nat_add_iff' k, sum_eq_zero (fun p hp ↦ by
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hp)]), sub_zero]
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one k hy).mul_right
    ((2 * y) ^ (k + 1) * t.choose (k + 1))
  convert h using 1
  · funext p
    rw [Nat.add_assoc, pow_add y, mul_pow]
    ring
  · rw [div_pow]
    ring

theorem hasSum_coefficient (hy : ‖y‖ < 1) (t : ℕ) :
    HasSum (fun p ↦ coefficient t p * y ^ (p + 1)) (((1 + y) / (1 - y)) ^ t - 1) := by
  have hy' : 1 - y ≠ 0 := sub_ne_zero.mpr (show y < 1 from (le_abs_self _).trans_lt hy).ne'
  have he : (1 + y) / (1 - y) = 2 * y / (1 - y) + 1 := by field_simp; ring
  rw [he, add_pow, sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
  apply (hasSum_sum (s := range t) (fun k _ ↦ hasSum_term hy t k)).congr_fun
  intro p
  rw [coefficient_eq, sum_mul]

private theorem hasSum_exchange {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {s : ℝ}
    (hf : ∀ t p, 0 ≤ f t p) (hs : ∀ t, HasSum (f t) (g t)) (hg : HasSum g s) :
    (∀ p, Summable (fun t ↦ f t p)) ∧ HasSum (fun p ↦ ∑' t, f t p) s := by
  have hm : Summable (Function.uncurry f) := by
    unfold Function.uncurry
    rw [summable_prod_of_nonneg (fun i ↦ hf i.1 i.2)]
    exact ⟨fun t ↦ (hs t).summable, by simpa [Function.uncurry, fun t ↦ (hs t).tsum_eq] using
      hg.summable⟩
  have hm' := (Equiv.prodComm ℕ ℕ).summable_iff.mpr hm
  refine ⟨hm'.prod_factor, ?_⟩
  have he : (∑' p, ∑' t, f t p) = s := by
    rw [hm.tsum_comm]
    simp_rw [fun t ↦ (hs t).tsum_eq, hg.tsum_eq]
  rw [← he]
  exact hm'.prod.hasSum

private theorem constant_zero {f : ℕ → ℝ}
    (h : ∀ᶠ x : ℝ in 𝓝[>] 0, HasSum (fun i ↦ f i * x ^ i) 0) : f 0 = 0 := by
  have pos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨r, hr, hs⟩ := (pos.and h).exists
  have ht := ((hasSum_nat_add_iff' 1).mpr hs).div_const r
  simp only [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hr.ne'] at ht
  let B := ∑' i, ‖f (i + 1) * r ^ i‖
  have hB : Tendsto (fun x ↦ B * x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))).const_mul B
  suffices |f 0| ≤ 0 by exact abs_nonpos_iff.mp this
  apply ge_of_tendsto hB
  filter_upwards [pos, h, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with x hx hx' hxr
  have hxsum := (hasSum_nat_add_iff' 1).mpr hx'
  simp only [sum_range_one, pow_zero, mul_one, zero_sub] at hxsum
  rw [← abs_neg, ← hxsum.tsum_eq, ← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm hxsum.summable.norm).trans
  refine hasSum_le ?_ hxsum.summable.norm.hasSum (ht.summable.norm.hasSum.mul_right x)
  intro i
  change x < r at hxr
  rw [pow_succ, ← mul_assoc, norm_mul, Real.norm_of_nonneg hx.le, norm_mul, norm_mul,
    norm_pow, norm_pow, Real.norm_of_nonneg hx.le, Real.norm_of_nonneg hr.le]
  gcongr

private theorem coefficients_zero {f : ℕ → ℝ}
    (h : ∀ᶠ x : ℝ in 𝓝[>] 0, HasSum (fun i ↦ f i * x ^ i) 0) (p : ℕ) : f p = 0 := by
  induction p generalizing f with
  | zero => exact constant_zero h
  | succ p ih =>
    have hf := constant_zero h
    apply ih (f := fun i ↦ f (i + 1))
    filter_upwards [h, self_mem_nhdsWithin] with x hx hx'
    change 0 < x at hx'
    simpa only [sum_range_one, hf, zero_mul, sub_zero, zero_div, pow_succ, ← mul_assoc,
      mul_div_cancel_right₀ _ hx'.ne'] using ((hasSum_nat_add_iff' 1).mpr hx).div_const x


private def arc (y : ℝ) : ℂ :=
  (1 + Complex.I * ↑(√y)) / (1 - Complex.I * ↑(√y))

private theorem parameter_arc (hy : 0 ≤ y) (h : 1 - Complex.I * ↑(√y) ≠ 0) :
    parameter (arc y) = (y : ℂ) ∧ arc y + 1 ≠ 0 := by
  have h₁ : arc y + 1 = 2 / (1 - Complex.I * ↑(√y)) := by unfold arc; field_simp; ring
  have h₂ : (arc y - 1) / (arc y + 1) = Complex.I * ↑(√y) := by
    rw [h₁]
    unfold arc
    field_simp
    ring
  rw [parameter, h₂, mul_pow, Complex.I_sq, neg_one_mul, neg_neg,
    ← Complex.ofReal_pow, Real.sq_sqrt hy, h₁]
  exact ⟨rfl, div_ne_zero (by norm_num) h⟩

private theorem hasSum_records (ha : a ≤ n + 1) :
    ∀ᶠ y : ℝ in 𝓝[>] 0,
      HasSum (fun t ↦ mass (2 * (n + 1)) (2 * a) t * ((1 + y) / (1 - y)) ^ t)
        (kernel (n + 1) a (arc y ^ 2)).re ∧
      HasSum (fun p ↦ (4 * recordMoment (cutWeight n a) (2 * (p + 1)) : ℝ) * y ^ (p + 1))
        ((kernel (n + 1) a (arc y ^ 2)).re - 1) := by
  have hc : ContinuousAt arc 0 := by unfold arc; fun_prop (disch := simp)
  have ha0 : arc 0 = 1 := by simp [arc]
  have ht : Tendsto arc (𝓝[>] 0) (𝓝 1) :=
    ha0 ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
  have hc' : ContinuousAt (fun y : ℝ ↦ 1 - Complex.I * ↑(√y)) 0 := by fun_prop
  have hd : ContinuousAt (fun y ↦ 1 + arc y ^ (2 * (n + 1))) 0 := by fun_prop
  have hr : ContinuousAt (fun y : ℝ ↦ (1 + y) / (1 - y) * rate (2 * (n + 1))) 0 := by
    fun_prop (disch := simp)
  filter_upwards [ht.eventually (eventually_hasSum_kernel ha), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by simp)),
    (hc'.eventually_ne (y := 0) (by simp)).filter_mono nhdsWithin_le_nhds,
    (hd.eventually_ne (y := 0) (by simp [ha0])).filter_mono nhdsWithin_le_nhds,
    (hr.eventually (gt_mem_nhds (a := 1) (by simpa using rate_lt_one (2 * (n + 1))))).filter_mono
      nhdsWithin_le_nhds] with y hs hy hy' he hd' hr'
  change 0 < y at hy
  change y < 1 at hy'
  obtain ⟨hp, hw⟩ := parameter_arc hy.le he
  rw [hp] at hs
  constructor
  · have hn : 1 - parameter (arc y) ≠ 0 := by
      rw [hp]
      exact_mod_cast sub_ne_zero.mpr hy'.ne'
    have hu := parameter_eq hw hn
    rw [hp] at hu
    rw [← kernel_double]
    exact hasSum_kernel (by omega) (div_nonneg (by positivity) (by linarith)) hr' hd'
      (by push_cast; exact hu)
  · have hzero : recordMoment (cutWeight n a) 0 = (0 : ℂ) := by
      simp [recordMoment_eq_sum, sum_cutWeight ha]
    have hshift := ((hasSum_nat_add_iff' 1).mpr hs).mul_left 4
    simp only [sum_range_one, mul_zero, hzero, zero_mul, sub_zero,
      mul_div_cancel₀ _ (by norm_num : (4 : ℂ) ≠ 0)] at hshift
    have hr₀ := Complex.hasSum_re hshift
    rw [Complex.sub_re, Complex.one_re] at hr₀
    apply hr₀.congr_fun
    intro p
    rw [← Complex.ofReal_re (4 * _ * _ : ℝ)]
    congr 1
    simp only [recordMoment, cutWeight, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_pow, Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_natCast, apply_ite Complex.ofReal, Complex.ofReal_one,
      Complex.ofReal_zero, mul_assoc]


private theorem hasSum_expansion (hj : j ≤ N) (hy : 0 < y) (hy' : y < 1)
    {s : ℝ} (h : HasSum (fun t ↦ mass N j t * ((1 + y) / (1 - y)) ^ t) s) :
    (∀ p, Summable (fun t ↦ mass N j t * coefficient t p)) ∧
    HasSum (fun p ↦ (∑' t, mass N j t * coefficient t p) * y ^ (p + 1)) (s - 1) := by
  have hy₀ : ‖y‖ < 1 := by rwa [Real.norm_of_nonneg hy.le]
  have h₁ := h.sub (hasSum_mass hj)
  have h₂ (t : ℕ) : HasSum (fun p ↦ mass N j t * coefficient t p * y ^ (p + 1))
      (mass N j t * ((1 + y) / (1 - y)) ^ t - mass N j t) := by
    simpa only [mul_sub, mul_one, mul_assoc] using
      (hasSum_coefficient hy₀ t).mul_left (mass N j t)
  obtain ⟨hm, hs⟩ := hasSum_exchange (fun t p ↦
    mul_nonneg (mul_nonneg (mass_nonneg _ _ _) (coefficient_nonneg _ _)) (by positivity)) h₂ h₁
  refine ⟨fun p ↦ (summable_mul_right_iff (show y ^ (p + 1) ≠ 0 by positivity)).mp (hm p), ?_⟩
  simpa only [tsum_mul_right] using hs

/-- All positive even marked counts are a triangular transform of the binomial
moments. The sum over hitting words really converges. -/
theorem hasSum_moments (ha : a ≤ n + 1) (p : ℕ) :
    HasSum (fun t ↦ mass (2 * (n + 1)) (2 * a) t *
      ∑ k ∈ range (p + 1), 2 ^ (k + 1) * (p.choose k : ℝ) * t.choose (k + 1))
      (4 * recordMoment (cutWeight n a) (2 * (p + 1))) := by
  let P := mass (2 * (n + 1)) (2 * a)
  let A (q : ℕ) := ∑' t, P t * coefficient t q
  let B (q : ℕ) := (4 * recordMoment (cutWeight n a) (2 * (q + 1)) : ℝ)
  have he : ∀ᶠ y : ℝ in 𝓝[>] 0, (∀ q, Summable (fun t ↦ P t * coefficient t q)) ∧
      HasSum (fun q ↦ (A q - B q) * y ^ q) 0 := by
    filter_upwards [hasSum_records ha, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by simp))]
      with y h hy hy'
    change 0 < y at hy
    obtain ⟨hm, hs⟩ := hasSum_expansion (by omega) hy hy' h.1
    refine ⟨hm, ?_⟩
    simpa only [A, B, P, ← sub_mul, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hy.ne',
      sub_self, zero_div] using (hs.sub h.2).div_const y
  have heq : A p = B p := sub_eq_zero.mp (coefficients_zero
    (f := fun q ↦ A q - B q) (he.mono fun _ h ↦ h.2) p)
  obtain ⟨_, hm, _⟩ := he.exists
  change HasSum (fun t ↦ P t * coefficient t p) (B p)
  rw [← heq]
  exact (hm p).hasSum

/-- The first marked count gives half the mean exit time. -/
theorem hasSum_mean (ha : a ≤ n + 1) :
    HasSum (fun t ↦ mass (2 * (n + 1)) (2 * a) t * t)
      (2 * recordMoment (cutWeight n a) 2) := by
  convert (hasSum_moments ha 0).div_const 2 using 1
  · funext t
    simp [Nat.choose_one_right]
    ring
  · norm_num
    ring

/-- The second marked count gives half the raw second moment. -/
theorem hasSum_second (ha : a ≤ n + 1) :
    HasSum (fun t ↦ mass (2 * (n + 1)) (2 * a) t * (t : ℝ) ^ 2)
      (2 * recordMoment (cutWeight n a) 4) := by
  convert (hasSum_moments ha 1).div_const 2 using 1
  · funext t
    norm_num [sum_range_succ, Nat.choose_one_right, Nat.cast_choose_two]
    ring
  · norm_num
    ring

end

end TDCSG.Continuation.ExitWalk

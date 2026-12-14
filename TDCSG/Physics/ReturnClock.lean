/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.ReturnResolvent
public import Mathlib.Analysis.Analytic.Order

/-!
# Analytic clocks for centered even returns

An exact doubling orbit and a normalized analytic germ determine the scale
and the affine calibration of a single reflected cut.
-/

@[expose] public section

open Filter Topology TDCSG.Continuation.ReturnResolvent

namespace TDCSG.Physics.ReturnClock

noncomputable section

/-- The iterates of squaring, starting at the indicated value. -/
def doubling (x : ℝ) (j : ℕ) : ℝ := x ^ (2 : ℕ) ^ j

/-- The multiplicity of the first numerator exponent of a reflected cut. -/
def leadingMultiplicity (m a : ℕ) : ℝ := if m = 2 * a then 2 else 1

/-- The rational continuation of the centered even record series, expressed
in the squared Cayley coordinate. -/
def centered (m a : ℕ) (v : ℝ) : ℝ := (kernel m a v - 1) / 4

/-- The even return substitution is squaring in the positive Cayley coordinate. -/
theorem parameter_square {w : ℝ} (hw : 0 < w) :
    parameter (w ^ 2) = 4 * parameter w / (1 - parameter w) ^ 2 := by
  have hp : w + 1 ≠ 0 := by positivity
  have hq : w ^ 2 + 1 ≠ 0 := by positivity
  have he : 1 - parameter w = 2 * (w ^ 2 + 1) / (w + 1) ^ 2 := by
    unfold parameter
    field_simp
    ring
  rw [he]
  unfold parameter
  field_simp
  ring

private theorem tendsTo_doubling {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    Tendsto (doubling x) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one hx hx').comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))

private theorem tendsTo_doubling_punctured {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    Tendsto (doubling x) atTop (𝓝[≠] 0) := by
  rw [nhdsWithin, tendsto_inf]
  refine ⟨tendsTo_doubling hx.le hx', tendsto_principal.mpr (.of_forall ?_)⟩
  intro j
  simpa [doubling] using pow_ne_zero ((2 : ℕ) ^ j) hx.ne'

private theorem doubling_pow (x : ℝ) (a j : ℕ) :
    (doubling x j) ^ a = doubling (x ^ a) j := by
  simp only [doubling, ← pow_mul, Nat.mul_comm ((2 : ℕ) ^ j)]

private theorem base_eq {x y l r : ℝ} {f g : ℕ → ℝ} (hx : 0 < x) (hy : 0 < y)
    (hf : Tendsto f atTop (𝓝 l)) (hg : Tendsto g atTop (𝓝 r)) (hl : l ≠ 0) (hr : r ≠ 0)
    (h : ∀ᶠ j in atTop, doubling x j * f j = doubling y j * g j) : x = y := by
  have aux {u v s t : ℝ} {F G : ℕ → ℝ} (hu : 0 < u) (hv : 0 < v) (hlt : u < v)
      (hF : Tendsto F atTop (𝓝 s)) (hG : Tendsto G atTop (𝓝 t)) (ht : t ≠ 0)
      (hFG : ∀ᶠ j in atTop, doubling u j * F j = doubling v j * G j) : False := by
    have he : (fun j ↦ doubling (u / v) j * F j) =ᶠ[atTop] G := by
      filter_upwards [hFG] with j hj
      dsimp [doubling] at hj ⊢
      rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hv.ne'), mul_comm (G j)]
      exact hj
    have hz := (tendsTo_doubling (div_nonneg hu.le hv.le) ((div_lt_one hv).mpr hlt)).mul hF
    exact ht (tendsto_nhds_unique hG (by simpa using hz.congr' he))
  exact le_antisymm (le_of_not_gt fun hh ↦ aux hy hx hh hg hf hl (h.mono fun _ ↦ Eq.symm))
    (le_of_not_gt fun hh ↦ aux hx hy hh hf hg hr h)

/-- Eventual agreement on a single doubling orbit determines the clock,
the integer subdivision, the offset and gain, and the whole ordinary germ. -/
theorem rigidity {m a : ℕ} (ha : 0 < a) (ham : 2 * a ≤ m)
    {v t A B : ℝ} (hv : v ∈ Set.Ioo 0 1) (ht : t ∈ Set.Ioo 0 1) (hB : B ≠ 0)
    {H : ℝ → ℝ} (hH : AnalyticAt ℝ H 0) (h₀ : H 0 = 0) (h₁ : deriv H 0 = 1)
    (h : ∀ᶠ j in atTop, A + B * centered m a (doubling v j) = H (doubling t j)) :
    A = B / 4 ∧ A = (leadingMultiplicity m a)⁻¹ ∧ t = v ^ a ∧
      ∃ q : ℕ, 2 ≤ q ∧ m = a * q ∧
        H =ᶠ[𝓝 0] fun x ↦ (leadingMultiplicity m a)⁻¹ * kernel q 1 x := by
  have hvpos : 0 < v := hv.1
  have htpos : 0 < t := ht.1
  have hv₀ := tendsTo_doubling hv.1.le hv.2
  have ht₀ := tendsTo_doubling ht.1.le ht.2
  have hkt : AnalyticAt ℝ (kernel (K := ℝ) m a) 0 := by
    unfold kernel
    fun_prop (disch := positivity)
  have hk₀ : kernel m a (0 : ℝ) = 0 := by
    simp [kernel, zero_pow ha.ne', zero_pow (show m - a ≠ 0 by omega)]
  have hA : A = B / 4 := by
    have hc := hkt.continuousAt.tendsto.comp hv₀
    rw [hk₀] at hc
    have hHc := hH.continuousAt.tendsto.comp ht₀
    rw [h₀] at hHc
    have hlim := tendsto_const_nhds (x := A) |>.add ((hc.sub_const 1).div_const 4 |>.const_mul B)
    have e := tendsto_nhds_unique hlim (hHc.congr' (h.mono fun j hj ↦ hj.symm))
    linarith
  have hEq : ∀ᶠ j in atTop, A * kernel m a (doubling v j) = H (doubling t j) := by
    filter_upwards [h] with j hj
    unfold centered at hj
    rw [← hj, hA]
    ring
  let L (x : ℝ) := (1 + x ^ (m - 2 * a)) / (1 + x ^ m)
  have hL₀ : L 0 = leadingMultiplicity m a := by
    rcases eq_or_lt_of_le ham with hh | hh
    · norm_num [L, leadingMultiplicity, ← hh, zero_pow (show 2 * a ≠ 0 by omega)]
    · simp [L, leadingMultiplicity, hh.ne', zero_pow (show m - 2 * a ≠ 0 by omega),
        zero_pow (show m ≠ 0 by omega)]
  have hL (x : ℝ) : kernel m a x = x ^ a * L x := by
    unfold kernel L
    rw [← mul_div_assoc, mul_add, mul_one, ← pow_add, show a + (m - 2 * a) = m - a by omega]
  have hLc : ContinuousAt L 0 := by unfold L; fun_prop (disch := positivity)
  have hd : (leadingMultiplicity m a) ≠ 0 := by unfold leadingMultiplicity; split <;> norm_num
  have hA₀ : A ≠ 0 := hA ▸ div_ne_zero hB (by norm_num)
  obtain ⟨G, hG, hGe⟩ := hH.exists_eventuallyEq_sum_add_pow_mul 2
  let J (x : ℝ) := 1 + x * G x
  have hJc : ContinuousAt J 0 := continuousAt_const.add (continuousAt_id.mul hG.continuousAt)
  have hJ₀ : J 0 = 1 := by simp [J]
  have hJ : ∀ᶠ x in 𝓝 0, H x = x * J x := by
    filter_upwards [hGe] with x hx
    have hx' : H x = x + x ^ 2 * G x := by
      simpa [Finset.sum_range_succ, h₀, h₁, iteratedDeriv_one, smul_eq_mul] using hx
    rw [hx']
    unfold J
    ring
  have hE : ∀ᶠ j in atTop,
      doubling (v ^ a) j * (A * L (doubling v j)) = doubling t j * J (doubling t j) := by
    filter_upwards [hEq, ht₀.eventually hJ] with j hj hj'
    rw [← doubling_pow, ← hj', ← mul_left_comm, ← hL, hj]
  have hLt : Tendsto (fun j ↦ A * L (doubling v j)) atTop
      (𝓝 (A * leadingMultiplicity m a)) := by
    simpa only [hL₀, Function.comp_apply] using (hLc.tendsto.comp hv₀).const_mul A
  have hJt : Tendsto (fun j ↦ J (doubling t j)) atTop (𝓝 1) := by
    change Tendsto (J ∘ doubling t) atTop (𝓝 1)
    rw [← hJ₀]
    exact hJc.tendsto.comp ht₀
  have htv : t = v ^ a :=
    (base_eq (pow_pos hv.1 _) ht.1 hLt hJt (mul_ne_zero hA₀ hd) one_ne_zero hE).symm
  have he : (fun j ↦ A * L (doubling v j)) =ᶠ[atTop] fun j ↦ J (doubling t j) := by
    filter_upwards [hE] with j hj
    rw [← htv] at hj
    exact mul_left_cancel₀ (pow_ne_zero _ htpos.ne') hj
  have hAd : A = (leadingMultiplicity m a)⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (tendsto_nhds_unique hLt (hJt.congr' he.symm))
  refine ⟨hA, hAd, htv, ?_⟩
  suffices hq : ∃ q : ℕ, 2 ≤ q ∧ m = a * q by
    obtain ⟨q, hq, hm⟩ := hq
    refine ⟨q, hq, hm, ?_⟩
    apply (hH.frequently_eq_iff_eventually_eq ?_).mp
    · have he' : ∀ᶠ j in atTop, H (doubling t j) =
          (leadingMultiplicity m a)⁻¹ * kernel q 1 (doubling t j) := by
        filter_upwards [hEq] with j hj
        rw [← hj, hAd]
        congr 1
        rw [htv, ← doubling_pow, kernel, kernel, pow_one, ← pow_mul, ← pow_mul, hm,
          Nat.mul_sub_left_distrib, Nat.mul_one]
      exact (tendsTo_doubling_punctured ht.1 ht.2).frequently he'.frequently
    · unfold kernel
      fun_prop (disch := positivity)
  rcases eq_or_lt_of_le ham with hh | hh
  · exact ⟨2, le_rfl, by omega⟩
  have hA₁ : A = 1 := by simp [hAd, leadingMultiplicity, hh.ne']
  let R (x : ℝ) := (1 - x ^ (2 * a)) / (1 + x ^ m)
  have hR₀ : R 0 = 1 := by
    simp [R, zero_pow (show 2 * a ≠ 0 by omega), zero_pow (show m ≠ 0 by omega)]
  have hRc : ContinuousAt R 0 := by unfold R; fun_prop (disch := positivity)
  have hR (x : ℝ) (hx : 0 < x) : kernel m a x - x ^ a = x ^ (m - a) * R x := by
    unfold kernel R
    field_simp
    rw [mul_sub, mul_one, ← pow_add, show m - a + 2 * a = a + m by omega, pow_add]
    ring
  have hD : ∀ᶠ j in atTop, H (doubling t j) - doubling t j =
      doubling (v ^ (m - a)) j * R (doubling v j) := by
    filter_upwards [hEq] with j hj
    rw [hA₁, one_mul] at hj
    rw [← hj, htv, ← doubling_pow, hR _ (by unfold doubling; positivity), doubling_pow]
  have hRpos : ∀ᶠ j in atTop, R (doubling v j) ≠ 0 :=
    hv₀.eventually (hRc.eventually_ne (by rw [hR₀]; exact one_ne_zero))
  obtain ⟨k, U, hU, hU₀, hUe⟩ :=
    (hH.fun_sub analyticAt_id).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr (by
      intro hz
      have hf : ∀ᶠ _j : ℕ in atTop, False := by
        filter_upwards [ht₀.eventually hz, hD, hRpos] with j hj h₁' h₂'
        exact (mul_ne_zero (by unfold doubling; positivity) h₂') (h₁'.symm.trans hj)
      exact (eventually_false_iff_eq_bot.mp hf |> atTop_neBot.ne).elim)
  have hUe' : ∀ᶠ j in atTop, doubling (t ^ k) j * U (doubling t j) =
      doubling (v ^ (m - a)) j * R (doubling v j) := by
    filter_upwards [ht₀.eventually hUe, hD] with j hj hj'
    rw [sub_zero, smul_eq_mul, doubling_pow] at hj
    exact hj.symm.trans hj'
  have heq := base_eq (pow_pos ht.1 _) (pow_pos hv.1 _) (hU.continuousAt.tendsto.comp ht₀)
    (by change Tendsto (R ∘ doubling v) atTop (𝓝 1)
        rw [← hR₀]
        exact hRc.tendsto.comp hv₀) hU₀ one_ne_zero hUe'
  rw [htv, ← pow_mul] at heq
  have hk := pow_right_injective₀ hv.1 hv.2.ne heq
  refine ⟨k + 1, ?_, ?_⟩
  · have : 0 < k := by by_contra! hk'; simp [Nat.eq_zero_of_le_zero hk'] at hk; omega
    omega
  · rw [Nat.mul_succ, hk]
    omega

/-- In the Cayley coordinate, the finite centered resolvent has the same
rigidity, with clock base equal to the corresponding power of that coordinate. -/
theorem reading_rigidity {n a : ℕ} (ha : 0 < a) (ham : 2 * a ≤ n + 1)
    {w t A B : ℝ} (hw : w ∈ Set.Ioo 0 1) (ht : t ∈ Set.Ioo 0 1) (hB : B ≠ 0)
    {H : ℝ → ℝ} (hH : AnalyticAt ℝ H 0) (h₀ : H 0 = 0) (h₁ : deriv H 0 = 1)
    (h : ∀ᶠ j in atTop,
      A + B * ((reading n a (doubling w j) - 1) / 4) = H (doubling t j)) :
    A = B / 4 ∧ A = (leadingMultiplicity (n + 1) a)⁻¹ ∧ t = w ^ (2 * a) ∧
      ∃ q : ℕ, 2 ≤ q ∧ n + 1 = a * q ∧
        H =ᶠ[𝓝 0] fun x ↦ (leadingMultiplicity (n + 1) a)⁻¹ * kernel q 1 x := by
  have hwpos : 0 < w := hw.1
  have hw₂ : w ^ 2 ∈ Set.Ioo 0 1 := ⟨by positivity, pow_lt_one₀ hw.1.le hw.2 (by decide)⟩
  rw [pow_mul]
  apply rigidity ha ham hw₂ ht hB hH h₀ h₁
  filter_upwards [h] with j hj
  have hr := reading_eq (K := ℝ) (w := doubling w j) (show a ≤ n + 1 by omega)
    (ne_of_gt (by unfold doubling; positivity)) (ne_of_gt (by unfold doubling; positivity))
  simpa only [hr, doubling_pow, centered] using hj

end

end TDCSG.Physics.ReturnClock

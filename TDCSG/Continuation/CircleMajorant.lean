/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Integral control of the two polynomial derivatives on the circle

Each root gives a term of nonnegative real part on the unit disk.
Clearing denominators relates a logarithmic bound for each group of
roots to the Mahler measures of two polynomials.
-/

open Polynomial MeasureTheory Real
open scoped ComplexConjugate

namespace TDCSG.Continuation.CircleMajorant

noncomputable section

private abbrev full := Set.Ioc (0 : ℝ) (2 * π)

/-- The angular variable runs once around the circle with one endpoint omitted. -/
private theorem eval_ne_zero_ae (p : ℂ[X]) (hp : p ≠ 0) :
    ∀ᵐ t ∂volume.restrict full, p.eval (circleMap 0 1 t) ≠ 0 := by
  have hi : Set.InjOn (circleMap 0 1) full := by
    rw [full, ← Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    exact injOn_circleMap_of_abs_sub_le one_ne_zero (by simp)
  rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
  apply Set.Finite.measure_zero
  apply Set.Finite.of_finite_image (f := circleMap 0 1)
  · refine p.roots.finite_toSet.subset ?_
    rintro z ⟨t, ht, rfl⟩
    apply (mem_roots hp).mpr
    exact not_not.mp fun h ↦ ht fun _ ↦ h
  · exact hi.mono fun t ht ↦ by
      by_contra hn
      exact ht fun ht' ↦ (hn ht').elim

private def logValue (p : ℂ[X]) (t : ℝ) := log ‖p.eval (circleMap 0 1 t)‖

private theorem integrable_logValue (p : ℂ[X]) : IntegrableOn (logValue p) full :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp
    p.intervalIntegrable_mahlerMeasure

/-- Roots on the boundary are allowed in this mean value formula. -/
private theorem mean_logValue (p : ℂ[X]) (hp : ∀ z : ℂ, ‖z‖ < 1 → p.eval z ≠ 0) :
    (∫ t in full, logValue p t) = 2 * π * log ‖p.eval 0‖ := by
  have hp' : p ≠ 0 := by
    intro h
    exact hp 0 (by simp) (by simp [h])
  have hm : p.mahlerMeasure = ‖p.eval 0‖ := by
    rw [p.mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
      (IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul, Multiset.norm_prod_map]
    have he : p.roots.map (fun z ↦ max 1 ‖z‖) = p.roots.map (fun z ↦ ‖0 - z‖) := by
      refine Multiset.map_congr rfl fun z hz ↦ ?_
      have hz' : 1 ≤ ‖z‖ := le_of_not_gt fun h ↦ hp z h ((mem_roots hp').mp hz)
      simp [hz']
    rw [he]
  rw [← hm, ← logMahlerMeasure_eq_log_MahlerMeasure, logMahlerMeasure,
    circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le (by positivity)]
  rw [mul_inv_cancel_left₀ (by positivity : 2 * π ≠ 0)]
  rfl

private def H (s : Multiset ℂ) (f : ℂ → ℂ) (z : ℂ) :=
  (s.map fun a ↦ (1 + f a * z) / (1 - f a * z)).sum

private theorem H_zero (s : Multiset ℂ) (f : ℂ → ℂ) : H s f 0 = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [H]
  | cons a s ih =>
    simp only [H, Multiset.map_cons, Multiset.sum_cons, mul_zero, add_zero, sub_zero,
      div_one, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    rw [add_comm, ← ih]
    simp [H]

private theorem kernel_nonneg {w : ℂ} (hw : ‖w‖ ≤ 1) :
    0 ≤ ((1 + w) / (1 - w)).re := by
  rw [Complex.div_re, ← add_div]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  have hn : Complex.normSq w ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  rw [Complex.normSq_apply] at hn
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im,
    Complex.one_im, Complex.sub_im]
  linarith

private theorem H_nonneg {s : Multiset ℂ} {f : ℂ → ℂ} (hf : ∀ a ∈ s, ‖f a‖ ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ (H s f z).re := by
  induction s using Multiset.induction_on with
  | empty => simp [H]
  | cons a s ih =>
    rw [Multiset.forall_mem_cons] at hf
    unfold H
    rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_re]
    refine add_nonneg (kernel_nonneg ?_) (ih hf.2)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hf.1).trans hz

private theorem dominates {w : ℂ} (hw : 0 ≤ w.re) : 1 ≤ ‖1 + w‖ ∧ ‖w‖ ≤ ‖1 + w‖ := by
  have hh : ‖1 + w‖ ^ 2 = 1 + ‖w‖ ^ 2 + 2 * w.re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq w]
    simp
  constructor <;> nlinarith [norm_nonneg (1 + w), sq_nonneg ‖w‖]

/-- Clearing denominators preserves nonvanishing of the denominator on the open disk. -/
private theorem fraction {s : Multiset ℂ} {f : ℂ → ℂ} (hf : ∀ a ∈ s, ‖f a‖ ≤ 1) :
    ∃ p q : ℂ[X], q.eval 0 = 1 ∧ (∀ z : ℂ, ‖z‖ < 1 → q.eval z ≠ 0) ∧
      ∀ z : ℂ, q.eval z ≠ 0 → p.eval z = H s f z * q.eval z := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, 1, by simp [H]⟩
  | cons a s ih =>
    rw [Multiset.forall_mem_cons] at hf
    obtain ⟨p, q, hq, hq', he⟩ := ih hf.2
    let F := C (f a) * X
    have hF (z : ℂ) : F.eval z = f a * z := by simp [F]
    refine ⟨(1 + F) * q + (1 - F) * p, (1 - F) * q, by simp [hF, hq], ?_, ?_⟩
    · intro z hz
      rw [eval_mul, eval_sub, eval_one, hF]
      refine mul_ne_zero (sub_ne_zero.mpr ?_) (hq' z hz)
      have hu : ‖f a * z‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hf.1).trans_lt hz
      exact fun h ↦ hu.ne (by rw [← h, norm_one])
    · intro z hz
      simp only [eval_mul, eval_sub, eval_one, hF, mul_ne_zero_iff] at hz
      simp only [eval_add, eval_mul, eval_sub, eval_one, hF, he z hz.2]
      have hs : H (a ::ₘ s) f z = (1 + f a * z) / (1 - f a * z) + H s f z := by
        simp [H]
      rw [hs]
      field_simp [hz.1]

private theorem fraction_shift {s : Multiset ℂ} {f : ℂ → ℂ} (hf : ∀ a ∈ s, ‖f a‖ ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ p q : ℂ[X], q.eval 0 = 1 ∧ (∀ z : ℂ, ‖z‖ < 1 → q.eval z ≠ 0) ∧
      (∀ z : ℂ, ‖z‖ < 1 → p.eval z ≠ 0) ∧
      ∀ z : ℂ, q.eval z ≠ 0 → p.eval z = (1 + r * H s f z) * q.eval z := by
  obtain ⟨p, q, hq, hq', he⟩ := fraction hf
  let P := q + C (r : ℂ) * p
  have hP (z : ℂ) (hz : q.eval z ≠ 0) :
      P.eval z = (1 + r * H s f z) * q.eval z := by
    unfold P
    rw [eval_add, eval_mul, eval_C, he z hz]
    ring
  refine ⟨P, q, hq, hq', ?_, hP⟩
  intro z hz
  rw [hP z (hq' z hz)]
  have hn : 0 ≤ ((r : ℂ) * H s f z).re := by
    simpa using mul_nonneg hr (H_nonneg hf hz.le)
  exact mul_ne_zero (norm_pos_iff.mp (zero_lt_one.trans_le (dominates hn).1)) (hq' z hz)

/-- `log ‖1 + r H‖` has mean at most `r` times the number of terms. -/
private theorem positive_sum {s : Multiset ℂ} {f : ℂ → ℂ} (hf : ∀ a ∈ s, ‖f a‖ ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ g : ℝ → ℝ, IntegrableOn g full ∧ (∫ t in full, g t) ≤ 2 * π * (r * s.card) ∧
      ∀ᵐ t ∂volume.restrict full, 0 ≤ g t ∧
        r * ‖H s f (circleMap 0 1 t)‖ ≤ exp (g t) := by
  obtain ⟨p, q, hq, hq', hp, hP⟩ := fraction_shift hf hr
  refine ⟨fun t ↦ logValue p t - logValue q t,
    (integrable_logValue p).sub (integrable_logValue q), ?_, ?_⟩
  · have h₀ : p.eval 0 = ((1 + r * s.card : ℝ) : ℂ) := by
      rw [hP 0 (by simp [hq]), hq, H_zero]
      push_cast
      simp
    rw [integral_sub (integrable_logValue p) (integrable_logValue q),
      mean_logValue p hp, mean_logValue q hq', h₀, hq, norm_one, log_one,
      mul_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa using log_le_sub_one_of_pos (show 0 < 1 + r * s.card by positivity)
  · filter_upwards [eval_ne_zero_ae q (by intro h; simp [h] at hq)] with t ht
    let z := circleMap 0 1 t
    have hn : 0 ≤ ((r : ℂ) * H s f z).re := by
      simpa using mul_nonneg hr (H_nonneg hf (show ‖z‖ ≤ 1 by simp [z]))
    obtain ⟨h₁, h₂⟩ := dominates hn
    have hg : logValue p t - logValue q t = log ‖1 + r * H s f z‖ := by
      unfold logValue
      rw [hP _ ht, norm_mul, Real.log_mul (zero_lt_one.trans_le h₁).ne'
        (norm_ne_zero_iff.mpr ht), add_sub_cancel_right]
    rw [hg, exp_log (zero_lt_one.trans_le h₁)]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at h₂
    exact ⟨log_nonneg h₁, h₂⟩

private def innerRoots (s : Multiset ℂ) := s.filter fun a ↦ ‖a‖ < 1

private def outerRoots (s : Multiset ℂ) := s.filter fun a ↦ ¬ ‖a‖ < 1

private theorem inner_identity {a z : ℂ} (hz : ‖z‖ = 1) (ha : z ≠ a) :
    2 * z * (1 / (z - a)) = 1 + conj ((1 + conj a * z) / (1 - conj a * z)) := by
  rw [map_div₀, map_add, map_sub, map_mul, map_one, starRingEnd_self_apply,
    ← Complex.inv_eq_conj hz]
  have hz' : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero)
  have hd : 1 - a * z⁻¹ = (z - a) / z := by field_simp
  rw [hd, div_div_eq_mul_div]
  field_simp [sub_ne_zero.mpr ha]
  ring

private theorem outer_identity {a z : ℂ} (ha : z ≠ a) (ha' : ¬ ‖a‖ < 1) :
    2 * z * (1 / (z - a)) = 1 - (1 + a⁻¹ * z) / (1 - a⁻¹ * z) := by
  have ha₀ : a ≠ 0 := fun h ↦ ha' (by simp [h])
  have hd : 1 - a⁻¹ * z = -(z - a) / a := by
    field_simp
    ring
  rw [hd, div_div_eq_mul_div]
  field_simp [sub_ne_zero.mpr ha]
  ring

private theorem roots_identity (s : Multiset ℂ) {z : ℂ} (hz : ‖z‖ = 1)
    (hs : ∀ a ∈ s, z ≠ a) :
    2 * z * (s.map fun a ↦ 1 / (z - a)).sum =
      s.card + conj (H (innerRoots s) conj z) - H (outerRoots s) (·⁻¹) z := by
  induction s using Multiset.induction_on with
  | empty => simp [H, innerRoots, outerRoots]
  | cons a s ih =>
    rw [Multiset.forall_mem_cons] at hs
    rw [Multiset.map_cons, Multiset.sum_cons, mul_add, ih hs.2,
      Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    by_cases ha : ‖a‖ < 1
    · rw [inner_identity hz hs.1]
      simp only [innerRoots, outerRoots, Multiset.filter_cons, ha, not_true_eq_false,
        ↓reduceIte, Multiset.zero_add, Multiset.singleton_add, H,
        Multiset.map_cons, Multiset.sum_cons, map_add]
      ring
    · rw [outer_identity hs.1 ha]
      simp only [innerRoots, outerRoots, Multiset.filter_cons, ha, not_false_eq_true,
        ↓reduceIte, Multiset.zero_add, Multiset.singleton_add, H,
        Multiset.map_cons, Multiset.sum_cons]
      ring

private theorem derivative_identity {p : ℂ[X]} (hp : p ≠ 0) {z : ℂ}
    (hz : ‖z‖ = 1) (he : p.eval z ≠ 0) :
    2 * (z * eval z (derivative p)) =
      ((p.natDegree : ℂ) + conj (H (innerRoots p.roots) conj z) -
        H (outerRoots p.roots) (·⁻¹) z) * p.eval z := by
  have hs (a : ℂ) (ha : a ∈ p.roots) : z ≠ a := by
    rintro rfl
    exact he ((mem_roots hp).mp ha)
  rw [(IsAlgClosed.splits p).eval_derivative_eq_eval_mul_sum he,
    (IsAlgClosed.splits p).natDegree_eq_card_roots, ← roots_identity p.roots hz hs]
  ring

private theorem side_bound {n : ℕ} {δ E : ℝ} (hδ : 0 < δ) (hE : δ ≤ E)
    {A B v P : ℂ} (hA : δ * ‖A‖ ≤ n * E) (hB : δ * ‖B‖ ≤ n * E)
    (hv : 2 * v = ((n : ℂ) + B - A) * P) :
    δ * ‖v‖ ≤ (3 / 2) * n * ‖P‖ * E := by
  have hn : δ * ‖(n : ℂ)‖ ≤ n * E := by
    rw [Complex.norm_natCast, mul_comm]
    exact mul_le_mul_of_nonneg_left hE (by positivity)
  have h : δ * ‖(n : ℂ) + B - A‖ ≤ 3 * n * E := by
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
      (add_le_add_left (norm_add_le ..) _)) hδ.le).trans ?_
    rw [mul_add, mul_add]
    linarith only [hn, hA, hB]
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  calc
    _ = δ * ‖2 * v‖ := by simp [mul_left_comm]
    _ = δ * ‖(n : ℂ) + B - A‖ * ‖P‖ := by rw [hv, norm_mul, mul_assoc]
    _ ≤ 3 * n * E * ‖P‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = _ := by ring

private theorem both_bound {n : ℕ} (hn : 0 < n) {δ x y : ℝ} (hδ : 0 < δ)
    (hle : δ ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) {A B v P : ℂ}
    (hA : δ / n * ‖A‖ ≤ exp x) (hB : δ / n * ‖B‖ ≤ exp y)
    (hv : 2 * v = ((n : ℂ) + B - A) * P) :
    δ * max ‖v‖ ‖(n : ℂ) * P - v‖ ≤ (3 / 2) * n * ‖P‖ * exp (x + y) := by
  have hE := hle.trans (one_le_exp_iff.mpr (add_nonneg hx hy))
  have h (u : ℝ) (hu : δ / n * u ≤ exp (x + y)) : δ * u ≤ n * exp (x + y) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (n : ℝ)), mul_comm (exp _)] at hu
    exact hu
  have ha := h _ (hA.trans (exp_le_exp.mpr (le_add_of_nonneg_right hy)))
  have hb := h _ (hB.trans (exp_le_exp.mpr (le_add_of_nonneg_left hx)))
  rw [mul_max_of_nonneg _ _ hδ.le]
  refine max_le (side_bound hδ hE ha hb hv) (side_bound hδ hE hb ha ?_)
  rw [mul_sub, hv]
  ring

/-- Both complementary derivative terms admit the same nonnegative logarithmic
majorant. Its mean is at most `δ` on the entire unit circle. -/
public theorem derivative_majorant (p : ℂ[X]) (hp : 0 < p.natDegree) (δ : ℝ)
    (hδ : 0 < δ) (hle : δ ≤ 1) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Set.Ioc (0 : ℝ) (2 * Real.pi)) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)), 0 ≤ g t) ∧
      (∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), g t) ≤ 2 * Real.pi * δ ∧
      ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)),
        let z := circleMap 0 1 t
        let D := (p.natDegree : ℂ)
        let v := z * eval z (derivative p)
        δ * max ‖v‖ ‖D * p.eval z - v‖ ≤
          (3 / 2) * p.natDegree * ‖p.eval z‖ * Real.exp (g t) := by
  have hp' : p ≠ 0 := fun h ↦ by simp [h] at hp
  have ho (a : ℂ) (ha : a ∈ outerRoots p.roots) : ‖a⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_not_gt (Multiset.mem_filter.mp ha).2)
  have hi (a : ℂ) (ha : a ∈ innerRoots p.roots) : ‖conj a‖ ≤ 1 := by
    rw [Complex.norm_conj]
    exact (Multiset.mem_filter.mp ha).2.le
  have hr : 0 ≤ δ / p.natDegree := by positivity
  obtain ⟨x, hx, hx', hx''⟩ := positive_sum (f := fun a ↦ a⁻¹) ho hr
  obtain ⟨y, hy, hy', hy''⟩ := positive_sum (f := conj) hi hr
  refine ⟨fun t ↦ x t + y t, hx.add hy, ?_, ?_, ?_⟩
  · filter_upwards [hx'', hy''] with t ht hu
    exact add_nonneg ht.1 hu.1
  · have hn : (outerRoots p.roots).card + (innerRoots p.roots).card = p.natDegree := by
      rw [add_comm, ← Multiset.card_add, innerRoots, outerRoots,
        Multiset.filter_add_not, (IsAlgClosed.splits p).natDegree_eq_card_roots]
    rw [integral_add hx hy]
    refine (add_le_add hx' hy').trans_eq ?_
    rw [← mul_add, ← mul_add, ← Nat.cast_add, hn, div_mul_cancel₀ _ (by positivity)]
  · filter_upwards [hx'', hy'', eval_ne_zero_ae p hp'] with t ht hu he
    have hz : ‖circleMap 0 1 t‖ = 1 := by simp
    have hv := derivative_identity hp' hz he
    exact both_bound hp hδ hle ht.1 hu.1 ht.2 (by rw [Complex.norm_conj]; exact hu.2) hv

end

end TDCSG.Continuation.CircleMajorant

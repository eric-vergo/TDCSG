/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.CotangentSpectrumMellin
public import TDCSG.Continuation.CotangentSpectrumBeta

/-!
# Uniform estimates for the rational expansion

The inverse linear denominators have a difference bounded by a telescoping
real majorant. One estimate consequently covers both parities.
-/

@[expose] public section

open Complex Filter Finset MeasureTheory Set
open scoped Real Topology

namespace TDCSG.Continuation.CotangentSpectrum

noncomputable section

variable {N : ℕ} [NeZero N]

private def reciprocal (u : ℝ) (n : ℕ) : ℂ :=
  1 / ((n : ℂ) + 1 + I * u)

private def majorant (u : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1 + |u|)⁻¹

private theorem denominator_bound (u : ℝ) (n : ℕ) :
    ((n : ℝ) + 1 + |u|) / 2 ≤ ‖(n : ℂ) + 1 + I * u‖ := by
  have hr : (n : ℝ) + 1 ≤ ‖(n : ℂ) + 1 + I * u‖ := by
    simpa [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)] using
      abs_re_le_norm ((n : ℂ) + 1 + I * u)
  have hi : |u| ≤ ‖(n : ℂ) + 1 + I * u‖ := by
    simpa using abs_im_le_norm ((n : ℂ) + 1 + I * u)
  linarith

private theorem norm_reciprocal_le (u : ℝ) (n : ℕ) :
    ‖reciprocal u n‖ ≤ 2 * majorant u n := by
  rw [reciprocal, one_div, norm_inv]
  calc
    _ ≤ (((n : ℝ) + 1 + |u|) / 2)⁻¹ :=
      inv_anti₀ (by positivity) (denominator_bound u n)
    _ = _ := by rw [majorant, inv_div, div_eq_mul_inv]

private theorem norm_reciprocal_sub_le (u : ℝ) (n : ℕ) :
    ‖reciprocal u (n + 1) - reciprocal u n‖ ≤ 4 * (majorant u n - majorant u (n + 1)) := by
  have hn (j : ℕ) : (j : ℂ) + 1 + I * u ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp only [add_re, natCast_re, one_re, mul_re, I_re, ofReal_re, I_im, ofReal_im,
      zero_mul, mul_zero, sub_zero, add_zero, zero_re] at h'
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hdiff :
      reciprocal u (n + 1) - reciprocal u n = -reciprocal u n * reciprocal u (n + 1) := by
    unfold reciprocal
    push_cast
    have h₁ := hn n
    have h₂ := hn (n + 1)
    push_cast at h₂
    field_simp
    ring
  have hm : majorant u n * majorant u (n + 1) = majorant u n - majorant u (n + 1) := by
    unfold majorant
    push_cast
    field_simp
    ring
  rw [hdiff, norm_mul, norm_neg, ← hm]
  calc
    _ ≤ (2 * majorant u n) * (2 * majorant u (n + 1)) := by
      apply mul_le_mul (norm_reciprocal_le _ _) (norm_reciprocal_le _ _) (norm_nonneg _)
      exact mul_nonneg two_pos.le (inv_nonneg.mpr (by positivity))
    _ = _ := by ring

private theorem reciprocal_partial_bound (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (u : ℝ) (K : ℕ) :
    ‖∑ n ∈ range K, reciprocal u n * χ (↑(n + 1) : ZMod N)‖ ≤
      (N : ℝ) * (4 * majorant u 0) := by
  cases K with
  | zero =>
    simpa only [range_zero, sum_empty, norm_zero] using
      (show 0 ≤ (N : ℝ) * (4 * majorant u 0) by unfold majorant; positivity)
  | succ K =>
    have hab := sum_range_by_parts (reciprocal u) (fun n : ℕ ↦ χ (↑(n + 1) : ZMod N)) (K + 1)
    simp only [Nat.add_sub_cancel, smul_eq_mul] at hab
    rw [hab]
    let A (K : ℕ) := ∑ n ∈ range K, χ (↑(n + 1) : ZMod N)
    change ‖reciprocal u K * A (K + 1) -
      ∑ i ∈ range K, (reciprocal u (i + 1) - reciprocal u i) * A (i + 1)‖ ≤ _
    calc
      _ ≤ ‖reciprocal u K * A (K + 1)‖ +
          ∑ i ∈ range K, ‖(reciprocal u (i + 1) - reciprocal u i) * A (i + 1)‖ :=
        (norm_sub_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _ ≤ (4 * majorant u K) * N +
          ∑ i ∈ range K, (4 * (majorant u i - majorant u (i + 1))) * (N : ℝ) := by
        simp only [norm_mul]
        refine add_le_add (mul_le_mul ?_ (norm_character_partial_sum_le χ hχ _)
          (norm_nonneg _) (by unfold majorant; positivity)) ?_
        · exact (norm_reciprocal_le _ _).trans (mul_le_mul_of_nonneg_right
            (by norm_num) (inv_nonneg.mpr (by positivity)))
        · refine sum_le_sum fun i _ ↦ mul_le_mul (norm_reciprocal_sub_le _ _)
            (norm_character_partial_sum_le χ hχ _) (norm_nonneg _) ?_
          exact (norm_nonneg _).trans (norm_reciprocal_sub_le _ _)
      _ = _ := by
        have h := (sum_range_succ (majorant u) K).symm.trans (sum_range_succ' (majorant u) K)
        have ht : ∑ n ∈ range K, (majorant u n - majorant u (n + 1)) =
            majorant u 0 - majorant u K := by
          rw [sum_sub_distrib]
          linarith
        rw [← sum_mul, ← mul_sum, ht]
        ring

/-- Uniform rational truncation bound with one positive-index term for each symmetric pair. -/
theorem paired_partial_bound (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {u : ℝ} (hu : 0 ≤ u) (K : ℕ) :
    ‖∑ n ∈ range K, paired χ u (n + 1)‖ ≤ 8 * (N : ℝ) / (1 + u) := by
  have hp (n : ℕ) : paired χ u (n + 1) =
      reciprocal (-u) n * χ (↑(n + 1) : ZMod N) -
        χ (-1) * (reciprocal u n * χ (↑(n + 1) : ZMod N)) := by
    simp only [paired, reciprocal, ← neg_one_mul (↑(n + 1) : ZMod N), map_mul]
    push_cast
    have h₁ : (n : ℂ) + 1 - I * u = (n : ℂ) + 1 + I * -↑u := by ring
    have h₂ : -((n : ℂ) + 1) - I * u = -((n : ℂ) + 1 + I * u) := by ring
    rw [h₁, h₂, div_neg]
    ring
  simp_rw [hp, sum_sub_distrib, ← mul_sum]
  calc
    _ ≤ ‖∑ x ∈ range K, reciprocal (-u) x * χ (↑(x + 1) : ZMod N)‖ +
        ‖χ (-1) * ∑ x ∈ range K, reciprocal u x * χ (↑(x + 1) : ZMod N)‖ :=
      norm_sub_le _ _
    _ ≤ (N : ℝ) * (4 * majorant (-u) 0) + (N : ℝ) * (4 * majorant u 0) := by
      rw [norm_mul, χ.norm_neg_one, one_mul]
      exact add_le_add (reciprocal_partial_bound χ hχ _ _) (reciprocal_partial_bound χ hχ _ _)
    _ = _ := by simp only [majorant, abs_neg, abs_of_nonneg hu, Nat.cast_zero, zero_add]
                ring

private theorem mellin_denominator {x : ℝ} (hx : 0 < x) {s : ℂ}
    (hs₀ : 0 < s.re) (hs₂ : s.re < 2) :
    HasMellin (fun t : ℝ ↦ ((x : ℂ) ^ 2 + (t : ℂ) ^ 2)⁻¹) s
      ((x : ℂ) ^ (s - 2) * (π / (2 * sin (π * (s / 2))))) := by
  let f (t : ℝ) : ℂ := (1 + (t : ℂ) ^ 2)⁻¹
  obtain ⟨hc, hv⟩ := mellin_square hs₀ hs₂
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hfun : (fun t : ℝ ↦ ((x : ℂ) ^ 2 + (t : ℂ) ^ 2)⁻¹) =
      (fun t : ℝ ↦ ((x : ℂ) ^ 2)⁻¹ • f (x⁻¹ * t)) := by
    funext t
    dsimp [f]
    rw [← mul_inv, ofReal_mul, ofReal_inv]
    congr 1
    field_simp
  have hc' : MellinConvergent (fun t : ℝ ↦ f (x⁻¹ * t)) s :=
    (MellinConvergent.comp_mul_left (inv_pos.mpr hx)).mpr hc
  refine ⟨by rw [hfun]; exact hc'.const_smul _, ?_⟩
  rw [hfun, mellin_const_smul, mellin_comp_mul_left _ _ (inv_pos.mpr hx), hv, smul_eq_mul,
    smul_eq_mul, ofReal_inv, inv_cpow_ofReal_nonneg hx.le, ← cpow_neg, neg_neg,
    cpow_sub _ _ hx', cpow_ofNat]
  ring

omit [NeZero N] in
private theorem even_term_mellin (χ : DirichletCharacter ℂ N) (n : ℕ)
    {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    HasMellin (fun u : ℝ ↦ (u / π : ℂ) * evenTerm χ u n) s
      ((2 * cos (π * (s / 2)))⁻¹ *
        (χ (↑(n + 1) : ZMod N) / ((n : ℂ) + 1) ^ (1 - s))) := by
  let x : ℝ := (n : ℝ) + 1
  have hx : 0 < x := by positivity
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  let f (t : ℝ) := ((x : ℂ) ^ 2 + (t : ℂ) ^ 2)⁻¹
  let a := χ (↑(n + 1) : ZMod N) / (π : ℂ)
  have h₀ : 0 < (s + 1).re := by simp only [add_re, one_re]; linarith
  have h₂ : (s + 1).re < 2 := by simp only [add_re, one_re]; linarith
  obtain ⟨hc, hv⟩ := mellin_denominator hx h₀ h₂
  have hf :
      (fun u : ℝ ↦ (u / π : ℂ) * evenTerm χ u n) = (fun u : ℝ ↦ a • (u : ℂ) ^ (1 : ℂ) • f u) := by
    funext u
    simp only [a, f, smul_eq_mul, cpow_one, evenTerm, x, ofReal_add, ofReal_natCast, ofReal_one]
    ring
  refine ⟨?_, ?_⟩
  · rw [hf]
    exact (MellinConvergent.cpow_smul.mpr hc).const_smul a
  rw [hf, mellin_const_smul, mellin_cpow_smul, hv, smul_eq_mul,
    show (π : ℂ) * ((s + 1) / 2) = π * (s / 2) + π / 2 by ring, sin_add_pi_div_two,
    show s + 1 - 2 = -(1 - s) by ring, cpow_neg]
  simp only [a, x, ofReal_add, ofReal_natCast, ofReal_one]
  field_simp

omit [NeZero N] in
private theorem odd_term_mellin (χ : DirichletCharacter ℂ N) (n : ℕ)
    {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    HasMellin (fun u : ℝ ↦ (-I / π) * oddTerm χ u n) s
      ((-I / (2 * sin (π * (s / 2)))) *
        (χ (↑(n + 1) : ZMod N) / ((n : ℂ) + 1) ^ (1 - s))) := by
  let x : ℝ := (n : ℝ) + 1
  have hx : 0 < x := by positivity
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  let f (t : ℝ) := ((x : ℂ) ^ 2 + (t : ℂ) ^ 2)⁻¹
  let a := (-I / π) * (x : ℂ) * χ (↑(n + 1) : ZMod N)
  obtain ⟨hc, hv⟩ := mellin_denominator hx hs₀ (hs₁.trans one_lt_two)
  have hf : (fun u : ℝ ↦ (-I / π) * oddTerm χ u n) = (fun u : ℝ ↦ a • f u) := by
    funext u
    simp only [a, f, smul_eq_mul, evenTerm, oddTerm, x, ofReal_add, ofReal_natCast, ofReal_one]
    ring
  refine ⟨by rw [hf]; exact hc.const_smul _, ?_⟩
  rw [hf, mellin_const_smul, hv, smul_eq_mul]
  have hpower : (x : ℂ) * (x : ℂ) ^ (s - 2) = (((x : ℂ) ^ (1 - s))⁻¹) := by
    rw [← cpow_neg, show -(1 - s) = 1 + (s - 2) by ring, cpow_add _ _ hx', cpow_one]
  calc
    _ = (-I / π) * χ (↑(n + 1) : ZMod N) * ((x : ℂ) * (x : ℂ) ^ (s - 2)) *
        (π / (2 * sin (π * (s / 2)))) := by dsimp [a]; ring
    _ = _ := by
      rw [hpower]
      simp only [x, ofReal_add, ofReal_natCast, ofReal_one]
      field_simp

private theorem rational_majorant {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    IntegrableOn (fun u : ℝ ↦ u ^ (s.re - 1) / (1 + u)) (Ioi 0) := by
  apply (mellin_linear hs₀ hs₁).1.norm.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [smul_eq_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hu, sub_re, one_re, norm_inv,
    ← ofReal_one, ← ofReal_add, norm_real,
    Real.norm_of_nonneg (add_nonneg zero_le_one (mem_Ioi.mp hu).le), div_eq_mul_inv]

private theorem rational_partial_bound (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {u : ℝ} (hu : 0 ≤ u) (K : ℕ) :
    ‖∑ n ∈ range K, (-I / (2 * π)) * paired χ u (n + 1)‖ ≤
      ‖-I / (2 * π)‖ * (8 * (N : ℝ)) / (1 + u) := by
  rw [← mul_sum, norm_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (paired_partial_bound χ hχ hu K) (norm_nonneg _)

private theorem rational_mellin_eq (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {s c : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) (g : ℝ → ℕ → ℂ)
    (hp : ∀ u : ℝ, 0 < u → ∀ n : ℕ, g u n = (-I / (2 * π)) * paired χ u (n + 1))
    (ht : ∀ u : ℝ, 0 < u →
      Tendsto (fun K : ℕ ↦ ∑ n ∈ range K, g u n) atTop (𝓝 (signal χ u)))
    (hg : ∀ n : ℕ, HasMellin (fun u ↦ g u n) s
      (c * (χ (↑(n + 1) : ZMod N) / ((n : ℂ) + 1) ^ (1 - s)))) :
    mellin (signal χ) s = c * ordinaryL χ (1 - s) := by
  let C : ℝ := ‖-I / (2 * π)‖ * (8 * (N : ℝ))
  let f (K : ℕ) (u : ℝ) := (u : ℂ) ^ (s - 1) * ∑ n ∈ range K, g u n
  have hgi n : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * g u n) (Ioi 0) := (hg n).1
  have hf K : IntegrableOn (f K) (Ioi 0) := by
    simpa only [IntegrableOn, f, mul_sum] using integrable_finsetSum (range K) (fun i _ ↦ hgi i)
  have hlim := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Ioi 0)) (F := f)
    (f := fun u ↦ (u : ℂ) ^ (s - 1) * signal χ u)
    (fun u ↦ C * (u ^ (s.re - 1) / (1 + u)))
    (fun K ↦ (hf K).aestronglyMeasurable)
    ((rational_majorant hs₀ hs₁).const_mul C)
    (fun K ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
      dsimp only [f]
      simp only [hp u hu, norm_mul, norm_cpow_eq_rpow_re_of_pos hu, sub_re, one_re]
      exact (mul_le_mul_of_nonneg_left (rational_partial_bound χ hχ hu.le K)
        (Real.rpow_nonneg hu.le _)).trans_eq (by dsimp [C]; ring))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ (ht u hu).const_mul _)
  have hfinite K : (∫ u : ℝ in Ioi 0, f K u) =
      c * ∑ n ∈ range K, χ (↑(n + 1) : ZMod N) / ((n : ℂ) + 1) ^ (1 - s) := by
    simp only [f, mul_sum, integral_finsetSum _ (fun i _ ↦ hgi i)]
    exact sum_congr rfl fun n _ ↦ (hg n).2
  have hor : 0 < (1 - s).re := by simp only [sub_re, one_re]; linarith
  have hout := hlim.congr hfinite
  exact tendsto_nhds_unique hout ((ordinary_dirichlet_limit χ hχ hor).const_mul c)

/-- The Mellin evaluation from the even rational expansion in the common strip. -/
theorem signal_mellin_even_ordinary (χ : DirichletCharacter ℂ N) (hN : 1 < N) (hχ : χ.IsPrimitive)
    (h : χ (-1) = 1) {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    mellin (signal χ) s = (2 * cos (π * (s / 2)))⁻¹ * ordinaryL χ (1 - s) := by
  exact rational_mellin_eq χ (primitive_ne_one hN hχ) hs₀ hs₁
    (fun u n ↦ (u / π : ℂ) * evenTerm χ u n) (fun u _ n ↦ (paired_even χ h u n).symm)
    (fun u hu ↦ by simpa only [← mul_sum] using even_limit χ hN hχ h hu)
    (fun n ↦ even_term_mellin χ n hs₀ hs₁)

/-- The Mellin evaluation from the odd rational expansion in the common strip. -/
theorem signal_mellin_odd_ordinary (χ : DirichletCharacter ℂ N) (hN : 1 < N) (hχ : χ.IsPrimitive)
    (h : χ (-1) = -1) {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    mellin (signal χ) s = (-I / (2 * sin (π * (s / 2)))) * ordinaryL χ (1 - s) := by
  exact rational_mellin_eq χ (primitive_ne_one hN hχ) hs₀ hs₁
    (fun u n ↦ (-I / π) * oddTerm χ u n) (fun u _ n ↦ (paired_odd χ h u n).symm)
    (fun u hu ↦ by simpa only [← mul_sum] using odd_limit χ hN hχ h hu)
    (fun n ↦ odd_term_mellin χ n hs₀ hs₁)

open ThermalCover in
/-- The even functional equation for ordinary partial-sum limits, independent of
the analytic continuation of Dirichlet L-functions. -/
theorem functional_equation_even_ordinary (χ : DirichletCharacter ℂ N) (hN : 1 < N)
    (hχ : χ.IsPrimitive) (h : χ (-1) = 1) {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    residue χ (-1) * (decay N : ℂ)⁻¹ ^ s * Gamma s * ordinaryL χ⁻¹ s =
      (2 * cos (π * (s / 2)))⁻¹ * ordinaryL χ (1 - s) :=
  (signal_mellin_exp_ordinary χ hN hχ hs₀).2.symm.trans
    (signal_mellin_even_ordinary χ hN hχ h hs₀ hs₁)

open ThermalCover in
/-- The odd functional equation for ordinary partial-sum limits, independent of
the analytic continuation of Dirichlet L-functions. -/
theorem functional_equation_odd_ordinary (χ : DirichletCharacter ℂ N) (hN : 1 < N)
    (hχ : χ.IsPrimitive) (h : χ (-1) = -1) {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    residue χ (-1) * (decay N : ℂ)⁻¹ ^ s * Gamma s * ordinaryL χ⁻¹ s =
      (-I / (2 * sin (π * (s / 2)))) * ordinaryL χ (1 - s) :=
  (signal_mellin_exp_ordinary χ hN hχ hs₀).2.symm.trans
    (signal_mellin_odd_ordinary χ hN hχ h hs₀ hs₁)


end

end TDCSG.Continuation.CotangentSpectrum

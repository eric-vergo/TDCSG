/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.CubicItineraryCritical
public import TDCSG.CriticalRadius.RotationCentresSeven
import TDCSG.CriticalRadius.QuarticCosets

/-!
# A sevenfold itinerary admitting no two-translation reblocking
-/

@[expose] public noncomputable section

namespace TDCSG.CriticalRadius.Sturmian.CubicItinerary

open Set Submodule CubicRank

open RotationCentres Scale
open scoped Real

variable {n : ℕ} {s ε : ℝ}

local notation "B" => (1.623576155884372 : ℝ)

/-- A cubic slope strictly between zero and one. -/
def alpha : ℝ := 2 * (Letter.factor 7 .a).re - 1

theorem alpha_spec :
    Irrational alpha ∧ alpha ∈ Ioo 0 1 ∧ (alpha : ℂ) ∈ cyclotomicField 7 := by
  have hq : Letter.factor 7 .a ∈ cyclotomicField 7 :=
    IntermediateField.subset_adjoin _ _ (mem_singleton _)
  unfold alpha
  refine ⟨by simpa using (irrational_two_mul_re_factor (n := 7) (by decide)).sub_intCast 1,
    ?_, ?_⟩
  · have he : (Letter.factor 7 .a).re = Real.cos (2 * π / 7) := by
      rw [Letter.factor, show -(2 * π * Complex.I / (↑(7 : ℕ) : ℂ)) =
        ((-(2 * π / 7) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have h₀ := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 2 * π / 7) (y := π / 3)
      (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have h₁ := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 2 * π / 7)
      le_rfl (by linarith [Real.pi_pos]) (by positivity)
    rw [Real.cos_pi_div_three] at h₀
    rw [Real.cos_zero] at h₁
    rw [he]
    exact ⟨by linarith, by linarith⟩
  · rw [Complex.ofReal_sub, Complex.ofReal_one, ← Complex.add_conj,
      ← Complex.inv_eq_conj (Letter.norm_factor 7 .a)]
    exact sub_mem (add_mem hq (inv_mem hq)) (one_mem _)

/-- Every eligible slope at the origin, above the certified radius. -/
theorem seven : Common 7 B 0 := by
  intro a ha hi hk s hs ε hε
  let δ := min ε ((s - B) / 10)
  have hδ : 0 < δ := lt_min hε (by linarith)
  obtain ⟨C, -, hC, hlt, hsites⟩ := seven_centres
  obtain ⟨k, hk'⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 4 by positivity) hlt
  have h₁ : ‖C ^ k‖ < δ / 4 := by rwa [norm_pow]
  have h₂ : ‖C ^ (k + 1)‖ < ‖C ^ k‖ := by
    rw [norm_pow, norm_pow, pow_succ]
    exact mul_lt_of_lt_one_right (by positivity) hlt
  have hne : C ^ k ≠ C ^ (k + 1) := fun h ↦ h₂.ne (congrArg norm h.symm)
  have hd : dist (C ^ k) (C ^ (k + 1)) < δ / 2 := by
    rw [dist_eq_norm]
    linarith [norm_sub_le (C ^ k) (C ^ (k + 1))]
  let u := Letter.factor 7 .a
  have hu : u ^ 12 ≠ 1 :=
    mt ((isPrimitiveRoot_factor (n := 7) (by decide)).pow_eq_one_iff_dvd 12).mp (by decide)
  have hnorm : ‖1 - u‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one, show ‖u‖ = 1 from Letter.norm_factor _ _]
    norm_num
  have hline := line_of_pair (n := 7) (by decide) (by decide) hu (hsites k) (hsites (k + 1))
    hne (δ := δ) (s := B + δ)
    ((mul_le_mul_of_nonneg_right hnorm dist_nonneg).trans (by linarith)) (by linarith)
  obtain ⟨v, w, hv, hw⟩ := of_line (m := 7) (n := 7) (c := 0) (p := C ^ k) (r := B + δ)
    (s := s) (by decide) (by decide) ha hi (by simpa)
    hδ (by simpa only [Nat.lcm_self, space] using hline) (by
      rw [dist_zero_left]
      linarith [show δ ≤ (s - B) / 10 from min_le_right _ _])
  exact ⟨v, w, hv.trans_le (min_le_left _ _), hw⟩

theorem seven_alpha (hs : B < s) (hε : 0 < ε) :
    ∃ v w, ‖v‖ < ε ∧ Placed 7 7 s 0 v alpha w :=
  seven alpha alpha_spec.1 alpha_spec.2.1 alpha_spec.2.2 s hs ε hε

/-- At a sextic threshold either algebraicity holds, one critical seed
supports every cubic itinerary above onset, or all critical infinite seeds
have stable rank four with no cubic line. -/
theorem trichotomy (hn : 3 ≤ n) (hd : n.totient = 6) :
    IsAlgebraic ℚ (criticalRadius n) ∨
    (∃ p, (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite ∧
      Common n (criticalRadius n) p) ∨
    ∃ δ > 0, ∀ p, (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite →
      let V := space n (criticalRadius n + δ) p δ
      Module.finrank ℚ V = 4 ∧ ¬ Line n V ∧
        ∀ r ∈ Icc (criticalRadius n) (criticalRadius n + δ),
          ∀ ε ∈ Ioc 0 δ, space n r p ε = V := by
  by_cases ht : IsAlgebraic ℚ (criticalRadius n)
  · exact Or.inl ht
  right
  by_cases h : Placement n
  · let q := Letter.factor n .a
    let a := Int.fract (2 * q.re)
    have ha : Irrational a := (irrational_two_mul_re_factor (n := n) (by omega)).sub_intCast _
    have hi : a ∈ Ioo 0 1 :=
      ⟨(Int.fract_nonneg _).lt_of_ne ha.ne_zero.symm, Int.fract_lt_one _⟩
    have hq : q ∈ cyclotomicField n := IntermediateField.subset_adjoin _ _ (mem_singleton _)
    have hk : (a : ℂ) ∈ cyclotomicField n := by
      unfold a
      rw [Int.fract, Complex.ofReal_sub, Complex.ofReal_intCast, ← Complex.add_conj,
        ← Complex.inv_eq_conj (Letter.norm_factor n .a)]
      exact sub_mem (add_mem hq (inv_mem hq)) (intCast_mem _ _)
    exact Or.inl ((algebraic_or_common hn hd ha hi hk
      ((placement_iff hn hd ht ha hi hk).mp h)).resolve_left ht)
  exact Or.inr (stable_space hn hd ht h)

end TDCSG.CriticalRadius.Sturmian.CubicItinerary

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.GoldenBridgeBasic
import TDCSG.Supercritical.DescentAngle

/-!
# Golden deflation inside a closed ball

Once the bridge is available, invariance under legal short steps implies invariance
at every smaller golden scale. Two inward walks, one reversed and translated,
then approximate any interior point.
-/

public section

open Complex Metric
open scoped Real goldenRatio ComplexConjugate

namespace TDCSG.Supercritical.GoldenBridge

variable {R t : ℝ} {P : ℂ → Prop} {x y : ℂ}

theorem radius_lower (hR : 2 * √(4 - √5) ≤ R) : 2.65 ≤ R := by
  have hs : √5 ≤ 2.24 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  nlinarith [Real.sq_sqrt (show 0 ≤ 4 - √5 by linarith), Real.sqrt_nonneg (4 - √5)]

private theorem cos_lower : 0.95 ≤ Real.cos (π / 10) := by
  have hc := Real.cos_two_mul (π / 10)
  rw [show 2 * (π / 10) = π / 5 by ring, Real.cos_pi_div_five] at hc
  have hn := Real.cos_nonneg_of_mem_Icc (x := π / 10)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs : 2.23 ≤ √5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  nlinarith

/-- Approximate the inward direction with a decagonal step of any given length. -/
theorem inward_step (x : ℂ) (ht : 0 ≤ t) :
    ∃ i : ℕ, ‖x + (t : ℂ) * η ^ i‖ ^ 2 ≤ ‖x‖ ^ 2 + t ^ 2 - 1.9 * t * ‖x‖ := by
  obtain ⟨k, hk⟩ := exists_nearest_power_cos (n := 10) (by decide) x (-(t : ℂ))
  have he : exp (-(2 * π * I / 10)) = η ^ 9 := by
    rw [← conj_η, η, ← exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, conj_ofReal, conj_I]
    ring
  rw [Nat.cast_ofNat, he, ← pow_mul, mul_neg, sub_neg_eq_add, mul_comm _ (t : ℂ),
    norm_neg, Complex.norm_of_nonneg ht, Nat.cast_ofNat] at hk
  refine ⟨_, hk.trans ?_⟩
  linarith [mul_le_mul_of_nonneg_left cos_lower (mul_nonneg ht (norm_nonneg x))]

/-- After one enlargement, the long step fits somewhere from every vertex. -/
private theorem all_active (hR : 2 * φ ≤ R) (hx : ‖x‖ ≤ R) : Active 0 R x := by
  have hp := Real.goldenRatio_pos
  obtain ⟨i, hi⟩ := inward_step x (show 0 ≤ 2 * φ by positivity)
  rw [ofReal_mul, ofReal_ofNat] at hi
  refine ⟨mem_closedBall_zero_iff.mpr hx, i, mem_closedBall_zero_iff.mpr ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg x).trans hx)).mp
  rcases le_total ‖x‖ (2 * φ) with h | h
  · nlinarith [norm_nonneg x]
  · nlinarith

/-- A predicate preserved by legal steps of length `t` in all ten directions. -/
@[expose] def StepInvariant (R t : ℝ) (P : ℂ → Prop) : Prop :=
  ∀ (u : ℂ) (j : ℕ), ‖u‖ ≤ R → ‖u + (t : ℂ) * η ^ j‖ ≤ R →
    P u → P (u + (t : ℂ) * η ^ j)

/-- Change units by φ, promote long steps to short steps, then iterate in the larger ball. -/
theorem deflate (h : Transport) (hR : 2 * √(4 - √5) ≤ R)
    (hP : StepInvariant R 2 P) (n : ℕ) : StepInvariant R (2 * φ⁻¹ ^ n) P := by
  induction n generalizing R P with
  | zero => simpa using hP
  | succ n ih =>
    have hp := Real.goldenRatio_pos
    have hp' := ofReal_ne_zero.mpr hp.ne'
    have hr := radius_lower hR
    have hD : 2 * φ ≤ φ * R := by nlinarith
    have hR' : 2 * √(4 - √5) ≤ φ * R := by nlinarith [Real.one_lt_goldenRatio]
    let Q := fun z : ℂ ↦ P (z / φ)
    have scale (z : ℂ) : ‖z / φ‖ ≤ R ↔ ‖z‖ ≤ φ * R := by
      rw [norm_div, Complex.norm_of_nonneg hp.le, div_le_iff₀ hp, mul_comm]
    have hQ : StepInvariant (φ * R) 2 Q := by
      intro u i hu hv hu'
      rw [ofReal_ofNat] at hv ⊢
      refine h hR' (all_active hD hu) (all_active hD hv) rfl ?_ hu'
      intro z j hz hw hz'
      rw [mem_closedBall_zero_iff, ← scale] at hz hw
      have he : (z + 2 * (φ : ℂ) * η ^ j) / φ = z / φ + ((2 : ℝ) : ℂ) * η ^ j := by
        rw [ofReal_ofNat]
        field_simp
      unfold Q
      rw [he] at hw ⊢
      exact hP _ j hz hw hz'
    intro u i hu hv hu'
    have he : (φ : ℂ) * (u + ((2 * φ⁻¹ ^ (n + 1) : ℝ) : ℂ) * η ^ i) =
        φ * u + ((2 * φ⁻¹ ^ n : ℝ) : ℂ) * η ^ i := by
      rw [pow_succ]
      simp only [ofReal_mul, ofReal_ofNat, ofReal_pow, ofReal_inv]
      field_simp
    have lift (z : ℂ) (hz : ‖z‖ ≤ R) : ‖(φ : ℂ) * z‖ ≤ φ * R := by
      rw [norm_mul, Complex.norm_of_nonneg hp.le]
      exact mul_le_mul_of_nonneg_left hz hp.le
    have pull (z : ℂ) : Q (φ * z) ↔ P z := by
      unfold Q
      rw [mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr hp.ne')]
    rw [← pull, he]
    exact ih hR' hQ _ i (lift _ hu) (he ▸ lift _ hv) ((pull _).mpr hu')

/-- Outside the central ball a single step saves at least t² in squared norm. -/
private theorem near_zero (ht : 0 < t) (hP : StepInvariant R t P) (hx : ‖x‖ ≤ R) (hx' : P x) :
    ∃ u : ℂ, ‖u‖ ≤ 2 * t ∧ P u := by
  obtain ⟨n, hn⟩ := exists_nat_gt (‖x‖ ^ 2 / t ^ 2)
  rw [div_lt_iff₀ (sq_pos_of_pos ht)] at hn
  induction n generalizing x with
  | zero => norm_num at hn; exact False.elim ((sq_nonneg _).not_gt hn)
  | succ n ih =>
    rcases le_or_gt ‖x‖ (2 * t) with h | h
    · exact ⟨x, h, hx'⟩
    obtain ⟨i, hi⟩ := inward_step x ht.le
    have hd : ‖x + t * η ^ i‖ ^ 2 ≤ ‖x‖ ^ 2 - t ^ 2 := by nlinarith
    have hl : ‖x + t * η ^ i‖ ≤ R :=
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg x)).mp
        (hd.trans (sub_le_self _ (sq_nonneg _)))).trans hx
    refine ih hl (hP x i hx hl hx') ?_
    rw [Nat.cast_succ] at hn
    linarith

/-- A backward walk from the target remains valid under a sufficiently small translation. -/
private theorem approximate (ht : 0 < t) (hP : StepInvariant R t P) (hx : ‖x‖ ≤ R)
    (hx' : P x) (hy : ‖y‖ + 4 * t ≤ R) : ∃ z : ℂ, P z ∧ dist y z ≤ 4 * t := by
  let Q := fun v : ℂ ↦ ∀ e : ℂ, ‖e‖ ≤ 4 * t → P (v + e) → P (y + e)
  have hQ : StepInvariant ‖y‖ t Q := by
    intro v i hv hw hv' e he hp
    have shift (z : ℂ) (hz : ‖z‖ ≤ ‖y‖) : ‖z + e‖ ≤ R :=
      (norm_add_le _ _).trans ((add_le_add hz he).trans hy)
    have rev : v + t * η ^ i + e + t * η ^ (i + 5) = v + e := by
      rw [pow_add, η_pow_five]
      ring
    apply hv' e he
    have hv'' := shift v hv
    rw [← rev] at hv'' ⊢
    exact hP _ (i + 5) (shift _ hw) hv'' hp
  obtain ⟨u, hu, hu'⟩ := near_zero ht hP hx hx'
  obtain ⟨v, hv, hv'⟩ := near_zero ht hQ le_rfl (fun _ _ ↦ id)
  have he : ‖u - v‖ ≤ 4 * t := (norm_sub_le _ _).trans (by linarith)
  refine ⟨_, hv' (u - v) he (by simpa using hu'), ?_⟩
  rw [dist_eq_norm, show y - (y + (u - v)) = -(u - v) by ring, norm_neg]
  exact he

/-- A predicate preserved by every legal length-two step is dense in the ball
as soon as it holds at one vertex, possibly on the rim. -/
theorem mem_closure_of_short (h : Transport) (hR : 2 * √(4 - √5) ≤ R)
    (hP : ∀ (u : ℂ) (j : ℕ), ‖u‖ ≤ R → ‖u + 2 * η ^ j‖ ≤ R → P u → P (u + 2 * η ^ j))
    (hx : ‖x‖ ≤ R) (hx' : P x) (hy : ‖y‖ < R) : y ∈ closure {u | P u} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < min ε (R - ‖y‖) / 8 from div_pos (lt_min hε (sub_pos.mpr hy)) (by norm_num))
    (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio)
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 8), lt_min_iff] at hn
  have hp := Real.goldenRatio_pos
  have hi : StepInvariant R 2 P := by simpa only [StepInvariant, ofReal_ofNat] using hP
  obtain ⟨z, hz, hz'⟩ := approximate (by positivity) (deflate h hR hi n) hx hx'
    (y := y) (by linarith [hn.2])
  exact ⟨z, hz, hz'.trans_lt (by linarith [hn.1])⟩

end TDCSG.Supercritical.GoldenBridge

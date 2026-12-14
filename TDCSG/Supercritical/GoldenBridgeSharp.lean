/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.GoldenBridge

/-!
# Sharpness of the golden bridge
-/

@[expose] public section

open Complex Metric
open scoped Real goldenRatio ComplexConjugate

namespace TDCSG.Supercritical.GoldenBridge

/-- Two endpoints already active at radius 5/2 can be separated by an invariant
of every long step landing strictly inside the critical circle. -/
def Separation : Prop :=
  ∃ (p q : ℂ) (P : ℂ → Prop), Active 0 (5 / 2) p ∧ Active 0 (5 / 2) q ∧
    q = p + 2 ∧ P p ∧ ¬P q ∧
    ∀ (u : ℂ) (j : ℕ), ‖u + step j‖ < 2 * √(4 - √5) → P u → P (u + step j)

namespace Sharp

noncomputable section

/-- Smaller axial radius. -/
def b : ℝ := 2 * φ - 2

/-- First vertex of the oblique decagon. -/
def c : ℂ := b * (1 + η)

/-- Three decagons about the origin. -/
def trap (u : ℂ) : Prop :=
  ∃ j : ℕ, u = 2 * η ^ j ∨ u = b * η ^ j ∨ u = c * η ^ j

private theorem bounds : 1.61 < φ ∧ φ < 1.62 := by
  rw [Real.goldenRatio]
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h' := Real.sqrt_nonneg 5
  constructor <;> nlinarith

theorem b_pos : 0 < b := by
  unfold b
  linarith [Real.one_lt_goldenRatio]

theorem b_sq : b ^ 2 = 8 - 4 * φ := by
  unfold b
  nlinarith only [Real.goldenRatio_sq]

theorem norm_c_sq : ‖c‖ ^ 2 = 12 - 4 * φ := by
  have h : ‖1 + η‖ ^ 2 = 2 + φ := by
    rw [← normSq_eq_norm_sq, normSq_add, normSq_eq_norm_sq, normSq_eq_norm_sq, norm_η,
      norm_one]
    simp only [one_pow, one_mul, conj_re, re_η]
    ring
  rw [c, norm_mul, mul_pow, h, norm_real, Real.norm_eq_abs, sq_abs, b_sq]
  nlinarith only [Real.goldenRatio_sq]

private theorem real_sum : η + η ^ 9 = (φ : ℂ) := by
  rw [← conj_η, Complex.add_conj, re_η]
  push_cast
  ring

private theorem re_bound (j : ℕ) (h₀ : j % 10 ≠ 0) (h₁ : j % 10 ≠ 1)
    (h₉ : j % 10 ≠ 9) : (η ^ j).re ≤ (φ - 1) / 2 := by
  have hj : j % 10 < 10 := Nat.mod_lt _ (by decide)
  have h₃ : (η ^ 3).re = -(φ - 1) / 2 := by
    have he : η ^ 3 = -conj (η ^ 2) := by
      rw [map_pow, conj_η, ← pow_mul, ← η_pow_mod 18]
      change η ^ 3 = -η ^ 8
      rw [show η ^ 8 = η ^ 3 * η ^ 5 from pow_add η 3 5, η_pow_five]
      ring
    rw [he, neg_re, conj_re, η_sq, Five.re_zeta]
    ring
  have h₄ : (η ^ 4).re = -φ / 2 := by
    rw [show η ^ 4 = (η ^ 2) ^ 2 from pow_mul η 2 2, η_sq, Five.re_zeta_sq]
  rw [← η_pow_mod j]
  generalize j % 10 = k at *
  obtain ⟨hkl, hku⟩ : 2 ≤ k ∧ k ≤ 8 := by omega
  have h₆ : η ^ 6 = -η := by
    rw [show η ^ 6 = η ^ 5 * η from pow_succ _ _, η_pow_five, neg_one_mul]
  have h₇ : η ^ 7 = -η ^ 2 := by
    rw [show η ^ 7 = η ^ 5 * η ^ 2 from pow_add η 5 2, η_pow_five, neg_one_mul]
  have h₈ : η ^ 8 = -η ^ 3 := by
    rw [show η ^ 8 = η ^ 5 * η ^ 3 from pow_add η 5 3, η_pow_five, neg_one_mul]
  interval_cases k <;> simp only [h₆, h₇, h₈, h₃, h₄, η_pow_five, neg_re, one_re, re_η,
    η_sq, Five.re_zeta] <;> linarith [Real.one_lt_goldenRatio]

private theorem re_bound_pair (j : ℕ) (h₀ : j % 10 ≠ 0) (h₉ : j % 10 ≠ 9) :
    (η ^ j).re + (η ^ (j + 1)).re ≤ (2 * φ - 1) / 2 := by
  by_cases h₁ : j % 10 = 1
  · rw [← η_pow_mod j, ← η_pow_mod (j + 1), h₁,
      show (j + 1) % 10 = 2 by omega, pow_one, re_η, η_sq, Five.re_zeta]
    linarith
  have hj := re_bound j h₀ h₁ h₉
  by_cases h : (j + 1) % 10 = 9
  · rw [← η_pow_mod (j + 1), h, ← conj_η, conj_re, re_η]
    linarith
  linarith [re_bound (j + 1) (by omega) (by omega) h]

private theorem projection {u : ℂ} (hu : ‖2 * (φ : ℂ) - u‖ < 2 * √(4 - √5)) :
    ‖u‖ ^ 2 + 12 * φ - 16 < 4 * φ * u.re := by
  have h := pow_lt_pow_left₀ hu (norm_nonneg _) (by decide : 2 ≠ 0)
  have hd : ‖2 * (φ : ℂ)‖ = 2 * φ := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos Real.goldenRatio_pos, Complex.norm_ofNat]
  rw [← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, hd, normSq_eq_norm_sq,
    mul_pow _ (√_), Real.sq_sqrt (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] :
      0 ≤ 4 - √5)] at h
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, show (2 : ℂ).re = 2 from rfl,
    show (2 : ℂ).im = 0 from rfl, conj_re, conj_im] at h
  linarith only [h, Real.goldenRatio_sq, show φ = (1 + √5) / 2 from rfl]

private theorem norm_turn (a : ℂ) (j : ℕ) : ‖a * η ^ j‖ = ‖a‖ := by
  rw [norm_mul, norm_pow, norm_η, one_pow, mul_one]

private theorem project_b (v : ℂ) : 4 * φ * ((b : ℂ) * v).re = 8 * v.re := by
  rw [mul_re, ofReal_re, ofReal_im, b]
  linear_combination 8 * v.re * Real.goldenRatio_sq

private theorem decompose : 2 * (φ : ℂ) = b * (1 + η + η ^ 9) := by
  rw [add_assoc, real_sum]
  have he : 2 * φ = b * (1 + φ) := by
    unfold b
    nlinarith only [Real.goldenRatio_sq]
  exact_mod_cast he

private theorem cancel : η ^ 9 * η = 1 := by rw [← pow_succ, η_pow_ten]

/-- After rotating the attempted step onto the horizontal axis, only the
nearest three of the axial vertices, and the nearest two of the oblique
vertices, can land strictly inside. -/
private theorem switch {u : ℂ} (hu : trap u)
    (hd : ‖2 * (φ : ℂ) - u‖ < 2 * √(4 - √5)) : trap (2 * (φ : ℂ) - u) := by
  have h := projection hd
  obtain ⟨j, rfl | rfl | rfl⟩ := hu
  · rw [norm_turn, Complex.norm_ofNat, mul_re, show (2 : ℂ).re = 2 from rfl,
      show (2 : ℂ).im = 0 from rfl] at h
    rw [← η_pow_mod j]
    by_cases h₀ : j % 10 = 0
    · refine ⟨0, .inr (.inl ?_)⟩
      rw [h₀, b]
      push_cast
      ring
    by_cases h₁ : j % 10 = 1
    · refine ⟨9, .inl ?_⟩
      rw [h₁, pow_one, ← real_sum]
      ring
    by_cases h₉ : j % 10 = 9
    · refine ⟨1, .inl ?_⟩
      rw [h₉, pow_one, ← real_sum]
      ring
    linarith only [h, Real.goldenRatio_sq, bounds.1,
      mul_le_mul_of_nonneg_left (re_bound j h₀ h₁ h₉) Real.goldenRatio_pos.le]
  · rw [norm_turn, norm_real, Real.norm_eq_abs, sq_abs, b_sq, project_b] at h
    rw [← η_pow_mod j]
    by_cases h₀ : j % 10 = 0
    · refine ⟨0, .inl ?_⟩
      rw [h₀, b]
      push_cast
      ring
    by_cases h₁ : j % 10 = 1
    · refine ⟨9, .inr (.inr ?_)⟩
      rw [h₁, pow_one, decompose, c]
      linear_combination -(b : ℂ) * cancel
    by_cases h₉ : j % 10 = 9
    · refine ⟨0, .inr (.inr ?_)⟩
      rw [h₉, decompose, c]
      ring
    linarith only [h, re_bound j h₀ h₁ h₉, bounds.1]
  · have hc : c * η ^ j = b * (η ^ j + η ^ (j + 1)) := by
      rw [c, pow_succ]
      ring
    rw [norm_turn, norm_c_sq, hc, project_b, add_re] at h
    rw [← η_pow_mod j]
    by_cases h₀ : j % 10 = 0
    · refine ⟨9, .inr (.inl ?_)⟩
      rw [h₀, decompose, c]
      ring
    by_cases h₉ : j % 10 = 9
    · refine ⟨1, .inr (.inl ?_)⟩
      rw [h₉, pow_one, decompose, c]
      linear_combination -(b : ℂ) * cancel
    linarith only [h, re_bound_pair j h₀ h₉]

theorem trap_turn {u : ℂ} (hu : trap u) (i : ℕ) : trap (u * η ^ i) := by
  obtain ⟨j, h⟩ := hu
  refine ⟨j + i, ?_⟩
  rw [pow_add, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  exact h.imp (fun e ↦ congrArg (· * η ^ i) e) (Or.imp
    (fun e ↦ congrArg (· * η ^ i) e) (fun e ↦ congrArg (· * η ^ i) e))

theorem trap_neg {u : ℂ} (hu : trap u) : trap (-u) := by
  simpa only [η_pow_five, mul_neg, mul_one] using trap_turn hu 5

theorem trap_step (u : ℂ) (j : ℕ) (hd : ‖u + step j‖ < 2 * √(4 - √5))
    (hu : trap u) : trap (u + step j) := by
  have hj : η ^ (9 * j) * η ^ j = 1 := by
    rw [← pow_add, show 9 * j + j = 10 * j by omega, pow_mul, η_pow_ten, one_pow]
  have e : (2 * (φ : ℂ) - - (u * η ^ (9 * j))) * η ^ j = u + step j := by
    rw [step]
    linear_combination u * hj
  rw [← e, norm_turn] at hd
  rw [← e]
  exact trap_turn (switch (trap_neg (trap_turn hu _)) hd) j

/-- The trap contains at most thirty points. -/
theorem trap_finite : Set.Finite {u | trap u} := by
  have poly (v : ℂ) : Set.Finite (Set.range fun j : Fin 10 ↦ v * η ^ (j : ℕ)) :=
    Set.finite_range _
  apply ((poly 2).union ((poly b).union (poly c))).subset
  rintro u ⟨j, h⟩
  let i : Fin 10 := ⟨j % 10, Nat.mod_lt _ (by decide)⟩
  have hi : η ^ (i : ℕ) = η ^ j := η_pow_mod j
  rw [← hi] at h
  rcases h with h | h | h
  · exact .inl ⟨i, h.symm⟩
  · exact .inr (.inl ⟨i, h.symm⟩)
  · exact .inr (.inr ⟨i, h.symm⟩)

/-- The first point of the neighbouring short edge belongs to the smaller decagon. -/
theorem trapped : trap (-(b : ℂ)) :=
  trap_neg ⟨0, .inr (.inl (by rw [pow_zero, mul_one]))⟩

/-- The other endpoint is closer to the origin than any point of the trap. -/
theorem outside : ¬trap (2 - (b : ℂ)) := by
  have h : ‖2 - (b : ℂ)‖ < 1 := by
    rw [show 2 - (b : ℂ) = ((2 - b : ℝ) : ℂ) by push_cast; rfl, norm_real,
      Real.norm_eq_abs, abs_lt, b]
    constructor <;> linarith [bounds.1, bounds.2]
  rintro ⟨j, h' | h' | h'⟩
  · rw [h', norm_turn, Complex.norm_ofNat] at h
    norm_num at h
  · rw [h', norm_turn, norm_real, Real.norm_eq_abs, abs_of_pos b_pos, b] at h
    linarith [bounds.1]
  · rw [h', norm_turn] at h
    nlinarith only [norm_c_sq, bounds.2, h, norm_nonneg c]

private theorem active_left : Active 0 (5 / 2) (-(b : ℂ)) := by
  refine ⟨?_, 0, ?_⟩
  · rw [mem_closedBall, dist_zero_right, norm_neg, norm_real, Real.norm_eq_abs,
      abs_of_pos b_pos, b]
    linarith [bounds.2]
  · rw [mem_closedBall, dist_zero_right, show -(b : ℂ) + 2 * (φ : ℂ) * η ^ 0 = 2 by
      rw [b]; push_cast; ring, Complex.norm_ofNat]
    norm_num

private theorem active_right : Active 0 (5 / 2) (2 - (b : ℂ)) := by
  refine ⟨?_, 5, ?_⟩
  · rw [mem_closedBall, dist_zero_right,
      show 2 - (b : ℂ) = ((2 - b : ℝ) : ℂ) by push_cast; rfl, norm_real, Real.norm_eq_abs,
      abs_le, b]
    constructor <;> linarith [bounds.1, bounds.2]
  · rw [mem_closedBall, dist_zero_right, η_pow_five,
      show 2 - (b : ℂ) + 2 * (φ : ℂ) * -1 = -(2 * (b : ℂ)) by
        rw [b]; push_cast; ring, norm_neg, norm_mul, Complex.norm_ofNat,
      norm_real, Real.norm_eq_abs, abs_of_pos b_pos, b]
    linarith [bounds.2]

end

end Sharp

open Sharp

/-- The same short edge witnesses failure below the threshold and under
strict tests at the threshold. -/
theorem separation : Separation :=
  ⟨-↑b, 2 - ↑b, trap, active_left, active_right, by ring, trapped, outside, trap_step⟩

/-- The exact bridge threshold in the range where both witness endpoints
already admit a neighbour. -/
theorem bridge_iff {R : ℝ} (hR : 5 / 2 ≤ R) :
    (∀ {z p q : ℂ} {i : ℕ} {P : ℂ → Prop},
      Active z R p → Active z R q → q = p + 2 * η ^ i →
      (∀ (u : ℂ) (j : ℕ), u ∈ closedBall z R → u + step j ∈ closedBall z R →
        P u → P (u + step j)) → P p → P q) ↔ 2 * √(4 - √5) ≤ R := by
  constructor
  · intro h
    by_contra! hr
    obtain ⟨p, q, P, hp, hq, he, hP, hn, hs⟩ := separation
    have mono {u : ℂ} (hu : Active 0 (5 / 2) u) : Active 0 R u := by
      obtain ⟨hu, j, hj⟩ := hu
      exact ⟨closedBall_subset_closedBall hR hu, j, closedBall_subset_closedBall hR hj⟩
    refine hn (h (i := 0) (mono hp) (mono hq) (by simpa using he) ?_ hP)
    intro u j _ hv
    rw [mem_closedBall, dist_zero_right] at hv
    exact hs u j (hv.trans_lt hr)
  · intro hr z p q i P hp hq he h hP
    exact propagate hr hp hq he h hP

/-- A vertex with a long neighbour in the open ball about zero. -/
def openActive (R : ℝ) (p : ℂ) : Prop :=
  p ∈ ball 0 R ∧ ∃ j, p + step j ∈ ball 0 R

/-- A long edge with both endpoints in the open ball about zero. -/
def strictEdge (R : ℝ) (u v : ℂ) : Prop :=
  u ∈ ball 0 R ∧ v ∈ ball 0 R ∧ ∃ j, v = u + step j

/-- Strict bridge failure at the closed threshold, even for unrestricted path length. -/
theorem strict_failure :
    let R := 2 * √(4 - √5)
    ∃ p q : ℂ, openActive R p ∧ openActive R q ∧ q = p + 2 ∧
      ¬Relation.ReflTransGen (strictEdge R) p q := by
  intro R
  obtain ⟨p, q, P, hp, hq, he, hP, hn, h⟩ := separation
  have hr : 5 / 2 < R := by
    unfold R
    apply (sq_lt_sq₀ (by norm_num) (by positivity)).mp
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    rw [mul_pow, Real.sq_sqrt (by nlinarith : 0 ≤ 4 - √5)]
    nlinarith
  have active {u : ℂ} (hu : Active 0 (5 / 2) u) : openActive R u := by
    obtain ⟨hu, j, hj⟩ := hu
    exact ⟨closedBall_subset_ball hr hu, j, closedBall_subset_ball hr hj⟩
  refine ⟨p, q, active hp, active hq, he, fun hpath ↦ hn ?_⟩
  clear hn hq he
  induction hpath with
  | refl => exact hP
  | tail _ hstep ih =>
    obtain ⟨_, hv, j, rfl⟩ := hstep
    rw [mem_ball, dist_zero_right] at hv
    exact h _ j hv ih

end TDCSG.Supercritical.GoldenBridge

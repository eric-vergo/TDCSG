/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.GoldenDeflationSteps

/-!
# Density on the active vertices of the decagonal graph

Surround an isolated vertex by its ten short neighbours. Each is active, and long edges
connect them in a single cycle. This extends any long-edge invariant to the whole ball
for use with golden deflation.
-/

public section

open Complex Metric
open scoped Real goldenRatio

namespace TDCSG.Supercritical.GoldenBridge

variable {R : ℝ} {P : ℂ → Prop} {p q : ℂ}

/-- All isolated vertices lie in a small central disk, uniformly over the allowed radii. -/
theorem norm_lt_of_inactive (hR : 2 * √(4 - √5) ≤ R) (hp : ‖p‖ ≤ R)
    (h : ¬ Active 0 R p) : ‖p‖ < 0.65 := by
  by_contra! hn
  have hr := radius_lower hR
  have hd : 3.23 ≤ 2 * φ ∧ 2 * φ ≤ 3.24 := by
    rw [Real.goldenRatio]
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  obtain ⟨i, hi⟩ := inward_step p (show 0 ≤ 2 * φ by linarith [hd.1])
  rw [ofReal_mul, ofReal_ofNat] at hi
  apply h
  refine ⟨mem_closedBall_zero_iff.mpr hp, i, mem_closedBall_zero_iff.mpr ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp
  rcases le_total ‖p‖ 2 with he | he
  · nlinarith [hd.1, hd.2]
  · nlinarith [hd.1, hd.2]

/-- Advancing three short directions around the centre takes one long step. -/
private theorem cycle_step (p : ℂ) (i : ℕ) :
    p + 2 * η ^ i + step (i + 4) = p + 2 * η ^ (i + 3) := by
  have he : 2 + step 4 = 2 * η ^ 3 := by
    apply mul_left_cancel₀ (ofReal_ne_zero.mpr Real.goldenRatio_pos.ne')
    rw [show (φ : ℂ) * (2 * η ^ 3) = step 3 by unfold step; ring, step_three, step_four]
    apply Complex.ext <;> simp [point]
    · nlinarith [Real.goldenRatio_sq, show (1 + √5) / 2 = φ from rfl]
    · ring
  rw [show step (i + 4) = step 4 * η ^ i by unfold step; rw [pow_add]; ring, pow_add,
    show p + 2 * η ^ i + step 4 * η ^ i = p + (2 + step 4) * η ^ i by ring, he]
  ring

private theorem cycle_mem (hR : 2 * √(4 - √5) ≤ R) (hp : ‖p‖ ≤ R)
    (h : ¬ Active 0 R p) (i : ℕ) : p + 2 * η ^ i ∈ closedBall 0 R := by
  rw [mem_closedBall_zero_iff]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_pow, norm_η, one_pow, mul_one, Complex.norm_ofNat]
  linarith [norm_lt_of_inactive hR hp h, radius_lower hR]

private theorem cycle_active (hR : 2 * √(4 - √5) ≤ R) (hp : ‖p‖ ≤ R)
    (h : ¬ Active 0 R p) (i : ℕ) : Active 0 R (p + 2 * η ^ i) :=
  ⟨cycle_mem hR hp h i, i + 4, (cycle_step p i).symm ▸ cycle_mem hR hp h (i + 3)⟩

private theorem cycle_propagate (hR : 2 * √(4 - √5) ≤ R)
    (hP : ∀ (u : ℂ) (j : ℕ), u ∈ closedBall 0 R → u + step j ∈ closedBall 0 R →
      P u → P (u + step j))
    (hp : ‖p‖ ≤ R) (h : ¬ Active 0 R p) (i : ℕ) (hi : P (p + 2 * η ^ i)) (j : ℕ) :
    P (p + 2 * η ^ j) := by
  have walk (n : ℕ) : P (p + 2 * η ^ (i + 3 * n)) := by
    induction n with
    | zero => simpa using hi
    | succ n ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, ← cycle_step]
      exact hP _ _ (cycle_mem hR hp h _) (by rw [cycle_step]; exact cycle_mem hR hp h _) ih
  have hw := walk (7 * (j + 9 * i))
  rw [show i + 3 * (7 * (j + 9 * i)) = j + 10 * (2 * j + 19 * i) by omega,
    pow_add, pow_mul, η_pow_ten, one_pow, mul_one] at hw
  exact hw

/-- The extension is determined on each isolated vertex by its cycle of neighbours. -/
@[expose] def Extend (R : ℝ) (P : ℂ → Prop) (u : ℂ) : Prop :=
  (Active 0 R u ∧ P u) ∨ (¬ Active 0 R u ∧ ∀ i : ℕ, P (u + 2 * η ^ i))

/-- The extension of a long-edge invariant crosses every legal short edge. -/
theorem extend_short (h : Transport) (hR : 2 * √(4 - √5) ≤ R)
    (hP : ∀ (u : ℂ) (j : ℕ), u ∈ closedBall 0 R → u + step j ∈ closedBall 0 R →
      P u → P (u + step j))
    (u : ℂ) (i : ℕ) (hu : ‖u‖ ≤ R) (hv : ‖u + 2 * η ^ i‖ ≤ R) (hu' : Extend R P u) :
    Extend R P (u + 2 * η ^ i) := by
  rcases hu' with ⟨ha, hp⟩ | ⟨ha, hp⟩
  · by_cases hb : Active 0 R (u + 2 * η ^ i)
    · exact .inl ⟨hb, h hR ha hb rfl hP hp⟩
    · refine .inr ⟨hb, cycle_propagate hR hP hv hb (i + 5) ?_⟩
      simpa [pow_add, η_pow_five] using hp
  · exact .inl ⟨cycle_active hR hu ha i, hp i⟩

/-- Each active vertex belongs to a closed lens with nonempty interior. -/
private theorem active_mem_closure_interior (hR : 2 * √(4 - √5) ≤ R)
    (hq : Active 0 R q) : q ∈ closure (interior {u | Active 0 R u}) := by
  obtain ⟨hq, j, hj⟩ := hq
  let S := closedBall (0 : ℂ) R ∩ closedBall (-step j) R
  have hc : Convex ℝ S := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have hi : (interior S).Nonempty := by
    have hn : ‖step j / 2‖ < R := by
      rw [norm_div, step, norm_mul, norm_mul, norm_pow, norm_η, one_pow,
        Complex.norm_of_nonneg Real.goldenRatio_pos.le, Complex.norm_ofNat]
      linarith [Real.goldenRatio_lt_two, radius_lower hR]
    unfold S
    rw [interior_inter, interior_closedBall', interior_closedBall']
    refine ⟨-(step j / 2), ?_, ?_⟩
    · simpa [mem_ball] using hn
    · rw [mem_ball, dist_eq_norm, show -(step j / 2) - -step j = step j / 2 by ring]
      exact hn
  have hs : S ⊆ {u | Active 0 R u} := by
    rintro u ⟨hu, hu'⟩
    refine ⟨hu, j, ?_⟩
    simpa only [mem_closedBall, dist_eq_norm, sub_zero, sub_neg_eq_add, step] using hu'
  apply closure_mono (interior_mono hs)
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hi]
  exact subset_closure ⟨hq, by
    simpa only [mem_closedBall, dist_eq_norm, sub_zero, sub_neg_eq_add, step] using hj⟩

/-- A long-edge invariant holding at one active vertex is dense among all active vertices.
Both the initial vertex and the target may be on the rim. -/
theorem active_mem_closure (h : Transport) (hR : 2 * √(4 - √5) ≤ R)
    (hP : ∀ (u : ℂ) (j : ℕ), u ∈ closedBall 0 R → u + 2 * (φ : ℂ) * η ^ j ∈ closedBall 0 R →
      P u → P (u + 2 * (φ : ℂ) * η ^ j))
    (hp : Active 0 R p) (hp' : P p) (hq : Active 0 R q) :
    q ∈ closure {u | Active 0 R u ∧ P u} := by
  refine closure_minimal ?_ isClosed_closure (active_mem_closure_interior hR hq)
  intro y hy
  have hy' : ‖y‖ < R := by
    have hy'' := interior_mono (show {u | Active 0 R u} ⊆ closedBall 0 R from fun _ hu ↦ hu.1) hy
    simpa only [interior_closedBall', mem_ball, dist_zero_right] using hy''
  have he := mem_closure_of_short h hR (extend_short h hR hP)
    (mem_closedBall_zero_iff.mp hp.1) (.inl ⟨hp, hp'⟩) hy'
  refine closure_mono ?_ (isOpen_interior.inter_closure ⟨hy, he⟩)
  rintro u ⟨hu, hu'⟩
  have ha : Active 0 R u := interior_subset hu
  exact hu'.resolve_right (fun hn ↦ hn.1 ha)

end TDCSG.Supercritical.GoldenBridge

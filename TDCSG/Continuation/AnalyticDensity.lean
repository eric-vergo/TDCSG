/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.AnalyticApproach
public import TDCSG.CriticalRadius.StrictOrbit
import TDCSG.CriticalRadius.FoldedWalk
import TDCSG.CriticalRadius.MinimalStrict
import TDCSG.Supercritical.Obstructions

/-!
# Fullness forces strict density above the inner necklace

Fullness realizes the small hull translations strictly on the left disk.
Reflection gives the right disk. Each open seed approaches zero, whose strict orbit
approaches every point of the open union.
-/

@[expose] public section

open Metric Set TDCSG.Supercritical TDCSG.CriticalRadius
open scoped Real

namespace TDCSG.Continuation

variable {n : ℕ} {r : ℝ} {x y : ℂ}

theorem strictOrbit_of_strictDomain {g : ℂ → ℂ} (h : x ∈ strictDomain n r g) :
    g x ∈ strictOrbit n r x := by
  obtain ⟨s, hs, w, rfl, hw⟩ := h
  have he : applyWord n s w x = globalWord n w x := by
    simpa using applyWord_segment hw (s := 0) (by simp)
  rw [← he]
  exact ⟨s, hs, applyWord_mem_orbit w (mem_orbit_self _ _ _ _ _)⟩

theorem Full.left_dense (hf : Full n r) (hn : n = 5 ∨ 7 ≤ n) (hr : (Real.cos (π / n))⁻¹ < r)
    (hx : x ∈ ball leftCenter r) : ball leftCenter r ⊆ closure (strictOrbit n r x) := by
  have hr' := zero_lt_one.trans (one_lt_of_inner_lt (by omega) hr)
  intro y hy
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨s, hs, hz, hd⟩ := hull_approx hn hr hx hy ε hε
  exact ⟨_, strictOrbit_of_strictDomain (hf.strict_of_hull hr' (hs x hx hz)), hd⟩

theorem Full.right_dense (hf : Full n r) (hn : n = 5 ∨ 7 ≤ n) (hr : (Real.cos (π / n))⁻¹ < r)
    (hx : x ∈ ball rightCenter r) : ball rightCenter r ⊆ closure (strictOrbit n r x) := by
  have he {z : ℂ} (hz : z ∈ ball rightCenter r) : -z ∈ ball leftCenter r := by
    rw [mem_ball, leftCenter, dist_neg_neg]
    exact mem_ball.mp hz
  intro y hy
  have h := hf.left_dense hn hr (he hx) (he hy)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨z, ⟨s, hs, hz⟩, hd⟩ := Metric.mem_closure_iff.mp h ε hε
  refine ⟨-z, ⟨s, hs, ?_⟩, ?_⟩
  · simpa using FoldedWalk.neg_mem_orbit (by omega) hz
  · simpa only [neg_neg] using (dist_neg_neg (-y) z).trans_lt hd

theorem Full.strict_dense (hf : Full n r) (hn : n = 5 ∨ 7 ≤ n) (hr : (Real.cos (π / n))⁻¹ < r)
    (hx : x ∈ openUnion r) : closure (strictOrbit n r x) = closedUnion r := by
  have hr' := one_lt_of_inner_lt (by omega) hr
  have hl : (0 : ℂ) ∈ ball leftCenter r := by simpa [mem_ball, leftCenter] using hr'
  have ht : (0 : ℂ) ∈ ball rightCenter r := by simpa [mem_ball, rightCenter] using hr'
  have h₀ : (0 : ℂ) ∈ closure (strictOrbit n r x) :=
    hx.elim (fun h ↦ hf.left_dense hn hr h hl) (fun h ↦ hf.right_dense hn hr h ht)
  have hc := strictOrbit_subset_of_mem_closure (by omega : n ≠ 0)
    (fun _ h ↦ (strictOrbit_eq_of_mem h).subset) h₀
  apply Subset.antisymm ((closure_mono (strictOrbit_subset_orbit _ _ _)).trans
    (closure_orbit_subset_closedUnion (openUnion_subset_closedUnion r hx)))
  rw [← closure_openUnion (zero_lt_one.trans hr')]
  exact closure_minimal ((union_subset (hf.left_dense hn hr hl) (hf.right_dense hn hr ht)).trans
    (closure_minimal hc isClosed_closure)) isClosed_closure

/-- Up to and including radius two the left center has singleton strict orbit. -/
theorem Full.two_lt (hf : Full n r) (hn : n = 5 ∨ 7 ≤ n) (hr : (Real.cos (π / n))⁻¹ < r) :
    2 < r := by
  have h₁ := one_lt_of_inner_lt (by omega) hr
  by_contra! h
  have ht : strictOrbit n r leftCenter ⊆ {leftCenter} := by
    refine strictOrbit_subset_of_rotation (by omega) ?_ rfl
    rintro z (hz : z = leftCenter) c (rfl | rfl) hc <;> subst z
    · simp [rotation]
    · have hd : dist leftCenter rightCenter = 2 := by
        rw [dist_comm]
        norm_num [dist_eq_norm, rightCenter, leftCenter, ← two_mul]
      exact absurd (hd ▸ mem_ball.mp hc : 2 < r) h.not_gt
  have hz : (0 : ℂ) ∈ ball leftCenter r := by simpa [mem_ball, leftCenter] using h₁
  have he := closure_minimal ht isClosed_singleton
    (hf.left_dense hn hr (mem_ball_self (by linarith)) hz)
  simp [leftCenter] at he

theorem inner_lt_two (hn : 5 ≤ n) : (Real.cos (π / n))⁻¹ < 2 := by
  have hn' : 5 ≤ (n : ℝ) := by exact_mod_cast hn
  have h : π / n < π / 3 := div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π / (n : ℝ))
    (by linarith [Real.pi_pos] : π / 3 ≤ π) h
  rw [Real.cos_pi_div_three] at hc
  rw [inv_eq_one_div, div_lt_iff₀ (by linarith : 0 < Real.cos (π / n))]
  linarith

/-- A common patch for short strict translations in every rotation direction. -/
theorem Full.small_translations (hf : Full n r) (hn : n = 5 ∨ 7 ≤ n) (hr : 2 < r) :
    ∃ v : ℂ, 0 < ‖v‖ ∧ ‖v‖ < 1 / (8 * (n : ℝ) + 8) ∧
      ∀ k : ℕ, ∀ z ∈ closedBall (0 : ℂ) (1 / 2),
        z ∈ strictDomain n r (fun w ↦ w + Letter.factor n .a ^ k * v) := by
  have ha := (inner_lt_two (n := n) (by omega)).trans hr
  have hp := hull_periods (by omega) ha
  obtain ⟨v, hv, hv₀, hv'⟩ := hp.small hn ha (min (1 / (8 * (n : ℝ) + 8)) (1 / 2))
    (by positivity)
  refine ⟨v, norm_pos_iff.mpr hv₀, (lt_min_iff.mp hv').1, ?_⟩
  intro k z hz
  have hz' : dist z leftCenter ≤ 3 / 2 := by
    have hd := dist_triangle z 0 leftCenter
    rw [dist_zero_left, leftCenter, norm_neg, norm_one] at hd
    unfold leftCenter
    linarith [mem_closedBall.mp hz]
  apply hf.strict_of_hull (by linarith)
  apply hp.forward (by omega) hv k z (mem_ball.mpr (by linarith))
  rw [mem_ball, dist_eq_norm, add_sub_right_comm]
  have ht := norm_add_le (z - leftCenter) (Letter.factor n .a ^ k * v)
  rw [norm_mul, norm_pow, Letter.norm_factor, one_pow, one_mul, ← dist_eq_norm] at ht
  linarith [(lt_min_iff.mp hv').2]

end TDCSG.Continuation

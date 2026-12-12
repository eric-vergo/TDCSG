/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FoldedWalk
public import TDCSG.CriticalRadius.SignedSwitch

/-!
# Folded potentials and average switch drift

A bounded potential on the folded disk approximates a switch weight by the sum of
its values at the switch endpoints. Along a walk the alternating signs turn these
endpoint sums into a telescoping difference. Arbitrarily accurate potentials force
the average weighted displacement to vanish.
-/

@[expose] public section

open Complex Filter Set
open scoped Real Topology

namespace TDCSG.CriticalRadius

/-- A bounded potential on the folded disk approximates the weight of every valid switch
to within `ε` by summing the values at its endpoints. -/
def HasFoldedPotential (n : ℕ) (r ε : ℝ) (weight : ℂ → ℝ) : Prop :=
  ∃ (F : ℂ → ℝ) (B : ℝ), (∀ z, ‖z‖ ≤ r / 2 → |F z| ≤ B) ∧
    ∀ (k : ℕ) z, ‖z‖ ≤ r / 2 → ‖FoldedWalk.zeta n ^ k - z‖ ≤ r / 2 →
      |F z + F (FoldedWalk.zeta n ^ k - z) - weight (FoldedWalk.zeta n ^ k)| ≤ ε

/-- The folded weight that counts only switches with rotation factor `1`. -/
noncomputable def unitWeight (w : ℂ) : ℝ := by
  classical
  exact if w = 1 then 1 else 0

private theorem switch_eq_zeta_mul {n k : ℕ} {d e : ℂ}
    (h : Letter.factor n .a ^ k * d = e) : d = FoldedWalk.zeta n ^ k * e := by
  rw [← h, ← mul_assoc, mul_comm (FoldedWalk.zeta n ^ k),
    FoldedWalk.factor_pow_mul_zeta_pow, one_mul]

private theorem tendsto_average_folded_weight {n : ℕ} {r : ℝ} {weight : ℂ → ℝ}
    (hpotential : ∀ ε > 0, HasFoldedPotential n r ε weight) {p : ℂ} {a c : ℕ → ℂ}
    {k : ℕ → ℕ} (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r) (hswitch : ∀ i, c (i + 1) ≠ c i)
    (hstep : ∀ i, a (i + 1) - a i = FoldedWalk.zeta n ^ k i * (c (i + 1) - c i)) :
    Tendsto (fun m : ℕ ↦
      (∑ i ∈ Finset.range m, (c (i + 1) - c i).re * weight (FoldedWalk.zeta n ^ k i)) /
        (m : ℝ))
      atTop (𝓝 0) := by
  let w (i : ℕ) := FoldedWalk.zeta n ^ k i
  let z (i : ℕ) := -c i * (p - a i) / 2
  have hc (i : ℕ) : c i = -1 ∨ c i = 1 := by
    simpa only [mem_insert_iff, mem_singleton_iff, leftCenter, rightCenter] using hcenter i
  have halt (i : ℕ) : c (i + 1) = -c i := by
    rcases hc (i + 1) with h₁ | h₁ <;> rcases hc i with h₂ | h₂
    · exact (hswitch i (h₁.trans h₂.symm)).elim
    · rw [h₁, h₂]
    · rw [h₁, h₂, neg_neg]
    · exact (hswitch i (h₁.trans h₂.symm)).elim
  have habs (i : ℕ) : |(c i).re| = 1 := by
    rcases hc i with h | h <;> simp [h]
  have hz (i : ℕ) : ‖z i‖ ≤ r / 2 := by
    have hnorm : ‖c i‖ = 1 := by rcases hc i with h | h <;> simp [h]
    simpa only [z, norm_div, norm_mul, norm_neg, hnorm, one_mul, norm_ofNat, ← dist_eq_norm]
      using div_le_div_of_nonneg_right (hactive i) (by norm_num : (0 : ℝ) ≤ 2)
  have hfold (i : ℕ) : z (i + 1) = w i - z i := by
    have hmul : c i * (a (i + 1) - a i) = -2 * w i := by
      rw [hstep i, halt i]
      change c i * (w i * (-c i - c i)) = -2 * w i
      rcases hc i with h | h <;> rw [h] <;> ring
    dsimp only [z]
    rw [halt i]
    linear_combination (-1 / 2 : ℂ) * hmul
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨F, B, hB, happrox⟩ := hpotential (δ / 4) (by positivity)
  -- The sign of the centre turns the sum of endpoint potentials into a difference.
  let U (i : ℕ) := 2 * (c i).re * F (z i)
  let E (i : ℕ) := (c (i + 1) - c i).re * weight (w i) - (U (i + 1) - U i)
  have habs_two : |(2 : ℝ)| = 2 := by norm_num
  have hU (i : ℕ) : |U i| ≤ 2 * B := by
    simpa only [U, abs_mul, habs_two, habs, mul_one] using
      mul_le_mul_of_nonneg_left (hB _ (hz i)) (by norm_num : (0 : ℝ) ≤ 2)
  have hE (i : ℕ) : |E i| ≤ 2 * (δ / 4) := by
    have he := happrox (k i) (z i) (hz i) (by rw [← hfold i]; exact hz _)
    change |F (z i) + F (w i - z i) - weight (w i)| ≤ δ / 4 at he
    rw [← hfold i] at he
    have hre : (c i).re = -(c (i + 1)).re := by rw [halt i, neg_re, neg_neg]
    have herror : E i = (-2 * (c (i + 1)).re) *
        (F (z i) + F (z (i + 1)) - weight (w i)) := by
      dsimp only [E, U]
      rw [sub_re, hre]
      ring
    rw [herror, abs_mul, abs_mul, abs_neg, habs_two, habs, mul_one]
    exact mul_le_mul_of_nonneg_left he (by norm_num)
  have hsum (m : ℕ) : |∑ i ∈ Finset.range m, (c (i + 1) - c i).re * weight (w i)| ≤
      4 * B + (m : ℝ) * (2 * (δ / 4)) := by
    have htel : (∑ i ∈ Finset.range m, (c (i + 1) - c i).re * weight (w i)) =
        (U m - U 0) + ∑ i ∈ Finset.range m, E i := by
      rw [← Finset.sum_range_sub U, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [E, add_sub_cancel]
    rw [htel]
    calc
      _ ≤ |U m - U 0| + |∑ i ∈ Finset.range m, E i| := abs_add_le _ _
      _ ≤ (|U m| + |U 0|) + ∑ i ∈ Finset.range m, |E i| :=
        add_le_add (abs_sub _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (2 * B + 2 * B) + ∑ _i ∈ Finset.range m, 2 * (δ / 4) :=
        add_le_add (add_le_add (hU _) (hU _)) (Finset.sum_le_sum fun i _ ↦ hE i)
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * B / (δ / 2))
  refine ⟨max 1 M, fun m hm ↦ ?_⟩
  have hm₀ : 0 < (m : ℝ) := by
    exact_mod_cast Nat.zero_lt_one.trans_le ((le_max_left 1 M).trans hm)
  have hmM : (M : ℝ) ≤ m := by exact_mod_cast (le_max_right 1 M).trans hm
  have hBsmall : 4 * B < (δ / 2) * (m : ℝ) := by
    rw [mul_comm (δ / 2), ← div_lt_iff₀ (by positivity : 0 < δ / 2)]
    exact hM.trans_le hmM
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hm₀, div_lt_iff₀ hm₀]
  exact (hsum m).trans_lt (by linarith only [hBsmall])

/-- Arbitrarily accurate potentials for the unit weight imply signed switch balance. -/
theorem signedSwitchBalance_of_hasFoldedPotential {n : ℕ} {r : ℝ}
    (hpotential : ∀ ε > 0, HasFoldedPotential n r ε unitWeight) : SignedSwitchBalance n r := by
  intro p a c hinj hcenter hactive hstep
  choose k hk using hstep
  have hstep' (i : ℕ) : a (i + 1) - a i = FoldedWalk.zeta n ^ k i * (c (i + 1) - c i) :=
    switch_eq_zeta_mul (hk i)
  have hswitch (i : ℕ) : c (i + 1) ≠ c i := by
    intro he
    have hd : a (i + 1) = a i := sub_eq_zero.1 (by rw [hstep' i, he, sub_self, mul_zero])
    exact Nat.succ_ne_self i (hinj (Prod.ext hd he))
  have hterm (i : ℕ) : signedSwitch (a (i + 1) - a i) (c (i + 1) - c i) =
      (c (i + 1) - c i).re * unitWeight (FoldedWalk.zeta n ^ k i) := by
    have he : a (i + 1) - a i = c (i + 1) - c i ↔ FoldedWalk.zeta n ^ k i = 1 := by
      rw [hstep' i]
      constructor
      · intro h
        exact mul_right_cancel₀ (sub_ne_zero.mpr (hswitch i)) (h.trans (one_mul _).symm)
      · intro h
        rw [h, one_mul]
    by_cases h : FoldedWalk.zeta n ^ k i = 1 <;> simp [signedSwitch, unitWeight, he, h]
  simpa only [← hterm] using
    tendsto_average_folded_weight hpotential hcenter hactive hswitch hstep'

/-- If every additive observable admits arbitrarily accurate potentials, the radius is at
most the critical radius. -/
theorem le_criticalRadius_of_hasFoldedPotential {n : ℕ} {r : ℝ}
    (hn : (infiniteRadii n).Nonempty)
    (hpotential : ∀ (f : ℂ →+ ℝ), ∀ ε > 0, HasFoldedPotential n r ε f) :
    r ≤ criticalRadius n := by
  by_contra! hr
  obtain ⟨p, a, c, f, _, _, hcenter, hactive, hstep, hswitch, hnot⟩ :=
    exists_switch_walk_with_height_drift_of_criticalRadius_lt hn hr
  choose k hk using hstep
  have hstep' (i : ℕ) : a (i + 1) - a i = FoldedWalk.zeta n ^ k i * (c (i + 1) - c i) :=
    switch_eq_zeta_mul (hk i)
  have hmap (z : ℂ) {x : ℂ} (hx : x ∈ ({leftCenter, rightCenter} : Set ℂ)) :
      f (z * x) = x.re * f z := by
    rcases hx with rfl | hx
    · simp [leftCenter]
    · rw [mem_singleton_iff.1 hx]
      simp [rightCenter]
  have hterm (i : ℕ) : f (a (i + 1) - a i) =
      (c (i + 1) - c i).re * f (FoldedWalk.zeta n ^ k i) := by
    rw [hstep' i, mul_sub, map_sub, hmap _ (hcenter _), hmap _ (hcenter _), sub_re, sub_mul]
  have hsum (m : ℕ) : ∑ i ∈ Finset.range m, f (a (i + 1) - a i) = f (a m - a 0) := by
    simpa only [map_sub] using Finset.sum_range_sub (fun i ↦ f (a i)) m
  have havg := tendsto_average_folded_weight (hpotential f) hcenter hactive hswitch hstep'
  simp_rw [← hterm, hsum] at havg
  exact hnot havg

end TDCSG.CriticalRadius

namespace TDCSG.Seven

open CriticalRadius

/-- Arbitrarily accurate unit-weight potentials at the order-seven candidate give the
matching critical radius. -/
theorem criticalRadius_eq_candidate_of_hasFoldedPotential
    (hpotential : ∀ ε > 0, HasFoldedPotential 7 candidate ε unitWeight) :
    criticalRadius 7 = candidate := by
  exact criticalRadius_eq_candidate_of_signedSwitchBalance
    (signedSwitchBalance_of_hasFoldedPotential hpotential)

end TDCSG.Seven

end

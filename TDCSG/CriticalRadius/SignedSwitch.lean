/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.HeightDrift
public import TDCSG.CriticalRadius.SevenUpper

import TDCSG.CriticalRadius.Algebraicity

/-!
# Balance of signed switches

An edge contributes its signed change of physical centre when that change agrees with the
pulled-back displacement. Vanishing averages for every injective switch walk force vanishing
drift for every additive observable by rotating the walk through the finitely many switch
directions. Above the critical radius, an injective walk with height drift rules out balance.
-/

@[expose] public section

open Complex Filter Set
open scoped Real Topology

namespace TDCSG.CriticalRadius

/-- Count the signed physical switch when it agrees with the pulled-back displacement. -/
noncomputable def signedSwitch (d e : ℂ) : ℝ := by
  classical
  exact if d = e then e.re else 0

/-- Every injective switch walk at radius `r` has vanishing average signed switch count. -/
def SignedSwitchBalance (n : ℕ) (r : ℝ) : Prop :=
  ∀ (p : ℂ) (a c : ℕ → ℂ), Function.Injective (fun i ↦ (a i, c i)) →
    (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) →
    (∀ i, dist p (a i) ≤ r) →
    (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) →
    Tendsto (fun m : ℕ ↦
      (∑ i ∈ Finset.range m, signedSwitch (a (i + 1) - a i) (c (i + 1) - c i)) / (m : ℝ))
      atTop (𝓝 0)

/-- Under signed switch balance, every additive observable has vanishing average
displacement along an injective switch walk. -/
theorem SignedSwitchBalance.tendsto_average_displacement {n : ℕ} {r : ℝ}
    (hbalance : SignedSwitchBalance n r) (hn : n ≠ 0) {p : ℂ} {a c : ℕ → ℂ}
    (hinj : Function.Injective (fun i ↦ (a i, c i)))
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (f : ℂ →+ ℝ) : Tendsto (fun m : ℕ ↦ f (a m - a 0) / (m : ℝ)) atTop (𝓝 0) := by
  classical
  let q := Letter.factor n .a
  let Q := (Finset.range n).image fun k ↦ q ^ k
  let d (i : ℕ) := a (i + 1) - a i
  let e (i : ℕ) := c (i + 1) - c i
  have hq : q ^ n = 1 := exp_rotationAngle_pow_self hn
  have hq₀ : q ≠ 0 := exp_ne_zero _
  have hqnorm : ‖q‖ = 1 := Letter.norm_factor n .a
  have hQ (k : ℕ) : q ^ k ∈ Q := Finset.mem_image.2
    ⟨k % n, Finset.mem_range.2 (Nat.mod_lt _ (Nat.pos_of_ne_zero hn)), (pow_eq_pow_mod k hq).symm⟩
  have hd (i : ℕ) : d i ≠ 0 := by
    intro hi
    obtain ⟨k, hk⟩ := hstep i
    change q ^ k * d i = e i at hk
    have he : e i = 0 := by simpa only [hi, mul_zero] using hk.symm
    exact Nat.succ_ne_self i (hinj (Prod.ext (sub_eq_zero.1 hi) (sub_eq_zero.1 he)))
  have hmap (u : ℂ) {x : ℂ} (hx : x ∈ ({leftCenter, rightCenter} : Set ℂ)) :
      f (u * x) = f u * x.re := by
    rcases hx with rfl | hx
    · simp [leftCenter]
    · rw [mem_singleton_iff.1 hx]
      simp [rightCenter]
  -- The switch equation selects exactly one rotation in the finite sum.
  have hterm (i : ℕ) : f (d i) = ∑ u ∈ Q, f (u⁻¹) * signedSwitch (u * d i) (e i) := by
    obtain ⟨k, hk⟩ := hstep i
    change q ^ k * d i = e i at hk
    rw [Finset.sum_eq_single (q ^ k)]
    · rw [signedSwitch, ite_eq_left hk]
      calc
        f (d i) = f ((q ^ k)⁻¹ * e i) := by
          rw [← hk, inv_mul_cancel_left₀ (pow_ne_zero _ hq₀)]
        _ = f ((q ^ k)⁻¹) * (e i).re := by
          dsimp only [e]
          rw [mul_sub, map_sub, hmap _ (hcenter (i + 1)), hmap _ (hcenter i), sub_re, mul_sub]
    · intro u _ hu
      have hne : u * d i ≠ e i := fun h ↦ hu (mul_right_cancel₀ (hd i) (h.trans hk.symm))
      simp [signedSwitch, hne]
    · exact fun h ↦ (h (hQ k)).elim
  have hrot (u : ℂ) (hu : u ∈ Q) : Tendsto (fun m : ℕ ↦
      (∑ i ∈ Finset.range m, signedSwitch (u * d i) (e i)) / (m : ℝ)) atTop (𝓝 0) := by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
    have hrotinj : Function.Injective (fun i ↦ (q ^ k * a i, c i)) := by
      intro i j hij
      have hc : c i = c j := congrArg Prod.snd hij
      exact hinj (Prod.ext (mul_left_cancel₀ (pow_ne_zero _ hq₀) (congrArg Prod.fst hij)) hc)
    have hrotactive (i : ℕ) : dist (q ^ k * p) (q ^ k * a i) ≤ r := by
      simpa only [dist_eq_norm, ← mul_sub, norm_mul, norm_pow, hqnorm, one_pow, one_mul]
        using hactive i
    have hrotstep (i : ℕ) : ∃ j : ℕ, q ^ j * (q ^ k * a (i + 1) - q ^ k * a i) = e i := by
      obtain ⟨j, hj⟩ := hstep i
      use j + k * (n - 1)
      rw [← mul_sub, pow_add, mul_assoc, ← mul_assoc (q ^ (k * (n - 1))), ← pow_add,
        ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn),
        pow_mul, pow_right_comm _ k n, hq, one_pow, one_mul]
      exact hj
    simpa only [d, e, mul_sub] using
      hbalance (q ^ k * p) (fun i ↦ q ^ k * a i) c hrotinj hcenter hrotactive hrotstep
  have havg (m : ℕ) : f (a m - a 0) / (m : ℝ) =
      ∑ u ∈ Q, f (u⁻¹) * ((∑ i ∈ Finset.range m, signedSwitch (u * d i) (e i)) / (m : ℝ)) := by
    have hdisplacement : f (a m - a 0) = ∑ i ∈ Finset.range m, f (d i) := by
      simpa only [d, map_sub] using (Finset.sum_range_sub (fun i ↦ f (a i)) m).symm
    rw [hdisplacement]
    simp_rw [hterm, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
    rw [Finset.sum_comm]
  simpa only [mul_zero, Finset.sum_const_zero, ← havg] using
    tendsto_finsetSum Q (fun u hu ↦ (hrot u hu).const_mul (f (u⁻¹)))

/-- At every supercritical radius an injective switch walk violates signed switch balance. -/
theorem not_signedSwitchBalance_of_criticalRadius_lt {n : ℕ} {r : ℝ}
    (hn : (infiniteRadii n).Nonempty) (hr : criticalRadius n < r) :
    ¬ SignedSwitchBalance n r := by
  intro hbalance
  obtain ⟨p, a, c, f, _, hinj, hcenter, hactive, hstep, _, hnot⟩ :=
    exists_switch_walk_with_height_drift_of_criticalRadius_lt hn hr
  exact hnot (hbalance.tendsto_average_displacement (order_ne_zero_of_nonempty hn)
    hinj hcenter hactive hstep f)

/-- Signed switch balance gives a lower bound on the critical radius. -/
theorem SignedSwitchBalance.le_criticalRadius {n : ℕ} {r : ℝ}
    (hbalance : SignedSwitchBalance n r) (hn : (infiniteRadii n).Nonempty) :
    r ≤ criticalRadius n := by
  exact le_of_not_gt fun hr ↦ not_signedSwitchBalance_of_criticalRadius_lt hn hr hbalance

/-- Below the critical radius there are no injective switch walks, so balance holds. -/
theorem signedSwitchBalance_of_lt_criticalRadius {n : ℕ} {r : ℝ} (hr : r < criticalRadius n) :
    SignedSwitchBalance n r := by
  intro p a c hinj hcenter hactive hstep
  exfalso
  by_cases hn : (infiniteRadii n).Nonempty
  · have ha : (range a).Infinite := by
      intro hfin
      apply infinite_range_of_injective hinj
      refine (hfin.prod ((finite_singleton rightCenter).insert leftCenter)).subset ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨mem_range_self i, hcenter i⟩
    have hinf := (infinite_GG_iff_exists_infinite_switch_walk (order_ne_zero_of_nonempty hn)).2
      ⟨p, a, c, ha, hcenter, hactive, hstep⟩
    exact (TDCSG.criticalRadius_le hinf).not_gt hr
  · rw [criticalRadius_eq_zero_of_not_nonempty hn] at hr
    exact hr.not_ge (dist_nonneg.trans (hactive 0))

/-- The critical radius is the supremum of the radii with signed switch balance. -/
theorem criticalRadius_eq_sSup_signedSwitchBalance {n : ℕ} (hn : (infiniteRadii n).Nonempty) :
    criticalRadius n = sSup {r | SignedSwitchBalance n r} := by
  let S := {r | SignedSwitchBalance n r}
  have hupper : ∀ r ∈ S, r ≤ criticalRadius n := fun _ h ↦ h.le_criticalRadius hn
  have hsub : Iio (criticalRadius n) ⊆ S := fun _ hr ↦ signedSwitchBalance_of_lt_criticalRadius hr
  apply le_antisymm
  · calc
      criticalRadius n = sSup (Iio (criticalRadius n)) := csSup_Iio.symm
      _ ≤ sSup S := csSup_le_csSup ⟨_, hupper⟩ nonempty_Iio hsub
  · exact csSup_le (nonempty_Iio.mono hsub) hupper

end TDCSG.CriticalRadius

namespace TDCSG.Seven

open CriticalRadius

/-- Balance of signed switches at the order-seven candidate gives the critical radius. -/
theorem criticalRadius_eq_candidate_of_signedSwitchBalance
    (hbalance : SignedSwitchBalance 7 candidate) : criticalRadius 7 = candidate := by
  exact criticalRadius_le_candidate.antisymm (hbalance.le_criticalRadius ⟨_, infinite_GG_candidate⟩)

end TDCSG.Seven

end

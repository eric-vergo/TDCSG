/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PlaneFold
public import TDCSG.Walls.PlanePair
import TDCSG.Walls.PenrosePeriods

/-!
# Limits of motion and recovery for the two plane encodings

Every nonzero translation changes the selected residual somewhere, taking
the one-site image to a different orbit there. For the two-site encoding
even pairs coming from distinct vertices can be arbitrarily close.
-/

@[expose] public section

open Metric TDCSG.CriticalRadius

namespace TDCSG.Five.Label

/-- No nonzero translation can be realized on the whole selected plane,
even if each point may use a different word. -/
theorem PlaneChartData.exists_fold_notMem_orbit_add {s ρ r : ℝ} {n : ℕ} {η : ℂ → ℂ}
    (h : PlaneChartData s ρ n η) (hs : s ≤ r) (k : ℕ) {t : ℂ} (ht : t ≠ 0) :
    ∃ x, planeFold k n η (x + t) ∉ orbit 5 5 r r (planeFold k n η x) := by
  have hzero (x : ℂ) : x ∈ penroseSide k ↔ planeResidual k x = 0 := by
    refine ⟨planeResidual_eq_zero, fun hx ↦ ?_⟩
    rw [planeResidual, sub_eq_zero] at hx
    exact hx.symm ▸ planeAddress_mem k x
  by_contra! he
  apply ht
  refine penroseSide_aperiodic k t fun x ↦ ?_
  rw [hzero, hzero, (h.fold_mem_orbit_iff hs k x (x + t)).mp (he x)]

/-- At vertices both sites coincide with the mean. No positive tolerance
separates all pairs with distinct vertex addresses, at any fixed depth. -/
theorem exists_dist_planePairFold_lt (k n : ℕ) (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ penroseSide k, ∃ q ∈ penroseSide k, p ≠ q ∧
      dist (planePairFold k n σ p) (planePairFold k n σ q) < ε := by
  let := (penroseSide_infinite k).to_subtype
  let e := Infinite.natEmbedding (penroseSide k)
  let f (i : ℕ) := starCloud n (e i)
  have hf (i : ℕ) : f i ∈ closedBall (-Cyc.embed pointE) (3 * ‖chordScale n‖) := by
    rw [mem_closedBall, dist_eq_norm, show f i = starCloud n (e i) from rfl,
      starCloud, add_sub_cancel_left, norm_mul, mul_comm 3]
    exact mul_le_mul_of_nonneg_left (starInternal_mem (e i).2).2 (norm_nonneg _)
  obtain ⟨_, _, a, ha, hlim⟩ := (isCompact_closedBall ..).tendsto_subseq hf
  obtain ⟨i, hi⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
  have hne : (e (a i) : ℂ) ≠ e (a (i + 1)) :=
    fun he ↦ (ha (Nat.lt_succ_self i)).ne (e.injective (Subtype.ext he))
  refine ⟨_, (e (a i)).2, _, (e (a (i + 1))).2, hne, ?_⟩
  have hp := (e (a i)).2
  have hq := (e (a (i + 1))).2
  simpa [planePairFold, planePair, planeAddress_eq_self hp, planeAddress_eq_self hq,
    planeResidual_eq_zero hp, planeResidual_eq_zero hq, Prod.dist_eq, f] using
    hi i le_rfl (i + 1) (Nat.le_succ i)

end TDCSG.Five.Label

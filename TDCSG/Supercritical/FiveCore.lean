/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Necklace
public import TDCSG.CriticalRadius.FrameBall
import TDCSG.Family.FiveFrameReturn

/-!
# A dense core at the fivefold necklace radius

The negative endpoint of the critical chord has independent small frame shifts, and
the closure of its critical orbit contains zero. At the necklace radius the resulting
open tube contains the closed half-unit ball. All seeds in this ball therefore share
a single strict orbit closure.
-/

public section

open Metric Set TDCSG.Family TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Cyc
open scoped Real goldenRatio

namespace TDCSG.Supercritical

/-- The fivefold radius increment is strictly greater than half a unit. -/
theorem half_lt_necklaceRadius_sub_criticalRadius :
    1 / 2 < necklaceRadius 5 - criticalRadius 5 := by
  rw [necklaceRadius_five, criticalRadius_five, Real.goldenRatio]
  have hs : √5 < 56 / 25 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlo : 53 / 40 < √(4 - √5) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hhi : √(3 + (1 + √5) / 2) < 43 / 20 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  linarith

/-- Every seed in the closed half-unit ball can approximate the full ball using
only strictly interior moves at the fivefold necklace radius. -/
theorem five_core_strict_density {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    closedBall (0 : ℂ) (1 / 2) ⊆ closure (strictOrbit 5 (necklaceRadius 5) z) := by
  have h₀ : (0 : ℂ) ∈ closure (orbit 5 5 (criticalRadius 5) (criticalRadius 5)
      (-embed pointE)) := by
    apply closure_mono (frameEndpoints_subset_orbit (α := 1) (by decide : 5 ≠ 0))
    apply five_chord_subset_closure_frameEndpoints (.inl rfl)
    exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩
  have hbase : ∀ t > criticalRadius 5, HasSmallFrameBasis 5 t (-embed pointE) :=
    fun _ ht ↦ five_neg_pointE_hasSmallFrameBasis.mono ht.le
  have hmem : ∀ t > criticalRadius 5, (0 : ℂ) ∈ closure (orbit 5 5 t t (-embed pointE)) :=
    fun _ ht ↦ closure_mono (orbit_mono 5 5 ht.le ht.le _) h₀
  have hd := half_lt_necklaceRadius_sub_criticalRadius
  have hx : z ∈ ball (0 : ℂ) (necklaceRadius 5 - criticalRadius 5) := by
    rw [mem_ball, dist_zero_right]
    exact hz.trans_lt hd
  rw [closure_strictOrbit_eq_of_forall_gt_hasSmallFrameBasis (by decide) hbase hmem hx]
  exact (closedBall_subset_closedBall hd.le).trans
    (closedBall_subset_closure_strictOrbit_of_forall_gt_hasSmallFrameBasis
      (by decide) hbase hmem criticalRadius_five_lt_necklaceRadius)

/-- The closed half-unit ball is dense from each of its seeds at the necklace radius. -/
theorem five_core_density {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    closedBall (0 : ℂ) (1 / 2) ⊆ closure (orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) z) :=
  (five_core_strict_density hz).trans (closure_mono (strictOrbit_subset_orbit _ _ _))

end TDCSG.Supercritical

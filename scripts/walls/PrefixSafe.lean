/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Checks for safe fivefold site selection -/

open Set Metric Real TDCSG TDCSG.CriticalRadius TDCSG.ThinWall
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity
open Clearance

namespace PrefixSafeChecks

local notation "R" => criticalRadius 5
local notation "r₀" => criticalRadius 5 + 1

private theorem above : R < r₀ := lt_add_one _

private theorem infinite_zero : (orbit 5 5 r₀ r₀ 0).Infinite :=
  Supercritical.five_critical_coexistence.1.mono (orbit_mono 5 5 above.le above.le 0)

private theorem thin_zero : IsNowhereDense ({0} : Set ℂ) :=
  isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton _)

/-- Excluding the seed itself still permits an anchor for every requested dimension. -/
theorem punctured (k : ℕ) (hk : 2 ≤ k) :
    ∃ a ∈ orbit 5 5 r₀ r₀ 0 ∩ ball 0 1, a ≠ 0 ∧
      Fits (component 5 r₀ {0} a ∩ ball 0 1) (2 * k) k ∧
      ∀ m, Fits (component 5 r₀ {0} a ∩ ball 0 1) m k → 2 * k ≤ m := by
  obtain ⟨a, ha, hd, hb⟩ :=
    bank_any above one_pos (show 0 < 2 * k by omega) infinite_zero thin_zero
  exact ⟨a, ha, hd, hb.fits (by omega) le_rfl, fun _ h ↦ h.width hk⟩

private theorem angle_pos : 0 < sin (π / 8) :=
  sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])

/-- The punctured zero orbit has a four-bit qubit at half the angular limit. -/
theorem punctured_qubit :
    ∃ a ∈ orbit 5 5 r₀ r₀ 0 ∩ ball 0 1, a ≠ 0 ∧
      FitsWith (component 5 r₀ {0} a ∩ ball 0 1) 4 2 (sin (π / 8) / 2) := by
  apply clearance above one_pos le_rfl (half_pos angle_pos) _ infinite_zero thin_zero
  norm_num [half_lt_self angle_pos]

/-- Changing anchor and width cannot attain the angular endpoint. -/
theorem endpoint :
    ¬ ∃ a ∈ orbit 5 5 r₀ r₀ 0 ∩ ball 0 1, a ∉ ({0} : Set ℂ) ∧
      ∃ m, FitsWith (component 5 r₀ {0} a ∩ ball 0 1) m 2 (sin (π / 8)) := by
  rw [clearance_iff above one_pos (by simp) le_rfl angle_pos infinite_zero thin_zero]
  norm_num

/-- At radius four a two-letter return misses the censor at both ends but hits it midway. -/
theorem intermediate_hit :
    ∃ D : Set ℂ, IsNowhereDense D ∧ (0 : ℂ) ∉ D ∧
      applyWord 5 4 [.aInv, .a] 0 ∉ D ∧ ¬ Safe 5 4 D 0 [.aInv, .a] := by
  let z := Letter.aInv.perm 5 4 0
  have hz : z ≠ 0 := by
    have hm : (0 : ℂ) ∈ closedBall Letter.aInv.center 4 := by
      norm_num [Letter.center, leftCenter, mem_closedBall, dist_eq_norm]
    unfold z
    rw [Letter.perm_apply_of_mem hm]
    have hn : Letter.aInv.factor 5 ≠ 1 :=
      (Complex.isPrimitiveRoot_exp 5 (by decide)).ne_one (by decide)
    simpa [Letter.glob, Letter.center, leftCenter, neg_add_eq_sub] using sub_ne_zero.mpr hn
  have hret : applyWord 5 4 [.aInv, .a] 0 = 0 := by simp [applyWord, Letter.perm]
  refine ⟨{z}, isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton _), hz.symm,
    by rw [hret]; exact hz.symm, fun h ↦ ?_⟩
  exact h [.aInv] ⟨[.a], rfl⟩ rfl

end PrefixSafeChecks

#print axioms TDCSG.ThinWall.protect
#print axioms TDCSG.ThinWall.Protected.anchor
#print axioms TDCSG.ThinWall.bank_words
#print axioms TDCSG.ThinWall.bank_any
#print axioms TDCSG.ThinWall.clearance_words
#print axioms TDCSG.ThinWall.clearance
#print axioms TDCSG.ThinWall.clearance_iff
#print axioms PrefixSafeChecks.punctured
#print axioms PrefixSafeChecks.punctured_qubit
#print axioms PrefixSafeChecks.endpoint
#print axioms PrefixSafeChecks.intermediate_hit

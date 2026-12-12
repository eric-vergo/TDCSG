/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.RestrictedCosets

import TDCSG.CriticalRadius.ChordCopy

/-!
# Scaled copies of dense coset walks

A scaled copy of a disk generator and its conjugate by negation transport an infinite
restricted orbit to the target radius. The intermediate points of the two simulating
words lie in finitely many global rotation images of the scaled restriction set.
-/

@[expose] public section

open Equiv Metric Set

namespace TDCSG.CriticalRadius

/-- A scaled copy of the right disk generator transports a dense coset walk to the
target radius. Any nonzero complex scale is allowed. -/
theorem HasDenseCosetWalk.of_scaled_right {n : ℕ} {r R : ℝ} {C : ℂ} {g : Perm ℂ}
    (h : HasDenseCosetWalk n R) (hC : C ≠ 0) (hg : g ∈ GG n n r r)
    (himpl : ∀ z ∈ rightDisk R, g (C * z) = C * permB n R z) : HasDenseCosetWalk n r := by
  have hn := h.order_ne_zero
  obtain ⟨K, p, hK, hp⟩ := hasDenseCosetWalk_iff_exists_infinite_restrictedOrbit.1 h
  obtain ⟨f, hf, hleft⟩ := exists_scaled_left_of_scaled_right hg himpl
  obtain ⟨wA, hwA⟩ := exists_applyWord_eq hf
  obtain ⟨wB, hwB⟩ := exists_applyWord_eq hg
  let S := (C * ·) '' K
  let d := n * (wA.length + wB.length)
  have hS : CoveredByDenseCosets S := by
    simpa only [S, zero_add] using hK.affine_image 0 hC
  refine hasDenseCosetWalk_iff_exists_infinite_restrictedOrbit.2
    ⟨rotationImages n S d, C * p, hS.rotationImages n d,
      (hp.image (mul_right_injective₀ hC).injOn).mono ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change RestrictedReach n R K p x at hx
  change RestrictedReach n r (rotationImages n S d) (C * p) (C * x)
  induction hx with
  | self hpK =>
    exact .self (rotationImages_mono n S (Nat.zero_le d) (mem_image_of_mem _ hpK))
  | @step x c hx hc hxc _ ih =>
    have hbase : C * x ∈ rotationImages n S 0 := mem_image_of_mem _ hx.mem
    rcases hc with rfl | rfl
    · have hbound : 0 + n * wA.length ≤ d := by
        simpa only [zero_add, d] using Nat.mul_le_mul_left n (Nat.le_add_right _ _)
      have hy := restrictedReach_applyWord hn hbound ih hbase
      rwa [hwA, hleft _ hxc, permA, diskPerm_apply, diskRotation_of_mem hxc] at hy
    · have hbound : 0 + n * wB.length ≤ d := by
        simpa only [zero_add, d] using Nat.mul_le_mul_left n (Nat.le_add_left _ _)
      have hy := restrictedReach_applyWord hn hbound ih hbase
      rwa [hwB, himpl _ hxc, permB, diskPerm_apply, diskRotation_of_mem hxc] at hy

end TDCSG.CriticalRadius

end

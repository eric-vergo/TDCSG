/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ErasureBound
import TDCSG.Walls.ErasureCodeSyndrome

/-!
# Exact binary dimensions for even register counts

For `n + 2` registers, with `n` positive and even, the maximum logical
dimension is `2 ^ n` for a block pair and `2 ^ n - 1` otherwise. When both
sites can be chosen in the closed union, the dimension drops by exactly
one at the necklace radius.
-/

@[expose] public section

open Set TDCSG.Supercritical

namespace TDCSG.Five

/-- Dimensions admitting orthonormal logical columns with correction at
every known single erasure and all collective disk words on the survivors.
There are `n + 2` physical registers. -/
def erasureDimensions (n : ℕ) (r : ℝ) (A B : ℂ) : Set ℕ :=
  {K | ∃ V : Fin K → (Fin (n + 2) → Bool) → ℂ, ErasureIsometry V ∧ ErasureKL r A B V}

/-- The dimensions obtainable by choosing any two distinct points of
the closed disk union as the common binary alphabet. -/
def diskErasureDimensions (n : ℕ) (r : ℝ) : Set ℕ :=
  {K | ∃ A ∈ closedUnion r, ∃ B ∈ closedUnion r, A ≠ B ∧ K ∈ erasureDimensions n r A B}

variable {r : ℝ} {A B : ℂ} {n K : ℕ}

/-- Deleting logical columns preserves both the isometry and every
conditional overlap equation. -/
theorem mem_erasureDimensions_of_le {J : ℕ} (h : K ∈ erasureDimensions n r A B)
    (hJK : J ≤ K) : J ∈ erasureDimensions n r A B := by
  obtain ⟨V, hv, hkl⟩ := h
  let e : Fin J → Fin K := Fin.castLE hJK
  have hi : Function.Injective e := fun i j hij ↦ Fin.ext (congrArg (fun a : Fin K ↦ a.val) hij)
  refine ⟨fun k ↦ V (e k), fun k l ↦ ?_, fun i b b' g g' ↦ ?_⟩
  · simpa only [hi.eq_iff] using hv (e k) (e l)
  · obtain ⟨c, hc⟩ := hkl i b b' g g'
    refine ⟨c, fun k l ↦ ?_⟩
    simpa only [erasureOverlap, erasureSlice, hi.eq_iff] using hc (e k) (e l)

/-- An arbitrary fixed alphabet attains the ordinary erasure bound
precisely when its translates are equal or disjoint. -/
theorem mem_erasureDimensions_iff (hn : 0 < n) (he : Even (n + 2)) (hAB : A ≠ B) :
    K ∈ erasureDimensions n r A B ↔ K ≤ 2 ^ n ∧ (ErasureSingleton r A B → K < 2 ^ n) := by
  constructor
  · rintro ⟨V, hv, h⟩
    have hu := h.two_mul_le hAB hv (Nat.succ_pos _)
    rw [pow_succ] at hu
    refine ⟨by omega, fun hs ↦ ?_⟩
    have ht := h.two_mul_lt_of_singleton hAB hv (by omega) hs
    rw [pow_succ] at ht
    omega
  · rintro ⟨hk, hd⟩
    by_cases hs : ErasureSingleton r A B
    · obtain ⟨hv, hkl⟩ := erasureComplementCode_correct he hAB
      exact mem_erasureDimensions_of_le ⟨_, hv, hkl.erasureKL r⟩ (Nat.le_sub_one_of_lt (hd hs))
    · exact mem_erasureDimensions_of_le ⟨_, erasureFullCode_correct he hAB hs⟩ hk

/-- With free placement in the closed disks, the exact dimension threshold
for even register counts occurs at the necklace radius, inclusive. -/
theorem mem_diskErasureDimensions_iff (hr : 0 ≤ r) (hn : 0 < n) (he : Even (n + 2)) :
    K ∈ diskErasureDimensions n r ↔
      K ≤ if r < necklaceRadius 5 then 2 ^ n else 2 ^ n - 1 := by
  constructor
  · rintro ⟨A, hA, B, hB, hAB, hv⟩
    obtain ⟨hu, hd⟩ := (mem_erasureDimensions_iff hn he hAB).mp hv
    split_ifs with h
    · exact hu
    · exact Nat.le_sub_one_of_lt (hd (erasureSingleton_of_necklaceRadius_le
        (le_of_not_gt h) hA hB hAB))
  · split_ifs with h
    · intro hK
      obtain ⟨A, hA, B, hB, hAB, hs⟩ := (exists_not_erasureSingleton_iff hr).mpr h
      exact ⟨A, hA, B, hB, hAB, (mem_erasureDimensions_iff hn he hAB).mpr
        ⟨hK, fun he' ↦ (hs he').elim⟩⟩
    · intro hK
      have hAB : leftCenter ≠ rightCenter := by norm_num [leftCenter, rightCenter]
      refine ⟨leftCenter, .inl (Metric.mem_closedBall_self hr),
        rightCenter, .inr (Metric.mem_closedBall_self hr), hAB,
        (mem_erasureDimensions_iff hn he hAB).mpr ?_⟩
      have : 0 < 2 ^ n := by positivity
      exact ⟨by omega, fun _ ↦ by omega⟩

/-- The upper bound is attained by explicit binary columns. -/
theorem isGreatest_diskErasureDimensions (hr : 0 ≤ r) (hn : 0 < n) (he : Even (n + 2)) :
    IsGreatest (diskErasureDimensions n r)
      (if r < necklaceRadius 5 then 2 ^ n else 2 ^ n - 1) :=
  ⟨(mem_diskErasureDimensions_iff hr hn he).mpr le_rfl,
    fun _ h ↦ (mem_diskErasureDimensions_iff hr hn he).mp h⟩

/-- Four registers encode four logical states below the necklace radius
and three at or above it. -/
theorem isGreatest_four_registers (hr : 0 ≤ r) :
    IsGreatest (diskErasureDimensions 2 r) (if r < necklaceRadius 5 then 4 else 3) :=
  isGreatest_diskErasureDimensions hr (by decide) (by decide)

/-- Six registers encode sixteen logical states below the necklace radius
and fifteen at or above it. -/
theorem isGreatest_six_registers (hr : 0 ≤ r) :
    IsGreatest (diskErasureDimensions 4 r) (if r < necklaceRadius 5 then 16 else 15) :=
  isGreatest_diskErasureDimensions hr (by decide) (by decide)

end TDCSG.Five

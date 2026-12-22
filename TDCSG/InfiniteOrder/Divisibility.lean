/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude
-/
module

public import TDCSG.InfiniteOrder.Eight
public import TDCSG.InfiniteOrder.Five
public import TDCSG.InfiniteOrder.Large
public import TDCSG.InfiniteOrder.Ten
public import TDCSG.InfiniteOrder.Twelve
import TDCSG.Finiteness

/-!
# Passing to multiples of the order, and the orders with elements of infinite order

A turn by `2π / n` is the `k`-th power of a turn by `2π / (kn)`, so the group for the orders
`n₁, n₂` is contained in the group for any nonzero multiples of them, at the same radii.

## Main statements

* `TDCSG.GG_le_GG_mul`: `GG n₁ n₂ r₁ r₂ ≤ GG (k * n₁) (l * n₂) r₁ r₂` for `k, l ≠ 0`.
* `TDCSG.InfiniteOrder.exists_radius_of_gcd`: for large radii `GG n₁ n₂ r r` has an element of
  infinite order when `n₁, n₂ ≠ 0` and `gcd n₁ n₂ ∉ {1, 2, 3, 4, 6}`.
* `TDCSG.InfiniteOrder.exists_radius_iff`: for large radii `GG n n r r` has an element of infinite
  order exactly when `n ∉ {0, 1, 2, 3, 4, 6}`.
-/

@[expose] public section

open Complex
open scoped goldenRatio Real

namespace TDCSG

/-- A disk rotation by `-2π / n` is the `k`-th power of the one by `-2π / (kn)`. -/
theorem diskPerm_mul_pow {k : ℕ} (hk : k ≠ 0) (n : ℕ) (c : ℂ) (r : ℝ) :
    diskPerm (k * n) c r ^ k = diskPerm n c r := by
  ext1 z
  rw [← Equiv.Perm.iterate_eq_pow]
  change (diskRotation (k * n) c r)^[k] z = diskRotation n c r z
  by_cases hz : z ∈ Metric.closedBall c r
  · rw [iterate_diskRotation_of_mem hz, iterate_rotation, diskRotation_of_mem hz, rotation,
      ← exp_nat_mul]
    have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
    congr 3
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · push_cast
      field_simp
  · rw [iterate_diskRotation_of_notMem hz, diskRotation_of_notMem hz]

/-- Passing to nonzero multiples of the orders enlarges the group. -/
theorem GG_le_GG_mul {k l : ℕ} (hk : k ≠ 0) (hl : l ≠ 0) (n₁ n₂ : ℕ) (r₁ r₂ : ℝ) :
    GG n₁ n₂ r₁ r₂ ≤ GG (k * n₁) (l * n₂) r₁ r₂ := by
  rw [GG_eq_closure n₁, Subgroup.closure_le]
  rintro _ (rfl | rfl)
  · rw [permA, ← diskPerm_mul_pow hk]
    exact pow_mem (permA_mem_GG _ _ _ _) k
  · rw [permB, ← diskPerm_mul_pow hl]
    exact pow_mem (permB_mem_GG _ _ _ _) l

/-- If `m` divides `n ≠ 0`, then `GG m m r r ≤ GG n n r r`. -/
theorem GG_le_GG_of_dvd {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) (r : ℝ) : GG m m r r ≤ GG n n r r := by
  obtain ⟨k, rfl⟩ := h
  have hk : k ≠ 0 := right_ne_zero_of_mul hn
  rw [mul_comm]
  exact GG_le_GG_mul hk hk m m r r

/-- If `d` divides `n₁, n₂ ≠ 0`, then `GG d d r r ≤ GG n₁ n₂ r r`. -/
theorem GG_le_GG_of_dvd_of_dvd {d n₁ n₂ : ℕ} (h₁ : d ∣ n₁) (h₂ : d ∣ n₂) (hn₁ : n₁ ≠ 0)
    (hn₂ : n₂ ≠ 0) (r : ℝ) : GG d d r r ≤ GG n₁ n₂ r r := by
  obtain ⟨k, rfl⟩ := h₁
  obtain ⟨l, rfl⟩ := h₂
  rw [mul_comm d k, mul_comm d l]
  exact GG_le_GG_mul (right_ne_zero_of_mul hn₁) (right_ne_zero_of_mul hn₂) d d r r

namespace InfiniteOrder

/-- Elements of infinite order persist to nonzero multiples of the order. -/
theorem exists_orderOf_eq_zero_of_dvd {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) {r : ℝ}
    (hm : ∃ g ∈ GG m m r r, orderOf g = 0) : ∃ g ∈ GG n n r r, orderOf g = 0 :=
  hm.imp fun _ hg ↦ ⟨GG_le_GG_of_dvd h hn r hg.1, hg.2⟩

/-- An element of infinite order excludes finiteness of the group. -/
theorem not_finite_of_orderOf_eq_zero {G : Subgroup (Equiv.Perm ℂ)} {g : Equiv.Perm ℂ}
    (hg : g ∈ G) (h : orderOf g = 0) : ¬Finite G := fun hf ↦ by
  have := orderOf_pos (⟨g, hg⟩ : G)
  rw [← Subgroup.orderOf_coe, h] at this
  exact this.false

/-- Two turns of order `0` generate a finite group. -/
theorem finite_GG_zero (r : ℝ) : Finite (GG 0 0 r r) := by
  have hA : permA 0 r = 1 := by ext1 z; exact congrFun (diskRotation_zero _ r) z
  have hB : permB 0 r = 1 := by ext1 z; exact congrFun (diskRotation_zero _ r) z
  rw [GG_eq_closure, hA, hB, Set.pair_eq_singleton, Subgroup.closure_singleton_one]
  infer_instance

/-- For all large radii `GG n n r r` has an element of infinite order, exactly when `n` is none of
`0, 1, 2, 3, 4, 6`. -/
theorem exists_radius_iff (n : ℕ) :
    (∃ R : ℝ, ∀ r ≥ R, ∃ g ∈ GG n n r r, orderOf g = 0) ↔
      n ∉ ({0, 1, 2, 3, 4, 6} : Finset ℕ) := by
  constructor
  · rintro ⟨R, h⟩ hn
    obtain ⟨g, hg, h0⟩ := h R le_rfl
    refine not_finite_of_orderOf_eq_zero hg h0 ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · exact finite_GG_zero R
    · exact finite_GG (by rw [Nat.lcm_self]; simpa [hn0] using hn) R R
  · intro hn
    rcases le_or_gt 7 n with h7 | h7
    · exact exists_radius_of_seven_le h7
    · obtain rfl : n = 5 := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        omega
      exact ⟨√(3 + φ), fun r hr ↦ exists_orderOf_eq_zero_five hr⟩

/-- For nonzero orders whose greatest common divisor is none of `1, 2, 3, 4, 6`, the groups
`GG n₁ n₂ r r` with `r` large have elements of infinite order. -/
theorem exists_radius_of_gcd {n₁ n₂ : ℕ} (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    (h : Nat.gcd n₁ n₂ ∉ ({1, 2, 3, 4, 6} : Finset ℕ)) :
    ∃ R : ℝ, ∀ r ≥ R, ∃ g ∈ GG n₁ n₂ r r, orderOf g = 0 := by
  have h0 : Nat.gcd n₁ n₂ ≠ 0 := Nat.gcd_ne_zero_left hn₁
  obtain ⟨R, hR⟩ := (exists_radius_iff (Nat.gcd n₁ n₂)).2 (by simpa [h0] using h)
  refine ⟨R, fun r hr ↦ (hR r hr).imp fun _ hg ↦ ⟨?_, hg.2⟩⟩
  exact GG_le_GG_of_dvd_of_dvd (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..) hn₁ hn₂ r hg.1

/-- For nonzero multiples `n₁, n₂` of `5` and `r ≥ √(3 + φ)` the group `GG n₁ n₂ r r` has an element
of infinite order. -/
theorem exists_orderOf_eq_zero_of_five_dvd {n₁ n₂ : ℕ} (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (h₁ : 5 ∣ n₁)
    (h₂ : 5 ∣ n₂) {r : ℝ} (hr : √(3 + φ) ≤ r) : ∃ g ∈ GG n₁ n₂ r r, orderOf g = 0 :=
  (exists_orderOf_eq_zero_five hr).imp fun _ hg ↦
    ⟨GG_le_GG_of_dvd_of_dvd h₁ h₂ hn₁ hn₂ r hg.1, hg.2⟩

end InfiniteOrder

end TDCSG

end

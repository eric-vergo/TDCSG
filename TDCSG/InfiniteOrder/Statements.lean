/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude
-/
module

public import TDCSG.InfiniteOrder.Divisibility
public import TDCSG.InfiniteOrder.Eight
public import TDCSG.InfiniteOrder.Five
public import TDCSG.InfiniteOrder.Ten
public import TDCSG.InfiniteOrder.Twelve

/-!
# Elements of infinite order: main statements

This file states the results on elements of infinite order in the groups `GG n n r r` in compact
form, using only the definitions of `TDCSG.Basic` and `TDCSG.Group` and the number `φ`,
so that each statement can be checked independently of its proof. `orderOf g = 0` means that no
positive power of `g` is the identity. The written account is `notes/proofs/infinite-order.md`.

## Main statements

* `TDCSG.InfiniteOrder.Statements.orderOf_five`: at `r = √(3 + φ)` the product of `a` and `b²` has
  infinite order, and so has the product of `a` and `b⁻¹`.
* `TDCSG.InfiniteOrder.Statements.infinite_five_iff`: `GG 5 5 r r` is infinite if and only if it
  has an element of infinite order.
* `TDCSG.InfiniteOrder.Statements.exists_five_iff`: the radii at which this happens are exactly
  those with `r ≥ √(3 + φ)`.
* `TDCSG.InfiniteOrder.Statements.orderOf_ten`: at `r = √(4 - φ)` the product of `a³` and `b` has
  infinite order.
* `TDCSG.InfiniteOrder.Statements.exists_eight`, `TDCSG.InfiniteOrder.Statements.exists_ten`,
  `TDCSG.InfiniteOrder.Statements.exists_twelve`: elements of infinite order for `n = 8, 10, 12` and
  all `r` at least `1.91`, `1.72` and `1.7`.
* `TDCSG.InfiniteOrder.Statements.GG_le_of_dvd`: `GG m m r r ≤ GG n n r r` when `m` divides `n ≠ 0`.
* `TDCSG.InfiniteOrder.Statements.exists_of_dvd`: elements of infinite order for every nonzero
  multiple of `5`, `8`, `10` and `12`.
* `TDCSG.InfiniteOrder.Statements.exists_radius_iff`: for all large radii there is an element of
  infinite order exactly when `n ∉ {0, 1, 2, 3, 4, 6}`.
* `TDCSG.InfiniteOrder.Statements.exists_radius_of_gcd`: the same for two nonzero orders with
  `gcd n₁ n₂ ∉ {1, 2, 3, 4, 6}`.
* `TDCSG.InfiniteOrder.Statements.exists_of_five_dvd`: for two nonzero multiples of `5` every
  `r ≥ √(3 + φ)` suffices.
-/

@[expose] public section

open scoped goldenRatio

namespace TDCSG.InfiniteOrder.Statements

/-- Two elements of infinite order at the critical radius of `GG₅`. -/
theorem orderOf_five :
    orderOf (permB 5 √(3 + φ) ^ 2 * permA 5 √(3 + φ)) = 0 ∧
      orderOf ((permB 5 √(3 + φ))⁻¹ * permA 5 √(3 + φ)) = 0 :=
  ⟨orderOf_permB_sq_mul_permA, orderOf_permB_inv_mul_permA⟩

/-- For order `5` and equal radii, an infinite group has an element of infinite order. -/
theorem infinite_five_iff (r : ℝ) : Infinite (GG 5 5 r r) ↔ ∃ g ∈ GG 5 5 r r, orderOf g = 0 :=
  infinite_GG_five_iff r

/-- For order `5` the radii with an element of infinite order are those with `r ≥ √(3 + φ)`. -/
theorem exists_five_iff (r : ℝ) : (∃ g ∈ GG 5 5 r r, orderOf g = 0) ↔ √(3 + φ) ≤ r := by
  rw [← infinite_GG_five_iff, ← not_finite_iff_infinite, CriticalRadius.finite_GG_five_iff, not_lt]

/-- An element of infinite order for order `10` at `r = √(4 - φ)`. -/
theorem orderOf_ten : orderOf (permB 10 √(4 - φ) * permA 10 √(4 - φ) ^ 3) = 0 :=
  orderOf_permB_mul_permA_cube

/-- Elements of infinite order for order `8` and `r ≥ 1.91`. -/
theorem exists_eight {r : ℝ} (hr : 191 / 100 ≤ r) : ∃ g ∈ GG 8 8 r r, orderOf g = 0 :=
  exists_orderOf_eq_zero_eight hr

/-- Elements of infinite order for order `10` and `r ≥ 1.72`. -/
theorem exists_ten {r : ℝ} (hr : 43 / 25 ≤ r) : ∃ g ∈ GG 10 10 r r, orderOf g = 0 :=
  exists_orderOf_eq_zero_ten hr

/-- Elements of infinite order for order `12` and `r ≥ 1.7`. -/
theorem exists_twelve {r : ℝ} (hr : 17 / 10 ≤ r) : ∃ g ∈ GG 12 12 r r, orderOf g = 0 :=
  exists_orderOf_eq_zero_twelve hr

/-- The groups grow when the order is replaced by a multiple. -/
theorem GG_le_of_dvd {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) (r : ℝ) : GG m m r r ≤ GG n n r r :=
  GG_le_GG_of_dvd h hn r

/-- Elements of infinite order for the nonzero multiples of `5`, `8`, `10` and `12`. -/
theorem exists_of_dvd {n : ℕ} (hn : n ≠ 0) {r : ℝ}
    (h : 5 ∣ n ∧ √(3 + φ) ≤ r ∨ 8 ∣ n ∧ 191 / 100 ≤ r ∨ 10 ∣ n ∧ (r = √(4 - φ) ∨ 43 / 25 ≤ r) ∨
      12 ∣ n ∧ 17 / 10 ≤ r) : ∃ g ∈ GG n n r r, orderOf g = 0 := by
  rcases h with ⟨h, hr⟩ | ⟨h, hr⟩ | ⟨h, rfl | hr⟩ | ⟨h, hr⟩
  · exact exists_orderOf_eq_zero_of_dvd h hn (exists_orderOf_eq_zero_five hr)
  · exact exists_orderOf_eq_zero_of_dvd h hn (exists_eight hr)
  · exact exists_orderOf_eq_zero_of_dvd h hn
      ⟨_, mul_mem (permB_mem_GG _ _ _ _) (pow_mem (permA_mem_GG _ _ _ _) 3), orderOf_ten⟩
  · exact exists_orderOf_eq_zero_of_dvd h hn (exists_ten hr)
  · exact exists_orderOf_eq_zero_of_dvd h hn (exists_twelve hr)

/-- **Large radii.** For all large radii `GG n n r r` has an element of infinite order, exactly when
`n` is none of `0, 1, 2, 3, 4, 6`. -/
theorem exists_radius_iff (n : ℕ) :
    (∃ R : ℝ, ∀ r ≥ R, ∃ g ∈ GG n n r r, orderOf g = 0) ↔
      n ∉ ({0, 1, 2, 3, 4, 6} : Finset ℕ) :=
  InfiniteOrder.exists_radius_iff n

/-- **Large radii, two orders.** For nonzero `n₁, n₂` whose greatest common divisor is none of
`1, 2, 3, 4, 6`, and all large radii, `GG n₁ n₂ r r` has an element of infinite order. -/
theorem exists_radius_of_gcd {n₁ n₂ : ℕ} (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    (h : Nat.gcd n₁ n₂ ∉ ({1, 2, 3, 4, 6} : Finset ℕ)) :
    ∃ R : ℝ, ∀ r ≥ R, ∃ g ∈ GG n₁ n₂ r r, orderOf g = 0 :=
  InfiniteOrder.exists_radius_of_gcd hn₁ hn₂ h

/-- Elements of infinite order for two nonzero multiples of `5` and `r ≥ √(3 + φ)`. -/
theorem exists_of_five_dvd {n₁ n₂ : ℕ} (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (h₁ : 5 ∣ n₁) (h₂ : 5 ∣ n₂)
    {r : ℝ} (hr : √(3 + φ) ≤ r) : ∃ g ∈ GG n₁ n₂ r r, orderOf g = 0 :=
  exists_orderOf_eq_zero_of_five_dvd hn₁ hn₂ h₁ h₂ hr

end TDCSG.InfiniteOrder.Statements

end

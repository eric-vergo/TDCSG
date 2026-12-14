/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Signed saturation edges at one marked cut

Peel the two outermost bins together. The signed pair transfer uses
coordinates `((-1)^i P, Q)` after `i` pairs. The two directions on a pair
enter symmetrically. With at most one change per pair, the transfer varies
by a scalar matrix. A whole interval therefore uses a multiset of weights.
-/

@[expose] public section

noncomputable section

namespace TDCSG.Physics.SpinMultiset

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Two partial sums at the current depth. -/
abbrev Mat (S : Type*) := Matrix (Fin 2) (Fin 2) S

/-- Transfer numerator after alternating the sign of the first coordinate.
`σ` is the product of the winding signs, `y` marks the shallow bin and
`a,b` are the changes of the two directed side counts. -/
def pair (z σ y a b : S) : Mat S :=
  !![-(1 - σ * y * z ^ 2 * (1 - a) * (1 - b)), 2 * z * y;
     2 * z * σ, 1 - σ * y * z ^ 2 * (1 + a) * (1 + b)]

/-- Independent reversal of either direction is invisible, even for reciprocal changes. -/
theorem pair_swap (z σ y a b : S) : pair z σ y a b = pair z σ y b a := by
  unfold pair
  rw [mul_right_comm _ (1 + a) (1 + b), mul_right_comm _ (1 - a) (1 - b)]

/-- The shift is scalar exactly as needed to permute separated layers. -/
theorem pair_separated {a b : S} (hab : a * b = 0) (z σ y : S) :
    pair z σ y a b = pair z σ y 0 0 + (-σ * y * z ^ 2 * (a + b)) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pair]
  · linear_combination σ * y * z ^ 2 * hab
  · linear_combination -σ * y * z ^ 2 * hab

/-- Local elimination, with `e` and `r` already including the spectral variable.
`P,Q` are the two running sums, `x,w` the variables being removed. -/
theorem peel (e r a b P Q x w : S)
    (hx : x = e * (2 * Q + (a - 1) * w))
    (hw : w = r * (2 * P + (1 + b) * x)) :
    let D := 1 - e * r * (a - 1) * (1 + b)
    D * (P + x) = (1 - e * r * (1 - a) * (1 - b)) * P + 2 * e * Q ∧
    D * (Q - w) = -2 * r * P + (1 - e * r * (1 + a) * (1 + b)) * Q := by
  dsimp
  constructor
  · linear_combination hx + e * (a - 1) * hw
  · linear_combination -hw - r * (1 + b) * hx

/-- Apply the transfer to the two running sums. The multiplier on the
right is the determinant of the two eliminated equations. -/
theorem pair_apply (z σ y d a b P Q x w : S) (hd : d ^ 2 = 1)
    (hx : x = z * d * y * (2 * Q + (a - 1) * w))
    (hw : w = z * d * σ * (2 * P + (1 + b) * x)) :
    (pair z σ y a b).mulVec ![-d * P, Q] =
      (1 - σ * y * z ^ 2 * (a - 1) * (1 + b)) • ![d * (P + x), Q - w] := by
  have he : z * d * y * (z * d * σ) = σ * y * z ^ 2 := by
    linear_combination σ * y * z ^ 2 * hd
  have h := peel _ _ _ _ _ _ _ _ hx hw
  dsimp only at h
  rw [he] at h
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pair]
  · linear_combination -d * h.1 - 2 * z * y * Q * hd
  · linear_combination -h.2

/-- At an odd endpoint `e` includes the sign of the central bin.
The central change `c` need not vanish. -/
theorem odd_endpoint (e c P Q : S) :
    (Q - P) - e * (2 * P + (1 + c) * (Q - P)) =
      (1 - (1 + c) * e) * Q - (1 + (1 - c) * e) * P := by ring

/-- Product expansion for a block with fixed unperturbed transfer `H`.
Include a zero for each unchanged pair. -/
def block (f : R →+* S) (H : Mat S) (t : S) (u : Multiset R) : Mat S :=
  ∑ j ∈ Finset.range (u.card + 1), (f (u.esymm j) * t ^ j) • H ^ (u.card - j)

theorem esymm_cons (a : R) (u : Multiset R) (j : ℕ) :
    (a ::ₘ u).esymm (j + 1) = u.esymm (j + 1) + a * u.esymm j := by
  simp [Multiset.esymm, Multiset.powersetCard_cons, ← Multiset.sum_map_mul_left]

private theorem block_cons (f : R →+* S) (H : Mat S) (t : S) (a : R) (u : Multiset R) :
    block f H t (a ::ₘ u) = (H + (f a * t) • 1) * block f H t u := by
  unfold block
  rw [Multiset.card_cons, Finset.sum_range_succ', add_mul, Matrix.smul_mul, one_mul,
    Finset.mul_sum, Finset.smul_sum]
  simp only [esymm_cons, map_add, map_mul, add_mul, add_smul, Nat.succ_sub_succ_eq_sub,
    Finset.sum_add_distrib, Multiset.esymm_zero, map_one, pow_zero, mul_one, one_smul,
    Nat.sub_zero, Matrix.mul_smul, smul_smul]
  rw [add_right_comm, add_comm _ (H ^ _), Finset.sum_range_succ,
    Multiset.esymm_of_card_lt (Nat.lt_succ_self u.card), map_zero, zero_mul, zero_smul,
    add_zero]
  congr 1
  · rw [Finset.sum_range_succ', add_comm]
    simp only [Multiset.esymm_zero, map_one, pow_zero, mul_one, one_smul, Nat.sub_zero,
      ← pow_succ']
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [show u.card - (j + 1) + 1 = u.card - j by
      have := Finset.mem_range.mp hj
      omega]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    ring

/-- Within a block the ordered product depends only on the multiset,
including multiplicities, over any commutative coefficient ring. -/
theorem block_eq (f : R →+* S) (H : Mat S) (t : S) (u : List R) :
    (u.map fun a ↦ H + (f a * t) • 1).prod = block f H t ↑u := by
  induction u with
  | nil => simp [block]
  | cons a u ih =>
    rw [List.map_cons, List.prod_cons, ih]
    exact (block_cons f H t a ↑u).symm

end TDCSG.Physics.SpinMultiset

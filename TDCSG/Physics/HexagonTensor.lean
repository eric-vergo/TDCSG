/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.Tetrahedron
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Six shared indices and cube roots of the identity

Use alternating column and row edges around a hexagon. For the difference label
connect each parity class by a two-edge tree or attach a trivalent star.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.HexagonTensor

open Fintype Tetrahedron Tetrahedron.Colour

/-- Six ordered vertices. Repeated assignments are allowed. -/
abbrev Six (X : Type*) := X × X × X × X × X × X

variable {X : Type*} [Fintype X]

/-- The two paths have adjacent centres. Each vertex has one microscopic label. -/
def contraction (P : Colour → Matrix X X ℚ) : ℚ :=
  (card X : ℚ) ^ 4 * ∑ q : Six X,
    let (a,b,c,d,e,f) := q
    P column a b * P column c d * P column e f *
    P row b c * P row d e * P row f a *
    P difference a c * P difference c e * P difference b d * P difference d f

/-- Each star has a new and independently summed microscopic centre. -/
def cubic (P : Colour → Matrix X X ℚ) : ℚ :=
  (card X : ℚ) ^ 4 * ∑ q : Six X,
    let (a,b,c,d,e,f) := q
    P column a b * P column c d * P column e f *
    P row b c * P row d e * P row f a *
    (∑ u, P difference a u * P difference c u * P difference e u) *
    (∑ v, P difference b v * P difference d v * P difference f v)

variable {A H : Type*} [AddGroup A]

private abbrev compatible (q : Six (State A H)) : Prop :=
  let (a,b,c,d,e,f) := q
  label column a = label column b ∧ label column c = label column d ∧
  label column e = label column f ∧ label row b = label row c ∧
  label row d = label row e ∧ label row f = label row a ∧
  label difference a = label difference c ∧ label difference c = label difference e ∧
  label difference b = label difference d ∧ label difference d = label difference f

private theorem step (r s c : A) : -r + c + -(-s + c) = -r + s := by
  simp [neg_add_rev, ← add_assoc]

private theorem close (r x : A) : -(r + x + x) + r = x ↔ 3 • x = 0 := by
  rw [neg_add_eq_iff_eq_add, add_assoc, add_assoc, ← three_nsmul]
  simp

private theorem cycle (r s l c t u : A) :
    (-r + c = -s + t ∧ -s + t = -l + u ∧ -s + c = -l + t ∧ -l + t = -r + u) ↔
    3 • (-r + s) = 0 ∧ l = s + (-r + s) ∧ t = s + (-r + c) ∧ u = l + (-r + c) := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    have ha : -r + s = -s + l := by
      rw [← step r s c, h₁, h₃, step]
    have hb : -s + l = -l + r := by
      rw [← step s l t, h₂, h₄, step]
    refine ⟨(close r (-r + s)).mp ?_, (eq_neg_add_iff_add_eq.mp ha).symm,
      (eq_neg_add_iff_add_eq.mp h₁).symm, (eq_neg_add_iff_add_eq.mp (h₁.trans h₂)).symm⟩
    rw [add_neg_cancel_left, show s + (-r + s) = l from eq_neg_add_iff_add_eq.mp ha,
      ← hb, ← ha]
  · rintro ⟨hx, rfl, rfl, rfl⟩
    have h := (close r (-r + s)).mpr hx
    rw [add_neg_cancel_left] at h
    have h' := congrArg Neg.neg h
    simp only [neg_add_rev, neg_neg] at h'
    simp only [neg_add_rev, neg_neg, ← add_assoc, neg_add_cancel,
      zero_add, true_and, add_neg_cancel_right, neg_add_cancel_right] at h' ⊢
    rw [h', add_neg_cancel_right]

private def solutions :
    { q : Six (State A H) // compatible q } ≃
      State A H × { x : A // 3 • x = 0 } × H × H × H × H × H where
  toFun q := by
    rcases q with ⟨⟨⟨r,c,i⟩,⟨s,a,j⟩,⟨b,t,k⟩,⟨l,d,m⟩,⟨e,u,n⟩,⟨f,g,o⟩⟩, h⟩
    simp only [compatible, label] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, he⟩ := h
    exact ((f,c,i), ⟨-f + s, ((cycle _ _ _ _ _ _).mp he).1⟩, j, k, m, n, o)
  invFun p := by
    rcases p with ⟨⟨r,c,i⟩,⟨x,hx⟩,j,k,m,n,o⟩
    let s := r + x
    let l := s + x
    let t := s + (-r + c)
    let u := l + (-r + c)
    refine ⟨((r,c,i), (s,c,j), (s,t,k), (l,t,m), (l,u,n), (r,u,o)), rfl, rfl,
      rfl, rfl, rfl, rfl, ?_⟩
    exact (cycle r s l c t u).mpr (by simp [s, l, t, u, hx])
  left_inv := by
    rintro ⟨⟨⟨r,c,i⟩,⟨s,a,j⟩,⟨b,t,k⟩,⟨l,d,m⟩,⟨e,u,n⟩,⟨f,g,o⟩⟩, h⟩
    simp only [compatible, label] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, he⟩ := h
    obtain ⟨_, rfl, rfl, rfl⟩ := (cycle _ _ _ _ _ _).mp he
    apply Subtype.ext
    simp
  right_inv := by
    rintro ⟨⟨r,c,i⟩,⟨x,hx⟩,j,k,m,n,o⟩
    simp

variable (A H) [Fintype A] [Fintype H] [DecidableEq A]

/-- Combine the two label tests of adjacent factors. -/
theorem entry_mul (p q : Prop) [Decidable p] [Decidable q] (a b : ℚ) :
    (if p then a else 0) * (if q then b else 0) = if p ∧ q then a*b else 0 := by
  by_cases h : p <;> by_cases k : q <;> simp [h, k]

private theorem expand :
    contraction (projection A H) =
      (card (State A H) : ℚ) ^ 4 * (card { q : Six (State A H) // compatible q } : ℚ) *
        ((card (A × H) : ℚ)⁻¹) ^ 10 := by
  rw [card_subtype, ← Finset.sum_boole, mul_assoc, Finset.sum_mul]
  simp only [contraction, projection, Matrix.of_apply, entry_mul, and_assoc, compatible]
  simp only [ite_mul, zero_mul, one_mul, pow_succ, pow_zero]

variable [Nonempty H]

/-- The ten-entry correlation counts all cube roots, even in a noncommutative group. -/
theorem contraction_eq :
    contraction (projection A H) = (card { x : A // 3 • x = 0 } : ℚ) := by
  rw [expand, card_congr (solutions (A := A) (H := H))]
  simp only [State, card_prod, Nat.cast_mul]
  have ha : (card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hh : (card H : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- A trivalent star can replace a two-edge path at no cost in the scalar. -/
theorem star (i : Colour) (a b c : State A H) :
    (∑ u, projection A H i a u * projection A H i b u * projection A H i c u) =
      projection A H i a b * projection A H i b c := by
  conv_rhs => rw [← mul_one (_ * _), ← row_sum A H i b, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : label i b = label i u
  · simp [projection, ← h, eq_comm (a := label i c)]
  · simp [projection, h]

/-- The degree-three realization has the same normalization and the same value. -/
theorem cubic_eq : cubic (projection A H) = contraction (projection A H) := by
  simp only [cubic, contraction, star]
  simp only [mul_assoc]

/-- The two tables of order nine separate at every positive replication. -/
theorem separation :
    contraction (projection (ZMod 9) H) = 3 ∧
    contraction (projection (ZMod 3 × ZMod 3) H) = 9 := by
  have h₉ : card { x : ZMod 9 // 3 • x = 0 } = 3 := by decide
  have h₃ : card { x : ZMod 3 × ZMod 3 // 3 • x = 0 } = 9 := by decide
  rw [contraction_eq, contraction_eq, h₉, h₃]
  norm_num

end TDCSG.Physics.HexagonTensor

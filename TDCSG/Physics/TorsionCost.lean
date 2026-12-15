/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
module

public import TDCSG.Physics.HexagonTensor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Sixteen entries for seventh roots

Three diagonal cells give a common difference. A cycle of three paired
differences doubles a row displacement at each step and returns it to itself.
The anchor row has three cells, one at each of the columns of the diagonal cells.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.TorsionCost

open Fintype Tetrahedron Tetrahedron.Colour

/-- Nine ordered vertices with independent microscopic assignments. -/
abbrev Nine (X : Type*) := X × X × X × X × X × X × X × X × X

/-- Five row entries, six column entries and five difference entries. -/
def seven {X : Type*} [Fintype X] (P : Colour → Matrix X X ℚ) : ℚ :=
  (card X : ℚ) ^ 7 * ∑ q : Nine X,
    let (a, b, c, x, y, z, u, v, w) := q
    P row x y * P row x z * P row a u * P row b v * P row c w *
    P column a x * P column a w * P column b y * P column b u * P column c z *
    P column c v * P difference a b * P difference a c * P difference x u *
    P difference y v * P difference z w

variable {A H : Type*} [AddGroup A]

private abbrev compatible (q : Nine (State A H)) : Prop :=
  let (a, b, c, x, y, z, u, v, w) := q
  label row x = label row y ∧ label row x = label row z ∧
  label row a = label row u ∧ label row b = label row v ∧ label row c = label row w ∧
  label column a = label column x ∧ label column a = label column w ∧
  label column b = label column y ∧ label column b = label column u ∧
  label column c = label column z ∧ label column c = label column v ∧
  label difference a = label difference b ∧ label difference a = label difference c ∧
  label difference x = label difference u ∧ label difference y = label difference v ∧
  label difference z = label difference w

private theorem column_eq (a x b y : A) :
    -a + x = -b + y ↔ y = b + -a + x := by
  rw [eq_neg_add_iff_add_eq, add_assoc, eq_comm]

private theorem row_eq (a x b y : A) :
    -a + x = -b + y ↔ b = y + -x + a := by
  rw [column_eq, ← add_neg_eq_iff_eq_add, ← add_neg_eq_iff_eq_add]
  simp [eq_comm]

private theorem cycle (r x d b c y z : A) :
    (-(d + r) + x = -b + y ∧ -(d + r) + x = -c + z ∧
      -r + x = -(d + r) + y ∧ -r + y = -b + z ∧ -r + z = -c + x) ↔
    7 • d = 0 ∧ b = 2 • d + r ∧ c = 4 • d + r ∧ y = d + x ∧ z = 3 • d + x := by
  rw [row_eq, row_eq, column_eq, column_eq, column_eq]
  simp only [add_neg_cancel_right]
  have h₃ : 3 • d = 2 • d + d := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul]
  have h₄ : 4 • d = 3 • d + d := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, add_nsmul, one_nsmul]
  have h₇ : 7 • d = 4 • d + 3 • d := by
    rw [show (7 : ℕ) = 4 + 3 from rfl, add_nsmul]
  have hb : 2 • d + r = d + x + -x + (d + r) := by
    simp only [two_nsmul, add_assoc, add_neg_cancel_left]
  have hc : 4 • d + r = 3 • d + x + -x + (d + r) := by
    simp only [h₄, add_assoc, add_neg_cancel_left]
  have hz : 3 • d + x = 2 • d + r + -r + (d + x) := by
    simp only [h₃, add_assoc, add_neg_cancel_left]
  have hx : 7 • d + x = 4 • d + r + -r + (3 • d + x) := by
    simp only [h₇, add_assoc, add_neg_cancel_left]
  constructor
  · rintro ⟨hb', hc', rfl, hz', hx'⟩
    rw [← hb] at hb'
    rw [hb', ← hz] at hz'
    rw [hz', ← hc] at hc'
    rw [hc', hz', ← hx] at hx'
    exact ⟨add_right_cancel (hx'.symm.trans (zero_add x).symm), hb', hc', rfl, hz'⟩
  · rintro ⟨ht, rfl, rfl, rfl, rfl⟩
    exact ⟨hb, hc, rfl, hz, by rw [← hx, ht, zero_add]⟩

private def solutions :
    {q : Nine (State A H) // compatible q} ≃
      State A H × {d : A // 7 • d = 0} × H × H × H × H × H × H × H × H where
  toFun q := by
    rcases q with
      ⟨⟨⟨a, x, i⟩, ⟨b, y, j⟩, ⟨c, z, k⟩, ⟨r, x', l⟩, ⟨r', y', m⟩, ⟨r'', z', n⟩,
        ⟨a', y'', o⟩, ⟨b', z'', p⟩, ⟨c', x'', q⟩⟩, h⟩
    simp only [compatible, label] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, he⟩ := h
    exact ((r, x, i), ⟨a + -r, ((cycle r x (a + -r) b c y z).mp (by simpa using he)).1⟩,
      j, k, l, m, n, o, p, q)
  invFun p := by
    rcases p with ⟨⟨r, x, i⟩, ⟨d, hd⟩, j, k, l, m, n, o, p, q⟩
    refine ⟨((d + r, x, i), (2 • d + r, d + x, j), (4 • d + r, 3 • d + x, k),
      (r, x, l), (r, d + x, m), (r, 3 • d + x, n),
      (d + r, d + x, o), (2 • d + r, 3 • d + x, p), (4 • d + r, x, q)),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    exact (cycle r x d _ _ _ _).mpr ⟨hd, rfl, rfl, rfl, rfl⟩
  left_inv := by
    rintro
      ⟨⟨⟨a, x, i⟩, ⟨b, y, j⟩, ⟨c, z, k⟩, ⟨r, x', l⟩, ⟨r', y', m⟩, ⟨r'', z', n⟩,
        ⟨a', y'', o⟩, ⟨b', z'', p⟩, ⟨c', x'', q⟩⟩, h⟩
    simp only [compatible, label] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, he⟩ := h
    obtain ⟨_, rfl, rfl, rfl, rfl⟩ := (cycle r x (a + -r) b c y z).mp (by simpa using he)
    apply Subtype.ext
    simp
  right_inv := by
    rintro ⟨⟨r, x, i⟩, ⟨d, hd⟩, j, k, l, m, n, o, p, q⟩
    simp

variable (A H) [Fintype A] [DecidableEq A] [Fintype H]

private theorem expand :
    seven (projection A H) =
      (card (State A H) : ℚ) ^ 7 * (card {q : Nine (State A H) // compatible q} : ℚ) *
        ((card (A × H) : ℚ)⁻¹) ^ 16 := by
  rw [card_subtype, ← Finset.sum_boole, mul_assoc, Finset.sum_mul]
  simp only [seven, projection, Matrix.of_apply, HexagonTensor.entry_mul, and_assoc, compatible]
  simp only [ite_mul, zero_mul, one_mul, pow_succ, pow_zero]

variable [Nonempty H]

/-- The sixteen-entry contraction counts seventh roots in any finite group. -/
theorem seven_eq :
    seven (projection A H) = (card {t : A // 7 • t = 0} : ℚ) := by
  rw [expand, card_congr (solutions (A := A) (H := H))]
  simp only [State, card_prod, Nat.cast_mul]
  have ha : (card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hh : (card H : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- A sixteen-entry contraction separates the two groups of order forty-nine. -/
theorem seven_separation :
    seven (projection (ZMod 49) H) = 7 ∧
    seven (projection (ZMod 7 × ZMod 7) H) = 49 := by
  have h₄₉ : card {t : ZMod 49 // 7 • t = 0} = 7 := by decide
  have h₇ : card {t : ZMod 7 × ZMod 7 // 7 • t = 0} = 49 := by decide
  rw [seven_eq, seven_eq, h₄₉, h₇]
  norm_num

end TDCSG.Physics.TorsionCost

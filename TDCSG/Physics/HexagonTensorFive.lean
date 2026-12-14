/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.HexagonTensor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Fourteen entries for fifth roots

Use three row labels, three column labels and four pairs of equal differences.
Two equal column steps give a double step. Matching it twice along the rows
closes a circuit of total displacement five times the input.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.HexagonTensor

open Fintype Tetrahedron Tetrahedron.Colour

/-- Eight ordered vertices with independent microscopic assignments. -/
abbrev Eight (X : Type*) := X × X × X × X × X × X × X × X

/-- Four triples, two pairs and a perfect matching. Each triple uses a two-edge tree. -/
def ladder {X : Type*} [Fintype X] (P : Colour → Matrix X X ℚ) : ℚ :=
  (card X : ℚ) ^ 6 * ∑ q : Eight X,
    let (a,b,c,d,e,f,g,h) := q
    P row a b * P row a e * P row c f * P row d g * P row d h *
    P column a c * P column a d * P column b g * P column e f * P column e h *
    P difference a g * P difference b h * P difference c e * P difference d f

/-- Four extra trivalent centres and eighteen edges, with the same normalization. -/
def cubicLadder {X : Type*} [Fintype X] (P : Colour → Matrix X X ℚ) : ℚ :=
  (card X : ℚ) ^ 6 * ∑ q : Eight X,
    let (a,b,c,d,e,f,g,h) := q
    (∑ u, P row b u * P row a u * P row e u) * P row c f *
    (∑ v, P row g v * P row d v * P row h v) *
    (∑ w, P column c w * P column a w * P column d w) * P column b g *
    (∑ t, P column f t * P column e t * P column h t) *
    P difference a g * P difference b h * P difference c e * P difference d f

variable {A H : Type*} [AddGroup A]

private abbrev compatibleFive (q : Eight (State A H)) : Prop :=
  let (a,b,c,d,e,f,g,h) := q
  label row a = label row b ∧ label row a = label row e ∧ label row c = label row f ∧
  label row d = label row g ∧ label row d = label row h ∧ label column a = label column c ∧
  label column a = label column d ∧ label column b = label column g ∧
  label column e = label column f ∧ label column e = label column h ∧
  label difference a = label difference g ∧ label difference b = label difference h ∧
  label difference c = label difference e ∧ label difference d = label difference f

private theorem turn (a x b y : A) :
    -a + x = -b + y ↔ y = b + -a + x := by
  rw [eq_neg_add_iff_add_eq, add_assoc, eq_comm]

private theorem twice (a x b y : A) :
    -a + x = -b + y ↔ b = y + -x + a := by
  rw [turn, ← add_neg_eq_iff_eq_add, ← add_neg_eq_iff_eq_add]
  simp [eq_comm]

private theorem close_five (a t : A) :
    a = 2 • t + (2 • t + (t + a)) ↔ 5 • t = 0 := by
  rw [show 5 = 2 + (2 + (1 : ℕ)) from rfl, add_nsmul, add_nsmul, one_nsmul,
    ← add_assoc (2 • t) t a, ← add_assoc, eq_comm]
  simp

private theorem pairs (a b c x y z : A) :
    (-a + x = -c + y ∧ -a + y = -c + z ∧ -b + x = -a + z ∧ -c + x = -b + z) ↔
    5 • (c + -a) = 0 ∧ b = 2 • (c + -a) + c ∧ y = c + -a + x ∧ z = 2 • (c + -a) + x := by
  have h : a = 2 • (c + -a) + (2 • (c + -a) + c) ↔ 5 • (c + -a) = 0 := by
    simpa using close_five a (c + -a)
  rw [turn, turn, twice, twice]
  constructor
  · rintro ⟨rfl, rfl, h₁, h₂⟩
    rw [← add_assoc, add_neg_cancel_right, ← two_nsmul] at h₁ h₂
    exact ⟨h.mp (h₁.trans (congrArg _ h₂)), h₂, rfl, by simp only [two_nsmul, add_assoc]⟩
  · rintro ⟨ht, rfl, rfl, rfl⟩
    simp only [add_neg_cancel_right, true_and, and_true]
    exact ⟨by simp only [two_nsmul, add_assoc], h.mpr ht⟩

private def ladderSolutions :
    { q : Eight (State A H) // compatibleFive q } ≃
      State A H × { t : A // 5 • t = 0 } × H × H × H × H × H × H × H where
  toFun q := by
    rcases q with
      ⟨⟨⟨a,x,i⟩,⟨a',y,j⟩,⟨b,x',k⟩,⟨c,x'',l⟩,⟨a'',z,m⟩,
        ⟨b',z',n⟩,⟨c',y',o⟩,⟨c'',z'',u⟩⟩, h⟩
    simp only [compatibleFive, label] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,he⟩ := h
    exact ((a,x,i), ⟨c + -a, ((pairs _ _ _ _ _ _).mp he).1⟩, j, k, l, m, n, o, u)
  invFun p := by
    rcases p with ⟨⟨a,x,i⟩,⟨t,ht⟩,j,k,l,m,n,o,u⟩
    let c := t + a
    let b := 2 • t + c
    let y := t + x
    let z := 2 • t + x
    refine ⟨((a,x,i), (a,y,j), (b,x,k), (c,x,l), (a,z,m), (b,z,n), (c,y,o), (c,z,u)),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    exact (pairs a b c x y z).mpr (by simp [b, c, y, z, ht])
  left_inv := by
    rintro
      ⟨⟨⟨a,x,i⟩,⟨a',y,j⟩,⟨b,x',k⟩,⟨c,x'',l⟩,⟨a'',z,m⟩,
        ⟨b',z',n⟩,⟨c',y',o⟩,⟨c'',z'',u⟩⟩, h⟩
    simp only [compatibleFive, label] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,he⟩ := h
    obtain ⟨_,rfl,rfl,rfl⟩ := (pairs _ _ _ _ _ _).mp he
    apply Subtype.ext
    simp
  right_inv := by
    rintro ⟨⟨a,x,i⟩,⟨t,ht⟩,j,k,l,m,n,o,u⟩
    simp

variable (A H) [Fintype A] [Fintype H] [DecidableEq A]

private theorem expand_ladder :
    ladder (projection A H) =
      (card (State A H) : ℚ) ^ 6 * (card { q : Eight (State A H) // compatibleFive q } : ℚ) *
        ((card (A × H) : ℚ)⁻¹) ^ 14 := by
  rw [card_subtype, ← Finset.sum_boole, mul_assoc, Finset.sum_mul]
  simp only [ladder, projection, Matrix.of_apply, entry_mul, and_assoc, compatibleFive]
  simp only [ite_mul, zero_mul, one_mul, pow_succ, pow_zero]

variable [Nonempty H]

/-- The normalized fourteen-entry ladder counts fifth roots in any finite group. -/
theorem ladder_eq :
    ladder (projection A H) = (card { t : A // 5 • t = 0 } : ℚ) := by
  rw [expand_ladder, card_congr (ladderSolutions (A := A) (H := H))]
  simp only [State, card_prod, Nat.cast_mul]
  have ha : (card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hh : (card H : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

private theorem replace_star (i : Colour) (a b c : State A H) :
    (∑ u, projection A H i b u * projection A H i a u * projection A H i c u) =
      projection A H i a b * projection A H i a c := by
  rw [star]
  simp [projection, eq_comm (a := label i b)]

/-- Making the four triples trivalent preserves the fifth-root measurement. -/
theorem cubicLadder_eq : cubicLadder (projection A H) = ladder (projection A H) := by
  simp only [cubicLadder, ladder, replace_star]
  simp only [mul_assoc]

/-- The cyclic and elementary abelian groups of order twenty-five separate. -/
theorem ladder_separation :
    ladder (projection (ZMod 25) H) = 5 ∧
    ladder (projection (ZMod 5 × ZMod 5) H) = 25 := by
  have h₅ : card { t : ZMod 25 // 5 • t = 0 } = 5 := by decide
  have h₂ : card { t : ZMod 5 × ZMod 5 // 5 • t = 0 } = 25 := by decide
  rw [ladder_eq, ladder_eq, h₅, h₂]
  norm_num

end TDCSG.Physics.HexagonTensor

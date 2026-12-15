/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.TorsionGraphDual
public import TDCSG.Physics.DoublingTensor

/-!
# Arbitrary graphs of shared group-table indices

Every vertex has one microscopic state. A colour tests equality of the
corresponding label, so that each monochromatic component contributes
one variable. Isolated vertices contribute a variable in that colour too.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.TorsionGraph

open Fintype Tetrahedron Tetrahedron.Colour

variable {V E : Type*} (g : E → Colour × V × V)

/-- An oriented entry of a specified colour. -/
def Adj (k : Colour) (u v : V) : Prop := ∃ e, g e = (k, u, v)

/-- Identify the endpoints of every entry in a colour. -/
abbrev Component (k : Colour) := Quot (Adj g k)

/-- The component containing a given vertex. -/
def part (k : Colour) : V → Component g k := Quot.mk _

theorem same (e : E) :
    part g (g e).1 (g e).2.1 = part g (g e).1 (g e).2.2 :=
  Quot.sound ⟨e, rfl⟩

variable {A H : Type*} [AddCommGroup A]

/-- Entry constraints on assignments. -/
abbrev Compatible (q : V → State A H) : Prop :=
  ∀ e, label (g e).1 (q (g e).2.1) = label (g e).1 (q (g e).2.2)

/-- A compatible assignment is constant in the tested label on each component. -/
def value (q : {q : V → State A H // Compatible g q}) (k : Colour) : Component g k → A :=
  Quot.lift (fun i => label k (q.val i)) (by
    rintro i j ⟨e, he⟩
    simpa [he] using q.property e)

/-- Solutions of the component equations for the three colours. -/
abbrev Cells (A : Type*) [AddCommGroup A] :=
  Assignments (part g row) (part g column) (part g difference) A

/-- Assign one independent replica per vertex, allowing coincident cells. -/
def solutions :
    {q : V → State A H // Compatible g q} ≃ Cells g A × (V → H) where
  toFun q := (⟨(value g q row, -value g q column, value g q difference), by
    intro i
    change (q.val i).1 + -(q.val i).2.1 + (-(q.val i).1 + (q.val i).2.1) = 0
    abel⟩, fun i => (q.val i).2.2)
  invFun x :=
    ⟨fun i => (x.1.val.1 (part g row i), -x.1.val.2.1 (part g column i), x.2 i), by
      intro e
      have h := same g e
      have hd (i) : -x.1.val.1 (part g row i) + -x.1.val.2.1 (part g column i) =
          x.1.val.2.2 (part g difference i) := by
        rw [← neg_add, neg_eq_iff_add_eq_zero]
        exact x.1.property i
      cases hk : (g e).1 <;> rw [hk] at h <;> simp only [label, hd, h]⟩
  left_inv q := by
    apply Subtype.ext
    funext i
    exact Prod.ext rfl (Prod.ext (neg_neg _) rfl)
  right_inv x := by
    refine Prod.ext (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))) rfl
    · funext i
      exact Quot.inductionOn i fun _ => rfl
    · funext i
      exact Quot.inductionOn i fun _ => neg_neg _
    · funext i
      refine Quot.inductionOn i fun j => ?_
      change -x.1.val.1 (part g row j) + -x.1.val.2.1 (part g column j) =
        x.1.val.2.2 (part g difference j)
      rw [← neg_add, neg_eq_iff_add_eq_zero]
      exact x.1.property j

variable [Fintype V] [Fintype E] [DecidableEq V]

/-- The normalized contraction. Edges can repeat or be loops. -/
def contraction {X : Type*} [Fintype X] (P : Colour → Matrix X X ℚ) : ℚ :=
  (card X : ℚ) ^ ((card E : ℤ) - card V) * ∑ q : V → X,
    ∏ e, P (g e).1 (q (g e).2.1) (q (g e).2.2)

variable (A H) [Fintype A] [DecidableEq A] [Fintype H]

private theorem expand :
    contraction g (projection A H) =
      (card (State A H) : ℚ) ^ ((card E : ℤ) - card V) *
      ((Nat.card {q : V → State A H // Compatible g q} : ℚ) *
      ((card (A × H) : ℚ)⁻¹) ^ card E) := by
  classical
  rw [Nat.card_eq_fintype_card, card_subtype, ← Finset.sum_boole, Finset.sum_mul]
  unfold contraction
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  simp only [projection, Matrix.of_apply, Finset.prod_ite_zero, Finset.mem_univ, forall_const,
    Finset.prod_const, Finset.card_univ, Compatible]
  rw [ite_mul, one_mul, zero_mul]

/-- Every term has a common weight, including for assignments with equal cells. -/
theorem contraction_eq :
    contraction g (projection A H) =
      ((card A : ℚ) * (card A * (card H : ℚ))) ^ ((card E : ℤ) - card V) *
        (((Nat.card (Cells g A) : ℚ) * (card H : ℚ) ^ card V) *
          (((card A : ℚ) * card H)⁻¹) ^ card E) := by
  rw [expand, Nat.card_congr (solutions (g := g) (A := A) (H := H)), Nat.card_prod,
    Nat.card_fun]
  simp only [State, card_prod, Nat.card_eq_fintype_card (α := H),
    Nat.card_eq_fintype_card (α := V), Nat.cast_mul, Nat.cast_pow]

/-- Every colouring has the same weak direction of comparison. -/
theorem contraction_le (p : ℕ) [NeZero p] :
    contraction g (projection (ZMod (p ^ 2)) H) ≤
      contraction g (projection (ZMod p × ZMod p) H) := by
  classical
  rw [contraction_eq, contraction_eq]
  simp only [card_prod, ZMod.card, ← pow_two, Nat.cast_pow]
  apply mul_le_mul_of_nonneg_left _ (zpow_nonneg (by positivity) _)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (inv_nonneg.mpr (by positivity)) _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (assignments_le _ _ _ p)

open Classical in
/-- Equal positive replication gives a tie precisely when every relation
among the vertex equations lifts modulo the square. -/
theorem contraction_iff [Nonempty H] (p : ℕ) [NeZero p] :
    contraction g (projection (ZMod (p ^ 2)) H) =
      contraction g (projection (ZMod p × ZMod p) H) ↔
    Function.Surjective (reduction (part g row) (part g column) (part g difference) p) := by
  classical
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hh : (card H : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [contraction_eq, contraction_eq, ← assignments_iff]
  simp only [card_prod, ZMod.card, ← pow_two, Nat.cast_pow]
  rw [mul_right_inj' (zpow_ne_zero _ (by positivity)),
    mul_left_inj' (pow_ne_zero _ (inv_ne_zero (by positivity))),
    mul_left_inj' (by positivity), Nat.cast_inj]

/-- Closed addition chains are instances of the same normalized readout. -/
theorem chain {n m : ℕ} (c : DoublingTensor.Chain n m) {X : Type*} [Fintype X]
    (P : Colour → Matrix X X ℚ) :
    contraction (DoublingTensor.edge c) P = DoublingTensor.contraction c P := by
  unfold contraction DoublingTensor.contraction
  rw [(DoublingTensor.sizes n).1, (DoublingTensor.sizes n).2,
    show ((6 * n + 4 : ℕ) : ℤ) - (3 * (n + 1) : ℕ) = ((3 * n + 1 : ℕ) : ℤ) by omega,
    zpow_natCast]

end TDCSG.Physics.TorsionGraph

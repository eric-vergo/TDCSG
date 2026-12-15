/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.TorsionCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Closed addition chains in group tables

A star addition chain ends by identifying its output with its input.
Each step uses three independently summed states. Two stars and four
edges per step suffice to count the resulting torsion.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.DoublingTensor

open Fintype Tetrahedron Tetrahedron.Colour

/-- The running value starts at one and adds an earlier or current value
at every step. The final sum is one more than the requested exponent. -/
structure Chain (n m : ℕ) where
  value : Fin (n + 1) → ℕ
  jump : Fin (n + 1) → Fin (n + 1)
  le (i) : jump i ≤ i
  start : value 0 = 1
  step (i : Fin n) : value i.succ = value i.castSucc + value (jump i.castSucc)
  finish : value (Fin.last n) + value (jump (Fin.last n)) = m + 1

/-- Three layers of cells, diagonal, anchor and output. -/
abbrev Vertex (n : ℕ) := Fin 3 × Fin (n + 1)

/-- The star edges omit the centre. The four local entries include the closing step. -/
abbrev Edge (n : ℕ) := (Fin 2 × Fin n) ⊕ (Fin 4 × Fin (n + 1))

variable {n m : ℕ}

/-- The last output column wraps to the first diagonal cell. -/
def next (i : Fin (n + 1)) : Fin (n + 1) := Fin.lastCases 0 Fin.succ i

/-- Endpoints and colour of every matrix entry. -/
def edge (c : Chain n m) : Edge n → Colour × Vertex n × Vertex n
  | .inl (0, i) => (row, (1, 0), (1, i.succ))
  | .inl (1, i) => (difference, (0, 0), (0, i.succ))
  | .inr (0, i) => (row, (0, i), (2, i))
  | .inr (1, i) => (column, (0, i), (1, i))
  | .inr (2, i) => (column, (0, next i), (2, i))
  | .inr (3, i) => (difference, (1, c.jump i), (2, i))

/-- Distinct vertices can take identical microscopic values, but no entry is a loop. -/
theorem loopless (c : Chain n m) (e : Edge n) : (edge c e).2.1 ≠ (edge c e).2.2 := by
  match e with
  | .inl (0, i) | .inl (1, i) => simp [edge, eq_comm]
  | .inr (0, i) | .inr (1, i) | .inr (2, i) | .inr (3, i) => simp [edge]

/-- All occurrences of the same vertex share the same microscopic assignment. -/
def contraction (c : Chain n m) {X : Type*} [Fintype X] (P : Colour → Matrix X X ℚ) : ℚ :=
  (card X : ℚ) ^ (3 * n + 1) * ∑ q : Vertex n → X,
    ∏ e, P (edge c e).1 (q (edge c e).2.1) (q (edge c e).2.2)

/-- Pure doubling gives a Mersenne exponent. -/
def doubling (n : ℕ) : Chain n (2 ^ (n + 1) - 1) where
  value i := 2 ^ i.val
  jump := id
  le _ := le_rfl
  start := by simp
  step i := by simp [pow_succ, mul_two]
  finish := by
    rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
    simp [pow_succ, mul_two]

variable {A H : Type*} [AddGroup A]

/-- Compatibility requires only equalities of the tested labels. -/
def Compatible (c : Chain n m) (q : Vertex n → State A H) : Prop :=
  ∀ e, label (edge c e).1 (q (edge c e).2.1) = label (edge c e).1 (q (edge c e).2.2)

theorem sizes (n : ℕ) :
    card (Vertex n) = 3 * (n + 1) ∧ card (Edge n) = 6 * n + 4 := by
  simp [Vertex, Edge]
  omega

private theorem constraints (c : Chain n m) (q : Vertex n → State A H) :
    Compatible c q ↔
      (∀ i, (q (1, 0)).1 = (q (1, i)).1) ∧
      (∀ i, label difference (q (0, 0)) = label difference (q (0, i))) ∧
      (∀ i, (q (0, i)).1 = (q (2, i)).1) ∧
      (∀ i, (q (0, i)).2.1 = (q (1, i)).2.1) ∧
      (∀ i, (q (0, next i)).2.1 = (q (2, i)).2.1) ∧
      (∀ i, label difference (q (1, c.jump i)) = label difference (q (2, i))) := by
  simp only [Compatible, Edge, Sum.forall, Prod.forall]
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, edge, label, true_and,
    and_assoc]
  rfl

private theorem solve (c : Chain n m) (s : Fin (n + 1) → A)
    (h : ∀ i, s (next i) = s i + s (c.jump i)) :
    m • s 0 = 0 ∧ ∀ i, s i = c.value i • s 0 := by
  have aux (i : Fin (n + 1)) : s i = c.value i • s 0 := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      cases i using Fin.cases with
      | zero => rw [c.start, one_nsmul]
      | succ j =>
        have hs := h j.castSucc
        rw [next, Fin.lastCases_castSucc] at hs
        have hj : j.castSucc < j.succ := by simp
        rw [hs, ih _ hj, ih _ (lt_of_le_of_lt (c.le _) hj), c.step, add_nsmul]
  refine ⟨?_, aux⟩
  have hl := h (Fin.last n)
  rw [next, Fin.lastCases_last, aux (Fin.last n), aux (c.jump _), ← add_nsmul, c.finish,
    add_nsmul, one_nsmul] at hl
  exact add_right_cancel (hl.symm.trans (zero_add _).symm)

private theorem close (c : Chain n m) (d : A) (hd : m • d = 0) (i : Fin (n + 1)) :
    c.value (next i) • d = c.value i • d + c.value (c.jump i) • d := by
  cases i using Fin.lastCases with
  | last =>
    rw [next, Fin.lastCases_last, c.start, ← add_nsmul, c.finish, add_nsmul, hd, zero_add]
  | cast j => rw [next, Fin.lastCases_castSucc, c.step, add_nsmul]

private def offset (q : Vertex n → State A H) (i : Fin (n + 1)) :=
  -(q (1, 0)).1 + (q (0, i)).1

private theorem recover (c : Chain n m) (q : Vertex n → State A H) (h : Compatible c q) :
    m • offset q 0 = 0 ∧ ∀ i, offset q i = c.value i • offset q 0 := by
  apply solve
  obtain ⟨ha, hd, hr, hx, hy, ht⟩ := (constraints c q).mp h
  have col (i) := (eq_neg_add_iff_add_eq.mp (hd i)).symm
  intro i
  have e := ht i
  simp only [label, ← ha (c.jump i), ← hx, ← hr, ← hy] at e
  rw [col (c.jump i), col (next i), ← add_assoc, ← add_assoc, add_right_cancel_iff] at e
  rw [eq_neg_add_iff_add_eq] at e
  unfold offset
  rw [← e, add_assoc]

private def fill (c : Chain n m) (r t d : A) (u : Vertex n → H) :
    Vertex n → State A H
  | (0, i) => (r + c.value i • d, r + c.value i • d + t, u (0, i))
  | (1, i) => (r, r + c.value i • d + t, u (1, i))
  | (2, i) => (r + c.value i • d, r + c.value (next i) • d + t, u (2, i))

private theorem fill_ok (c : Chain n m) (r t d : A) (hd : m • d = 0) (u : Vertex n → H) :
    Compatible c (fill c r t d u) := by
  rw [constraints]
  refine ⟨fun _ => rfl, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  · intro i
    simp only [label, fill, neg_add_cancel_left]
  · intro i
    simp only [label, fill, close c d hd]
    rw [← add_assoc r (c.value i • d), add_assoc r, neg_add_cancel_left,
      add_assoc (r + c.value i • d), neg_add_cancel_left]

/-- The free parameters are the anchor row, common diagonal difference,
first row displacement and one independent replica at each vertex. -/
@[no_expose] def solutions (c : Chain n m) :
    {q : Vertex n → State A H // Compatible c q} ≃
      A × A × {d : A // m • d = 0} × (Vertex n → H) where
  toFun q := ((q.val (1, 0)).1, label difference (q.val (0, 0)),
    ⟨offset q.val 0, (recover c q.val q.property).1⟩, fun v => (q.val v).2.2)
  invFun p := ⟨fill c p.1 p.2.1 p.2.2.1.val p.2.2.2,
    fill_ok c _ _ _ p.2.2.1.property _⟩
  left_inv := by
    rintro ⟨q, h⟩
    have val := (recover c q h).2
    obtain ⟨ha, hd, hr, hx, hy, _⟩ := (constraints c q).mp h
    have col (i) := eq_neg_add_iff_add_eq.mp (hd i)
    apply Subtype.ext
    funext ⟨l, i⟩
    have rowVal (j) : (q (1, 0)).1 + c.value j • offset q 0 = (q (0, j)).1 := by
      rw [← val, offset, add_neg_cancel_left]
    match l with
    | 0 => simp only [fill, rowVal, col]
    | 1 =>
      simp only [fill, rowVal, col, hx]
      rw [ha i]
    | 2 =>
      simp only [fill, rowVal, col, hy]
      rw [hr i]
  right_inv := by
    rintro ⟨r, t, ⟨d, hd⟩, u⟩
    simp only [offset, fill, label, c.start, one_nsmul, neg_add_cancel_left]
    congr
    funext ⟨l, i⟩
    match l with
    | 0 | 1 | 2 => rfl

/-- The counted displacement is the right offset from the anchor to the first row. -/
theorem solutions_displacement (c : Chain n m)
    (q : {q : Vertex n → State A H // Compatible c q}) :
    (solutions c q).2.2.1.val = -(q.val (1, 0)).1 + (q.val (0, 0)).1 := by
  unfold solutions
  rfl

variable (A H) [Fintype A] [DecidableEq A] [Fintype H]

open scoped Classical in
private theorem expand (c : Chain n m) :
    contraction c (projection A H) =
      (card (State A H) : ℚ) ^ (3 * n + 1) *
      ((card {q : Vertex n → State A H // Compatible c q} : ℚ) *
      ((card (A × H) : ℚ)⁻¹) ^ card (Edge n)) := by
  rw [card_subtype, ← Finset.sum_boole, Finset.sum_mul]
  unfold contraction
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  simp only [projection, Matrix.of_apply, Finset.prod_ite_zero, Finset.mem_univ, forall_const,
    Finset.prod_const, Finset.card_univ, Compatible]
  split <;> simp_all

variable [Nonempty H]

/-- Closing a star addition chain with final value `m + 1` counts the `m`th roots
of the identity, with no commutativity assumption. -/
theorem contraction_eq (c : Chain n m) :
    contraction c (projection A H) = (card {d : A // m • d = 0} : ℚ) := by
  classical
  rw [expand, card_congr (solutions (A := A) (H := H) c)]
  simp only [State, card_prod, card_fun, (sizes n).1, (sizes n).2, Nat.cast_mul,
    Nat.cast_pow, show 3 * (n + 1) = 3 * n + 3 by omega,
    show 6 * n + 4 = (3 * n + 1) + (3 * n + 1) + 2 by omega, mul_pow, inv_pow, pow_add]
  have ha : (card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hh : (card H : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- With `k = n + 1` steps the doubling tensor counts roots of order dividing
`2 ^ k - 1` using `6 * k - 2` entries on `3 * k` shared indices. -/
theorem doubling_eq (n : ℕ) :
    contraction (doubling n) (projection A H) =
      (card {d : A // (2 ^ (n + 1) - 1 : ℕ) • d = 0} : ℚ) :=
  contraction_eq A H _

theorem seven_eq :
    contraction (doubling 2) (projection A H) = TorsionCost.seven (projection A H) := by
  rw [doubling_eq, TorsionCost.seven_eq]
  rfl

/-- The fourth step separates two tables of order twenty-five via fifteenth roots. -/
theorem fifteen_separation :
    contraction (doubling 3) (projection (ZMod 25) H) = 5 ∧
    contraction (doubling 3) (projection (ZMod 5 × ZMod 5) H) = 25 := by
  have h₁ : card {d : ZMod 25 // 15 • d = 0} = 5 := by decide
  have h₂ : card {d : ZMod 5 × ZMod 5 // 15 • d = 0} = 25 := by decide
  rw [doubling_eq, doubling_eq, show 2 ^ (3 + 1) - 1 = 15 by rfl, h₁, h₂]
  norm_num

end TDCSG.Physics.DoublingTensor

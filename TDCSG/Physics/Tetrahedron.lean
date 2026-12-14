/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# A tetrahedral correlation of three group table projections

The trace of each word depends only on the group order and replication.
Sharing one state index among three entries at each of four vertices recovers
the number of solutions of `d = -d`, including zero. No commutativity is required.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.Tetrahedron

open Fintype

/-- The three parallel classes of a Latin square. -/
inductive Colour
  | row | column | difference
  deriving DecidableEq

open Colour

/-- A table cell with a microscopic replica label. -/
abbrev State (A H : Type*) := A × A × H

variable {A H : Type*} [AddGroup A]

/-- The third label is the unique solution of `row + label = column`. -/
def label : Colour → State A H → A
  | row, x => x.1
  | column, x => x.2.1
  | difference, x => -x.1 + x.2.1

variable (A H) [Fintype A] [Fintype H] [DecidableEq A]

/-- Uniform resampling among states with the specified label unchanged. -/
def projection (i : Colour) : Matrix (State A H) (State A H) ℚ :=
  Matrix.of fun x y ↦ if label i x = label i y then (↑(card (A × H)) : ℚ)⁻¹ else 0

/-- The full average on the microscopic register. -/
def uniform : Matrix (State A H) (State A H) ℚ :=
  Matrix.of fun _ _ ↦ (↑(card (State A H)) : ℚ)⁻¹

/-- The three perfect matchings of the complete graph on four ordered states.
Coincident states are allowed. -/
def contraction {X : Type*} [Fintype X] (P : Colour → Matrix X X ℚ) : ℚ :=
  (card X : ℚ) ^ 2 * ∑ x, ∑ y, ∑ z, ∑ w,
    P row x y * P row z w * P column x z * P column y w *
      P difference x w * P difference y z

/-- Square roots of the identity, including the identity. -/
def roots := card { d : A // d = -d }

variable {A H}

private abbrev Quad (A H : Type*) := State A H × State A H × State A H × State A H

private abbrev compatible (q : Quad A H) : Prop :=
  let (x, y, z, w) := q
  label row x = label row y ∧ label row z = label row w ∧
    label column x = label column z ∧ label column y = label column w ∧
    label difference x = label difference w ∧ label difference y = label difference z

omit [Fintype A] [DecidableEq A] in
/-- If opposite corners agree in the third label, the displacement between
the rows equals its own inverse. The column displacement is then forced. -/
private theorem opposite (r c s t : A) :
    -r + c = -s + t ∧ -r + t = -s + c ↔
      s + -r = -(s + -r) ∧ t = s + -r + c := by
  rw [eq_neg_add_iff_add_eq, ← add_assoc, neg_add_eq_iff_eq_add, ← add_assoc]
  simp only [neg_add_rev, neg_neg]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨add_right_cancel (h.trans h'), h.symm⟩
  · rintro ⟨h, rfl⟩
    exact ⟨rfl, congrArg (· + c) h⟩

private def solutions :
    { q : Quad A H // compatible q } ≃
      State A H × { d : A // d = -d } × H × H × H where
  toFun q := by
    rcases q with ⟨⟨⟨r,c,i⟩,⟨a,t,j⟩,⟨s,b,k⟩,⟨u,v,l⟩⟩, h⟩
    change r = a ∧ s = u ∧ c = b ∧ t = v ∧ -r + c = -u + v ∧ -a + t = -s + b at h
    refine ⟨(r, c, i), ⟨s + -r, ?_⟩, j, k, l⟩
    obtain ⟨rfl, rfl, rfl, rfl, he⟩ := h
    exact ((opposite r c s t).mp he).1
  invFun p := by
    rcases p with ⟨⟨r,c,i⟩,⟨d,hd⟩,j,k,l⟩
    refine ⟨((r,c,i), (r,d+c,j), (d+r,c,k), (d+r,d+c,l)), rfl, rfl, rfl, rfl, ?_⟩
    exact (opposite r c (d+r) (d+c)).mpr (by simpa using hd)
  left_inv := by
    rintro ⟨⟨⟨r,c,i⟩,⟨a,t,j⟩,⟨s,b,k⟩,⟨u,v,l⟩⟩, h⟩
    change r = a ∧ s = u ∧ c = b ∧ t = v ∧ -r + c = -u + v ∧ -a + t = -s + b at h
    obtain ⟨rfl, rfl, rfl, rfl, he⟩ := h
    obtain ⟨_, rfl⟩ := (opposite r c s t).mp he
    apply Subtype.ext
    simp [id]
  right_inv := by
    rintro ⟨⟨r,c,i⟩,⟨d,hd⟩,j,k,l⟩
    simp [id]

variable (A H)

private theorem entry_mul (p q : Prop) [Decidable p] [Decidable q] (a b : ℚ) :
    (if p then a else 0) * (if q then b else 0) = if p ∧ q then a*b else 0 := by
  by_cases h : p <;> by_cases k : q <;> simp [h, k]


private theorem expand :
    contraction (projection A H) =
      (card (State A H) : ℚ) ^ 2 * (card { q : Quad A H // compatible q } : ℚ) *
        ((card (A × H) : ℚ)⁻¹) ^ 6 := by
  let g := fun q : Quad A H ↦ if compatible q then (1 : ℚ) else 0
  have h : (card { q : Quad A H // compatible q } : ℚ) = ∑ q, g q := by
    rw [card_subtype]
    exact (Finset.sum_boole compatible Finset.univ).symm
  have hg : ∑ q, g q = ∑ x, ∑ y, ∑ z, ∑ w, g (x, y, z, w) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro y _
    rw [Fintype.sum_prod_type]
  rw [h, hg, mul_assoc]
  simp only [Finset.sum_mul, contraction, g, compatible, projection,
    Matrix.of_apply, entry_mul, and_assoc, one_mul, pow_succ, pow_zero]
  simp only [ite_mul, zero_mul, one_mul]

variable [Nonempty H]

/-- Evaluation on the actual six entries. Each corner has its own independent
replica, including when several corner cells coincide. -/
theorem contraction_eq : contraction (projection A H) = roots A := by
  rw [expand, card_congr (solutions (A := A) (H := H))]
  simp only [roots, State, card_prod, Nat.cast_mul]
  have ha : (card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hh : (card H : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- The cyclic and Klein four tables are separated at every positive replication. -/
theorem separation : contraction (projection (ZMod 4) H) = 2 ∧
    contraction (projection (ZMod 2 × ZMod 2) H) = 4 := by
  have h₄ : roots (ZMod 4) = 2 := by decide
  have h₂ : roots (ZMod 2 × ZMod 2) = 4 := by decide
  rw [contraction_eq, contraction_eq, h₄, h₂]
  norm_num

section Coordinates

variable (B L : Type*) [AddGroup B] [Finite B] [Finite L]

/-- Any two distinct labels and the replica determine the state. -/
theorem pair_bijective (i j : Colour) (h : i ≠ j) :
    Function.Bijective (fun x : State B L ↦ (label i x, label j x, x.2.2)) := by
  apply Function.Injective.bijective_of_finite
  rintro ⟨r,c,k⟩ ⟨s,t,l⟩ he
  cases i <;> cases j <;> simp_all [label]
  all_goals obtain ⟨h₁, h₂, _⟩ := he; simp_all

/-- Coordinates on a fibre, with the chosen label as the first coordinate. -/
def chart (i : Colour) : Equiv.Perm (State B L) :=
  let j := if i = row then column else row
  Equiv.ofBijective _ (pair_bijective B L i j (by cases i <;> decide))

end Coordinates

omit [Nonempty H] in
private theorem sum_label (i : Colour) (a : A) (f : A → ℚ) :
    (∑ x : State A H, if a = label i x then f (label i x) else 0) =
      (card (A × H) : ℚ) * f a := by
  refine (Fintype.sum_equiv (chart A H i) _ (fun x ↦ if a = x.1 then f x.1 else 0)
    (fun _ ↦ rfl)).trans ?_
  simp [Fintype.sum_prod_type]

/-- Each row has mass one. -/
theorem row_sum (i : Colour) (x : State A H) :
    ∑ y, projection A H i x y = 1 := by
  have hp : (card (A × H) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact (sum_label A H i (label i x) (fun _ ↦ (card (A × H) : ℚ)⁻¹)).trans
    (mul_inv_cancel₀ hp)

/-- Equal marks give the same projection and distinct marks erase both labels. -/
theorem projection_mul (i j : Colour) : projection A H i * projection A H j =
    if i = j then projection A H i else uniform A H := by
  ext x y
  rw [Matrix.mul_apply]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    calc
      _ = ∑ z, projection A H i x z * projection A H i x y := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases he : label i x = label i z <;> simp [projection, he]
      _ = _ := by rw [← Finset.sum_mul, row_sum, one_mul]
  · let s := (card (A × H) : ℚ)⁻¹
    rw [ite_eq_right h]
    refine (Fintype.sum_bijective _ (pair_bijective A H i j h) _
      (fun z ↦ (if label i x = z.1 then s else 0) * (if z.2.1 = label j y then s else 0))
      (fun _ ↦ rfl)).trans ?_
    have ha : (card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hh : (card H : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [Fintype.sum_prod_type]
    simp [uniform, State, s]
    field_simp

/-- One uniform factor is absorbing. -/
theorem projection_mul_uniform (i : Colour) :
    projection A H i * uniform A H = uniform A H := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [uniform, Matrix.of_apply, ← Finset.sum_mul, row_sum, one_mul]

/-- A nonempty word depends only on whether it uses another colour. -/
theorem word [DecidableEq H] (i : Colour) (w : List Colour) :
    ((i :: w).map (projection A H)).prod =
      if ∀ j ∈ w, i = j then projection A H i else uniform A H := by
  induction w generalizing i with
  | nil => simp
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases h : i = j
    · subst j
      simp only [List.forall_mem_cons, true_and, eq_self]
      split <;> simp [projection_mul, projection_mul_uniform]
    · split <;> simp [h, projection_mul, projection_mul_uniform]

/-- The trace of every product, including the empty product. -/
theorem trace_word [DecidableEq H] (w : List Colour) :
    Matrix.trace (w.map (projection A H)).prod =
      match w with
      | [] => (card A : ℚ) ^ 2 * card H
      | i :: v => if ∀ j ∈ v, i = j then (card A : ℚ) else 1 := by
  have ha : (card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hh : (card H : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  cases w with
  | nil => simp [State, Matrix.trace_one, pow_two, mul_assoc]
  | cons i w =>
    rw [word]
    dsimp only
    split <;> simp [Matrix.trace, projection, uniform, State] <;> field_simp

/-- No trace of a word in the three named projections detects the distinction. -/
theorem trace_tie [DecidableEq H] (w : List Colour) :
    Matrix.trace (w.map (projection (ZMod 4) H)).prod =
      Matrix.trace (w.map (projection (ZMod 2 × ZMod 2) H)).prod := by
  rw [trace_word, trace_word]
  simp only [card_prod, ZMod.card, show 2 * 2 = (4 : ℕ) from rfl]

/-- Simultaneous relabelling preserves the scalar. -/
theorem contraction_congr {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y)
    {P : Colour → Matrix X X ℚ} {Q : Colour → Matrix Y Y ℚ}
    (h : ∀ i x y, P i x y = Q i (e x) (e y)) : contraction P = contraction Q := by
  unfold contraction
  rw [card_congr e]
  congr 1
  refine Fintype.sum_equiv e _ _ fun x ↦ ?_
  refine Fintype.sum_equiv e _ _ fun y ↦ ?_
  refine Fintype.sum_equiv e _ _ fun z ↦ ?_
  refine Fintype.sum_equiv e _ _ fun w ↦ ?_
  simp only [h]

/-- The two representations have equal traces on all words, but no simultaneous
permutation of microscopic states intertwines the three projections. -/
theorem no_relabelling :
    ¬ ∃ e : State (ZMod 4) H ≃ State (ZMod 2 × ZMod 2) H, ∀ i x y,
      projection (ZMod 4) H i x y = projection (ZMod 2 × ZMod 2) H i (e x) (e y) := by
  rintro ⟨e, he⟩
  have h := contraction_congr e he
  rw [(separation H).1, (separation H).2] at h
  norm_num at h

end TDCSG.Physics.Tetrahedron

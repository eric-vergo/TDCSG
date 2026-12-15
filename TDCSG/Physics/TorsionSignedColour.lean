/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.TorsionGraphPair

/-!
# Colour counts at sixteen entries

Cycling the colours is a permutation of states. Applying the minor
bound with any chosen colour last forces five entries of that colour.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.TorsionSigned

open Fintype TorsionGraph Tetrahedron.Colour
open Tetrahedron (Colour State projection label)

/-- Cycle the three table labels. -/
def turn : Equiv.Perm Colour where
  toFun
    | row => column
    | column => difference
    | difference => row
  invFun
    | row => difference
    | column => row
    | difference => column
  left_inv k := by cases k <;> rfl
  right_inv k := by cases k <;> rfl

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  (d : E → V × V) (H : Type*) [Fintype H] (t : E → Colour)

/-- The signed gap of the averaged detector, product table minus cyclic. -/
def gap (w : Colour → ℚ) :=
  read d (blend w (projection (ZMod 7 × ZMod 7) H)) -
  read d (blend w (projection (ZMod 49) H))

/-- The coefficient before combining different colourings. -/
def coeff :=
  contraction (colour d t) (projection (ZMod 7 × ZMod 7) H) -
  contraction (colour d t) (projection (ZMod 49) H)

theorem coeff_nonneg : 0 ≤ coeff d H t :=
  sub_nonneg.mpr (contraction_le _ _ 7)

variable (A : Type*) [AddCommGroup A] [Fintype A] [DecidableEq A]

private def spin : Equiv.Perm (State A H) where
  toFun x := (-x.1 + x.2.1, -x.1, x.2.2)
  invFun x := (-x.2.1, x.1 - x.2.1, x.2.2)
  left_inv x := by simp [sub_eq_add_neg, add_comm]
  right_inv x := by simp [sub_eq_add_neg, add_left_comm]

private theorem entry_turn (k : Colour) (x y : State A H) :
    projection A H (turn k) (spin H A x) (spin H A y) = projection A H k x y := by
  have hd (z : State A H) : label difference (spin H A z) = -z.2.1 := by
    change -(-z.1 + z.2.1) + -z.1 = _
    abel
  cases k
  · change projection A H column _ _ = _
    simp [projection, spin, label]
  · change projection A H difference _ _ = _
    simp only [projection, Matrix.of_apply, hd, neg_inj]
    rfl
  · change projection A H row _ _ = _
    simp [projection, spin, label]

private theorem contraction_turn :
    contraction (colour d (turn ∘ t)) (projection A H) =
    contraction (colour d t) (projection A H) := by
  unfold contraction
  congr 1
  symm
  apply Fintype.sum_equiv (Equiv.piCongrRight fun _ => spin H A)
  exact fun _ => Finset.prod_congr rfl fun _ _ => (entry_turn _ _ _ _ _).symm

/-- The coloured gap is invariant under cycling all labels together. -/
theorem coeff_turn : coeff d H (turn ∘ t) = coeff d H t := by
  rw [coeff, coeff, contraction_turn, contraction_turn]

/-- Number of factors of a given colour. -/
def count (k : Colour) := (Finset.univ.filter fun e => t e = k).card

theorem count_total : count t row + count t column + count t difference = card E := by
  have h (k : Colour) : count t k = ∑ e, if t e = k then 1 else 0 := by simp [count]
  rw [h, h, h, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  trans ∑ _ : E, (1 : ℕ)
  · exact Finset.sum_congr rfl fun e _ => by cases t e <;> simp
  simp

variable [Nonempty H]

private theorem five_difference (h : coeff d H t ≠ 0) : 5 ≤ count t difference := by
  classical
  obtain ⟨s, y, hs, _, ho, _⟩ := support (colour d t) H (p := 7)
    (fun he => h (sub_eq_zero.mpr he.symm))
  obtain ⟨r, hr, hc, _⟩ := DoublingMinor.rank_witness _ _ _ ho (by decide) (onto _ _)
  have hf := forest s (colour d t) difference
  rw [Nat.card_eq_fintype_card] at hf
  rw [card_coe] at hc
  have hsmall : ∀ i : Fin 5, Nat.choose i.val (i.val / 2) < 7 := by decide
  have hlarge : 5 ≤ r := by
    by_contra! he
    exact (hsmall ⟨r, he⟩).not_ge hr
  exact hlarge.trans (Nat.add_le_add_iff_right.mp (hc.trans hf))

/-- Every contributing colouring needs at least five factors of each colour. -/
theorem five (h : coeff d H t ≠ 0) (k : Colour) : 5 ≤ count t k := by
  have hd := five_difference d H t h
  have hc := five_difference d H (turn ∘ t) (by rw [coeff_turn]; exact h)
  have hr := five_difference d H (turn ∘ turn ∘ t) (by rw [coeff_turn, coeff_turn]; exact h)
  have h₁ (k : Colour) : turn k = difference ↔ k = column :=
    turn.injective.eq_iff (a := k) (b := column)
  have h₂ (k : Colour) : turn k = column ↔ k = row :=
    turn.injective.eq_iff (a := k) (b := row)
  simp only [count, Function.comp_apply, h₁, h₂] at hc hr
  cases k
  · exact hr
  · exact hc
  · exact hd

/-- Exactly one colour occurs six times. -/
theorem shape (he : card E = 16) (h : coeff d H t ≠ 0) :
    ∃ k, ∀ l, count t l = if l = k then 6 else 5 := by
  have hr := five d H t h row
  have hc := five d H t h column
  have hd := five d H t h difference
  have := count_total t
  by_cases h₁ : count t row = 6
  · exact ⟨row, fun l => by cases l <;> simp <;> omega⟩
  by_cases h₂ : count t column = 6
  · exact ⟨column, fun l => by cases l <;> simp <;> omega⟩
  exact ⟨difference, fun l => by cases l <;> simp <;> omega⟩

end TDCSG.Physics.TorsionSigned

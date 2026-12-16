/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RimDeletionPacking

/-!
# The two rim languages and local insertion costs
-/

@[expose] public section

namespace TDCSG.Smoothing.Horseshoe.Rim.Deletion

variable {α : Type} {m : ℕ}

/-- Side, incoming mark and outgoing mark. -/
abbrev Letter (α : Type) := Bool × α × α

/-- The observed symbol at a full-word time. -/
noncomputable def letter (f : Option Bool → α) (p : Itinerary) (i : ℕ) : Letter α :=
  (upper p ↑(2 * i), f (mark p (↑(2 * i) - 1)), f (mark p ↑(2 * i)))

/-- The intact observation record. -/
noncomputable def record (f : Option Bool → α) (p : Itinerary) (n : ℕ) : List (Letter α) :=
  List.ofFn (fun i : Fin n ↦ letter f p i.val)

@[simp] theorem length_record (f : Option Bool → α) (p : Itinerary) (n : ℕ) :
    (record f p n).length = n := List.length_ofFn

variable [DecidableEq α] (f : Option Bool → α)

/-- A link between consecutive observations with no time lost. -/
abbrev Next (a b : Letter α) : Prop :=
  (a.2.2, b.2.1, a.1 ^^ b.1) ∈ links f false

private theorem upper_step (p : Itinerary) (j : ℤ) :
    upper p (j + 1) = (upper p j ^^ (mark p j).isNone) := by
  rcases p.property j with ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ <;>
    norm_num [upper, mark, a, b]

theorem next_letter (p : Itinerary) (i : ℕ) : Next f (letter f p i) (letter f p (i + 1)) := by
  let j : ℤ := ↑(2 * i)
  refine Finset.mem_image.mpr ⟨(mark p j, mark p (j + 1), false), Finset.mem_univ _, ?_⟩
  have h : (↑(2 * (i + 1)) : ℤ) = j + 1 + 1 := by unfold j; omega
  simp [letter, h, upper_step, j]

theorem record_chain (p : Itinerary) (n : ℕ) : (record f p n).IsChain (Next f) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [record, List.getElem_ofFn]
  exact next_letter f p i

private def middle (a b : Letter Bool) : Prop :=
  a.2.2 = true → b.2.1 = true → a.1 = b.1

private def fine (a b : Letter (Option Bool)) : Prop :=
  (a.1 ^^ a.2.2.isNone) = (b.1 ^^ b.2.1.isNone)

private instance : DecidableRel middle := fun a b ↦ by unfold middle; infer_instance
private instance : DecidableRel fine := fun a b ↦ by unfold fine; infer_instance

theorem choices_middle : Choices (Next largeStay) 5 4 6 := by
  have he : ∀ a b, Next largeStay a b ↔ middle a b := by decide
  constructor
  · simp only [he]; decide
  · simp only [he]; decide
  · simp only [he]; decide

set_option maxHeartbeats 1000000 in
-- Check all 18² adjacent pairs with 18 possible intermediary symbols.
theorem choices_fine : Choices (Next id) 8 4 9 := by
  have he : ∀ a b, Next id a b ↔ fine a b := by decide
  constructor
  · simp only [he]; decide
  · simp only [he]; decide
  · simp only [he]; decide

private abbrev PathOf (m : ℕ) :=
  {z : List (Letter α) // z.length = m + 1 ∧ z.IsChain (Next f)}

private def atIndex (z : PathOf f m) (i : ℕ) (h : i ≤ m) : Letter α :=
  z.val[i]'(by rw [z.property.1]; omega)

private def compress (z : PathOf f m) : Letter α × (Fin m → ↥(links f false)) :=
  (((atIndex f z 0 (Nat.zero_le _)).1, (atIndex f z 0 (Nat.zero_le _)).2.1,
    (atIndex f z m le_rfl).2.2),
    fun i ↦ ⟨((atIndex f z i i.isLt.le).2.2, (atIndex f z (i.val + 1) i.isLt).2.1,
      (atIndex f z i i.isLt.le).1 ^^ (atIndex f z (i.val + 1) i.isLt).1),
      List.isChain_iff_getElem.mp z.property.2 i (by rw [z.property.1]; omega)⟩)

private theorem compress_injective : Function.Injective (compress f (m := m)) := by
  intro x y h
  simp only [compress, Prod.mk.injEq, funext_iff] at h
  have hl (i : ℕ) (hi : i ≤ m) :
      (atIndex f x i hi).1 = (atIndex f y i hi).1 ∧
      (atIndex f x i hi).2.1 = (atIndex f y i hi).2.1 := by
    induction i with
    | zero => exact ⟨h.1.1, h.1.2.1⟩
    | succ i ih =>
      have h' := congrArg Subtype.val (h.2 ⟨i, hi⟩)
      simp only [Prod.mk.injEq] at h'
      rw [(ih (by omega)).1] at h'
      exact ⟨Bool.xor_right_inj.mp h'.2.2, h'.2.1⟩
  apply Subtype.ext
  apply List.ext_getElem (x.property.1.trans y.property.1.symm)
  intro i hx _
  have hi : i ≤ m := by rw [x.property.1] at hx; omega
  refine Prod.ext (hl i hi).1 (Prod.ext (hl i hi).2 ?_)
  rcases hi.eq_or_lt with rfl | hi
  · exact h.1.2.2
  · exact congrArg (fun a : ↥(links f false) ↦ a.val.1) (h.2 ⟨i, hi⟩)

variable [Fintype α]

/-- Count the two outside marks, first side and one link for each inner boundary. -/
theorem chain_bound (B : Finset (List (Letter α)))
    (hB : ∀ z ∈ B, z.length = m + 1 ∧ z.IsChain (Next f)) :
    B.card ≤ Fintype.card (Letter α) * (links f false).card ^ m := by
  let g := fun z : B ↦ compress f (m := m) ⟨z.val, hB _ z.property⟩
  have hi : Function.Injective g := fun _ _ h ↦ Subtype.ext
    (congrArg (fun z : PathOf f m ↦ z.val) (compress_injective f h))
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective g hi

end TDCSG.Smoothing.Horseshoe.Rim.Deletion

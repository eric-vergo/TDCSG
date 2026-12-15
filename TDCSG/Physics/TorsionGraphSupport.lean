/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.TorsionGraphReadout

/-!
# Restricting to the support of a relation

Remove the vertices carrying zero weight modulo the base, but preserve
all component identifications through them. One anchor bit per surviving
component and one bit per original edge encode arbitrary support bits.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.TorsionGraph

open Finset Fintype Tetrahedron Tetrahedron.Colour DoublingMinor

variable {V E α β γ : Type*} (s : Finset V) (a : V → α)

/-- The labels actually attained on the support. -/
abbrev Active := Set.range (fun i : s => a i.val)

/-- Restrict a partition and discard empty blocks. -/
def restrict : s → Active s a := Set.rangeFactorization _

theorem onto : Function.Surjective (restrict s a) := Set.rangeFactorization_surjective

variable [DecidableEq V]

private def extend {A : Type*} [Zero A] (x : s → A) (i : V) : A :=
  if h : i ∈ s then x ⟨i, h⟩ else 0

private theorem extend_mem {A : Type*} [Zero A] (x : s → A) (i : s) :
    extend s x i.val = x i := by simp [extend, i.property]

variable [Fintype V] [DecidableEq α]

private theorem block_extend (x : s → ℤ) (j : α) :
    block a (extend s x) j = ∑ i : s, if j = a i.val then x i else 0 := by
  unfold block
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ s)]
  have he (i : {i // i ∉ s}) : extend s x i.val = 0 := by simp [extend, i.property]
  simp only [he, ite_self, sum_const_zero, add_zero]
  refine Finset.sum_congr (by ext; simp) ?_
  intro i _
  rw [extend_mem]

private theorem block_active (x : s → ℤ) (j : Active s a) :
    block a (extend s x) j.val = block (restrict s a) x j := by
  rw [block_extend, block]
  congr 1
  funext i
  simp only [← Subtype.val_inj]
  rfl

private theorem extend_zero (x : s → ℤ) (hx : block (restrict s a) x = 0) :
    block a (extend s x) = 0 := by
  funext j
  by_cases h : j ∈ Active s a
  · exact (block_active s a x ⟨j, h⟩).trans (congrFun hx _)
  rw [block_extend]
  exact sum_eq_zero fun i _ => ite_eq_right (fun he => h ⟨i, he.symm⟩)

variable {p : ℕ} {y : V → ℤ}

omit [DecidableEq V] in
private theorem restrict_dvd (hs : ∀ i, i ∈ s ↔ ¬(p : ℤ) ∣ y i)
    (h : ∀ j, (p : ℤ) ∣ block a y j) (j : Active s a) :
    (p : ℤ) ∣ block (restrict s a) (fun i => y i.val) j := by
  classical
  rw [← block_active, ← dvd_sub_left (h j.val)]
  unfold block
  rw [← sum_sub_distrib]
  refine dvd_sum fun i _ => ?_
  by_cases hi : i ∈ s
  · simp [extend, hi]
  simp only [extend, hi, ↓reduceDIte, ite_self, zero_sub, dvd_neg]
  split
  · exact not_not.mp (mt (hs i).mpr hi)
  · exact dvd_zero _

variable [DecidableEq β] [DecidableEq γ] (b : V → β) (c : V → γ)

omit [DecidableEq V] in
/-- An integral lift on the support would extend by zero. -/
theorem restrict_obstruction (hs : ∀ i, i ∈ s ↔ ¬(p : ℤ) ∣ y i)
    (h : Obstruction a b c p y) :
    Obstruction (restrict s a) (restrict s b) (restrict s c) p (fun i => y i.val) := by
  classical
  refine ⟨restrict_dvd s a hs h.first, restrict_dvd s b hs h.second,
    restrict_dvd s c hs h.third, ?_⟩
  rintro ⟨z, hz, ha, hb, hc⟩
  refine h.noLift ⟨extend s z, ?_, extend_zero s a z ha, extend_zero s b z hb,
    extend_zero s c z hc⟩
  intro i
  by_cases hi : i ∈ s
  · simpa [extend, hi] using hz ⟨i, hi⟩
  simpa [extend, hi] using not_not.mp (mt (hs i).mpr hi)

variable (g : E → Colour × V × V) (k : Colour)

omit [Fintype V] [DecidableEq V] in
/-- A bit on each edge and a bit on one supported vertex in each surviving
component determine all bits on the support. -/
theorem forest [Fintype E] :
    s.card ≤ #{e | (g e).1 = k} + Nat.card (Active s (part g k)) := by
  classical
  let root := Function.surjInv (onto s (part g k))
  let code (x : s → ZMod 2) :=
    ((fun e : {e // (g e).1 = k} =>
      extend s x (g e.val).2.1 - extend s x (g e.val).2.2), x ∘ root)
  have hinj : Function.Injective code := by
    intro x y he
    let d (i) := extend s x i - extend s y i
    have hd (i j) (h : Adj g k i j) : d i = d j := by
      obtain ⟨e, he'⟩ := h
      have hxy := congrFun (congrArg Prod.fst he) ⟨e, by simp [he']⟩
      change extend s x (g e).2.1 - extend s x (g e).2.2 =
        extend s y (g e).2.1 - extend s y (g e).2.2 at hxy
      rw [he'] at hxy
      change extend s x i - extend s x j = extend s y i - extend s y j at hxy
      unfold d
      rw [sub_eq_sub_iff_add_eq_add, add_comm (extend s x j)]
      exact sub_eq_sub_iff_add_eq_add.mp hxy
    funext i
    let j := root (restrict s (part g k) i)
    have hj : part g k j.val = part g k i.val :=
      congrArg Subtype.val (Function.rightInverse_surjInv (onto s (part g k)) _)
    have hz : d j.val = d i.val := congrArg (Quot.lift d hd) hj
    have heq : x j = y j := congrFun (congrArg Prod.snd he) _
    simp only [d, extend_mem, heq, sub_self] at hz
    exact sub_eq_zero.mp hz.symm
  have hc := Nat.card_le_card_of_injective code hinj
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fun,
    Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card, ← pow_add,
    Nat.pow_le_pow_iff_right (by decide), Nat.card_eq_fintype_card (α := s),
    Fintype.card_coe, Nat.card_eq_fintype_card (α := {e // (g e).1 = k}),
    Fintype.card_subtype] at hc
  exact hc

omit [Fintype V] [DecidableEq V] in
/-- Charge the three forests to disjoint sets of original entries. -/
theorem budget [Fintype E] :
    3 * s.card ≤ card E + Nat.card (Active s (part g row)) +
      Nat.card (Active s (part g column)) + Nat.card (Active s (part g difference)) := by
  have h : #{e | (g e).1 = row} + #{e | (g e).1 = column} +
      #{e | (g e).1 = difference} = card E := by
    have he (k : Colour) : #{e | (g e).1 = k} = ∑ e, if (g e).1 = k then 1 else 0 :=
      by simp
    rw [he, he, he, ← sum_add_distrib, ← sum_add_distrib]
    trans ∑ _ : E, (1 : ℕ)
    · exact Finset.sum_congr rfl fun e _ => by cases (g e).1 <;> simp
    simp
  have := forest s g row
  have := forest s g column
  have := forest s g difference
  omega

end TDCSG.Physics.TorsionGraph

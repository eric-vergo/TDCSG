/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.Shared
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Coset.Card

/-!
# The state count of an abelian code

For a pair of jointly injective projections, quotient by the sum of their kernels.
Each state labels a rectangle of ones; the rectangles have disjoint rows and columns.
-/

@[expose] public section

namespace TDCSG.Tensor

noncomputable section

namespace Code

variable {C X Y R : Type*} [AddCommGroup C] [AddCommGroup X] [AddCommGroup Y]
  (f : C →+ X) (g : C →+ Y)

/-- Codewords differing by a sum of one-sided words have the same state. -/
abbrev State := C ⧸ (g.ker ⊔ f.ker)

private def state : C →+ State f g := QuotientAddGroup.mk' _

private def rep : State f g → C :=
  Function.surjInv (QuotientAddGroup.mk'_surjective (g.ker ⊔ f.ker))

private theorem state_rep (k : State f g) : state f g (rep f g k) = k :=
  Function.surjInv_eq _ _

private theorem state_zero {c : C} : state f g c = 0 ↔ c ∈ g.ker ⊔ f.ker := by
  rw [← AddMonoidHom.mem_ker, state, QuotientAddGroup.ker_mk']

private theorem state_add_left (a : g.ker) (k : State f g) :
    state f g (a + rep f g k) = k := by
  rw [map_add, state_rep,
    (state_zero f g).mpr ((show g.ker ≤ g.ker ⊔ f.ker from le_sup_left) a.2), zero_add]

private theorem state_add_right (b : f.ker) (k : State f g) :
    state f g (b + rep f g k) = k := by
  rw [map_add, state_rep,
    (state_zero f g).mpr ((show f.ker ≤ g.ker ⊔ f.ker from le_sup_right) b.2), zero_add]

private theorem decompose (c : C) :
    ∃ a : g.ker, ∃ b : f.ker, ∃ k : State f g, (a : C) + (b : C) + rep f g k = c := by
  have h : c - rep f g (state f g c) ∈ g.ker ⊔ f.ker :=
    (state_zero f g).mp (by rw [map_sub, state_rep, sub_self])
  obtain ⟨a,ha,b,hb,he⟩ := AddSubgroup.mem_sup.mp h
  exact ⟨⟨a,ha⟩, ⟨b,hb⟩, state f g c, sub_eq_iff_eq_add.mp he.symm |>.symm⟩

private def row (u : X) (v : g.ker × State f g) := u + f (v.1 + rep f g v.2)
private def col (v : Y) (w : f.ker × State f g) := v + g (w.1 + rep f g w.2)

variable (hi : ∀ c d, f c = f d → g c = g d → c = d)
include hi

private theorem row_injective (u : X) : Function.Injective (row f g u) := by
  rintro ⟨a,k⟩ ⟨b,l⟩ h
  have he : f (a + rep f g k) = f (b + rep f g l) := add_left_cancel h
  have hz := (state_zero f g).mpr ((show f.ker ≤ g.ker ⊔ f.ker from le_sup_right) (show
      (a + rep f g k) - (b + rep f g l) ∈ f.ker by
    rw [AddMonoidHom.mem_ker, map_sub, he, sub_self]))
  rw [map_sub, state_add_left, state_add_left, sub_eq_zero] at hz
  subst l
  have ha := hi a b (add_right_cancel (by simpa only [map_add] using he :
    f a + f (rep f g k) = f b + f (rep f g k)))
    ((AddMonoidHom.mem_ker.mp a.2).trans (AddMonoidHom.mem_ker.mp b.2).symm)
  rw [Subtype.ext ha]

private theorem col_injective (v : Y) : Function.Injective (col f g v) := by
  rintro ⟨a,k⟩ ⟨b,l⟩ h
  have he : g (a + rep f g k) = g (b + rep f g l) := add_left_cancel h
  have hz := (state_zero f g).mpr ((show g.ker ≤ g.ker ⊔ f.ker from le_sup_left) (show
      (a + rep f g k) - (b + rep f g l) ∈ g.ker by
    rw [AddMonoidHom.mem_ker, map_sub, he, sub_self]))
  rw [map_sub, state_add_right, state_add_right, sub_eq_zero] at hz
  subst l
  have ha := hi a b ((AddMonoidHom.mem_ker.mp a.2).trans (AddMonoidHom.mem_ker.mp b.2).symm)
    (add_right_cancel (by simpa only [map_add] using he :
    g a + g (rep f g k) = g b + g (rep f g k)))
  rw [Subtype.ext ha]

private theorem card_range :
    Nat.card f.range = Nat.card g.ker * Nat.card (State f g) := by
  let e : g.ker × State f g → f.range := fun p ↦ f.rangeRestrict (p.1 + rep f g p.2)
  have hi' : Function.Injective e := by
    intro i j h
    apply row_injective f g hi 0
    exact congrArg (fun t : f.range ↦ (0 : X) + t) h
  have hs : Function.Surjective e := by
    rintro ⟨x,c,rfl⟩
    obtain ⟨a,b,k,rfl⟩ := decompose f g c
    refine ⟨(a,k), Subtype.ext ?_⟩
    change f (a + rep f g k) = f ((a : C) + b + rep f g k)
    rw [map_add, map_add f ((a : C) + b), map_add, AddMonoidHom.mem_ker.mp b.2, add_zero]
  rw [← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective e ⟨hi', hs⟩).symm

/-- Cardinal form of the cut-rank formula for a translated linear relation. -/
theorem rank_mul_card [Finite C] [Fintype Y] [Field R] (T : Matrix X Y R) (u : X) (v : Y)
    (ho : ∀ c, T (u + f c) (v + g c) = 1)
    (hs : ∀ x y, T x y ≠ 0 → ∃ c, u + f c = x ∧ v + g c = y) :
    T.rank * Nat.card C = Nat.card f.range * Nat.card g.range := by
  classical
  let := Fintype.ofFinite (State f g)
  have H : Blocks T (row f g u) (col f g v) := by
    refine ⟨row_injective f g hi u, col_injective f g hi v, ?_, ?_⟩
    · intro a b k
      simpa only [row, col, map_add, AddMonoidHom.mem_ker.mp b.2,
        AddMonoidHom.mem_ker.mp a.2, add_zero, zero_add] using ho ((a : C) + b + rep f g k)
    · intro x y h
      obtain ⟨c,rfl,rfl⟩ := hs _ _ h
      obtain ⟨a,b,k,rfl⟩ := decompose f g c
      exact ⟨a,b,k, by simp [row, AddMonoidHom.mem_ker.mp b.2],
        by simp [col, AddMonoidHom.mem_ker.mp a.2]⟩
  rw [H.rank, ← Nat.card_eq_fintype_card, card_range f g hi,
    g.ker.card_eq_card_quotient_mul_card_addSubgroup,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange g).toEquiv]
  ac_rfl

end Code

variable {F : Type*} {D : F → Type*} [∀ x, AddCommGroup (D x)]
    (C : AddSubgroup (∀ x, D x)) (d : ∀ x, D x)

open Classical in
/-- The complex coordinate tensor of a translated subgroup. -/
def codeTensor (a : ∀ x, D x) : ℂ := if a - d ∈ C then 1 else 0

/-- Projection of codewords to a subset of the coordinates. -/
def projection (U : Set F) : C →+ (∀ x : U, D x) where
  toFun c x := c.val x
  map_zero' := rfl
  map_add' _ _ := rfl

open Classical in
/-- The rank depends only on the sizes of the code and its two projections. -/
theorem rank_codeTensor [Fintype F] [∀ x, Fintype (D x)] (U : Set F) :
    (flatten (codeTensor C d) U).rank * Nat.card C =
      Nat.card (projection C U).range * Nat.card (projection C Uᶜ).range := by
  refine Code.rank_mul_card (projection C U) (projection C Uᶜ) ?_ _
    (fun x ↦ d x.val) (fun x ↦ d x.val) ?_ ?_
  · intro c e h h'
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ U
    · exact congrFun h ⟨x,hx⟩
    · exact congrFun h' ⟨x,hx⟩
  · intro c
    apply ite_eq_left
    convert c.2 using 1
    funext x
    by_cases hx : x ∈ U <;> simp [merge, projection, hx]
  · intro a b h
    simp only [flatten, Matrix.of_apply, codeTensor, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not] at h
    refine ⟨⟨_,h⟩, ?_, ?_⟩
    · funext x
      simp [projection, merge]
    · funext x
      simp [projection, merge, show x.val ∉ U from x.2]

end

end TDCSG.Tensor

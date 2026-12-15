/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Combinatorics.Tiling.Tile
public import Mathlib.GroupTheory.Index

/-!
# Markings of a placed tile

At one prototile index, the markings with prescribed geometric support form a coset space.
The symmetry subgroup need not be normal in the stabilizer of the support.
-/

@[expose] public section

namespace TDCSG.Tiling.Marking

open DiscreteTiling
open scoped Pointwise

variable {G X ι : Type*} [Group G] [MulAction G X] (ps : Protoset G X ι) (i : ι) (g : G)

/-- After placing a prototile by `g`, varying its marking identifies two stabilizer elements
precisely when they belong to the same left coset of the specified symmetries. -/
theorem placed_eq_iff (a b : MulAction.stabilizer G (ps i : Set X)) :
    (⟨i, g * (a : G)⟩ : PlacedTile ps) = ⟨i, g * (b : G)⟩ ↔
      (a : _ ⧸ (ps i).symmetries) = b := by
  simp only [PlacedTile.mk.injEq, heq_eq_eq, true_and, QuotientGroup.eq, mul_inv_rev,
    mul_assoc, inv_mul_cancel_left]
  exact Subgroup.mem_map_iff_mem (MulAction.stabilizer G (ps i : Set X)).subtype_injective
    (x := a⁻¹ * b) (K := (ps i).symmetries)

/-- Place the coset of a marking at the image of the prototile under `g`. -/
def place (q : MulAction.stabilizer G (ps i : Set X) ⧸ (ps i).symmetries) :
    {t : PlacedTile ps // t.index = i ∧ (t : Set X) = g • (ps i : Set X)} :=
  Quotient.liftOn' q (fun a ↦ ⟨⟨i, g * (a : G)⟩, rfl, by
    rw [PlacedTile.coe_mk_coe, mul_smul, MulAction.mem_stabilizer_iff.mp a.property]⟩)
    fun a b h ↦ Subtype.ext ((placed_eq_iff ps i g a b).mpr (Quotient.sound h))

/-- A choice of motion `g` identifies the markings at its image of prototile `i` with cosets
of the allowed symmetries in the full stabilizer. The index is retained even if two
prototiles have identical carriers. -/
noncomputable def equiv :
    (MulAction.stabilizer G (ps i : Set X) ⧸ (ps i).symmetries) ≃
      {t : PlacedTile ps // t.index = i ∧ (t : Set X) = g • (ps i : Set X)} := by
  refine Equiv.ofBijective (place ps i g) ⟨?_, ?_⟩
  · intro x y
    induction x using QuotientGroup.induction_on with | _ a =>
    induction y using QuotientGroup.induction_on with | _ b =>
    exact fun h ↦ (placed_eq_iff ps i g a b).mp (congrArg Subtype.val h)
  · rintro ⟨⟨j, q⟩, hij, hq⟩
    change j = i at hij
    subst j
    induction q using QuotientGroup.induction_on with | _ x =>
    have hx : g⁻¹ * x ∈ MulAction.stabilizer G (ps i : Set X) := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
      exact hq
    refine ⟨↑(⟨g⁻¹ * x, hx⟩ : MulAction.stabilizer G (ps i : Set X)), Subtype.ext ?_⟩
    change (⟨i, g * (g⁻¹ * x)⟩ : PlacedTile ps) = ⟨i, x⟩
    rw [mul_inv_cancel_left]

@[simp] theorem equiv_apply (a : MulAction.stabilizer G (ps i : Set X)) :
    (equiv ps i g a).val = ⟨i, g * (a : G)⟩ := rfl

/-- When only the support is fixed, the fibre splits into disjoint parts by prototile index. -/
def supportEquiv (s : Set X) :
    {u : PlacedTile ps // (u : Set X) = s} ≃
      Σ j : ι, {u : PlacedTile ps // u.index = j ∧ (u : Set X) = s} where
  toFun u := ⟨u.val.index, u.val, rfl, u.property⟩
  invFun v := ⟨v.2.val, v.2.property.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨_, u, rfl, h⟩
    rfl

variable (ι) in
/-- Repeating one prototile at every index multiplies the marking count by the number of
indices. The two factors count labels and symmetry cosets respectively. As with `Nat.card`,
an infinite fibre has count zero. -/
theorem card_const (p : Prototile G X) :
    Nat.card {u : PlacedTile (⟨fun _ : ι ↦ p⟩ : Protoset G X ι) //
      (u : Set X) = g • (p : Set X)} = Nat.card ι * p.symmetries.index := by
  let qs : Protoset G X ι := ⟨fun _ ↦ p⟩
  let e := (supportEquiv qs (g • (p : Set X))).trans
    (Equiv.sigmaCongrRight fun j ↦ (equiv qs j g).symm)
  let e' := e.trans (Equiv.sigmaEquivProd ι (MulAction.stabilizer G (p : Set X) ⧸ p.symmetries))
  exact (Nat.card_congr e').trans (Nat.card_prod _ _)

variable {ps}

/-- The number of markings at a fixed index and support is the subgroup index.
Both `Nat.card` and `Subgroup.index` give zero in the infinite case. -/
theorem card_fibre (t : PlacedTile ps) :
    Nat.card {u : PlacedTile ps // u.index = t.index ∧ (u : Set X) = (t : Set X)} =
      (ps t.index).symmetries.index := by
  induction t using PlacedTile.induction_on with | _ i g =>
  exact (Nat.card_congr (equiv ps i g).symm).trans (Subgroup.index_eq_card _).symm

/-- The support and index determine the placed tile exactly when the entire stabilizer
counts as symmetries. -/
theorem unique_iff (t : PlacedTile ps) :
    (∀ u : PlacedTile ps, u.index = t.index → (u : Set X) = (t : Set X) → u = t) ↔
      (ps t.index).symmetries = ⊤ := by
  rw [← Subgroup.index_eq_one, ← card_fibre t, Nat.card_eq_one_iff_exists]
  constructor
  · intro h
    exact ⟨⟨t, rfl, rfl⟩, fun u ↦ Subtype.ext (h u.val u.property.1 u.property.2)⟩
  · rintro ⟨x, hx⟩ u hi hu
    exact congrArg Subtype.val ((hx ⟨u, hi, hu⟩).trans (hx ⟨t, rfl, rfl⟩).symm)

end TDCSG.Tiling.Marking

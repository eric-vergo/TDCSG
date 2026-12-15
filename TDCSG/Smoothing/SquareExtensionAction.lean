/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.SquareExtensionPosition

/-!
# Coordinate changes and counts for the square lift

A site-dependent change of phase leaves a quarter-turn vector whose sum is prescribed by sign.
-/

public section

namespace TDCSG.Smoothing.SquareExtension

open SquareLift
open scoped BigOperators

theorem double_add (a b : Fin 4) : double (a + b) = double a + double b := by
  revert a b
  decide +kernel

private def doubleHom : Fin 4 →+ Fin 8 where
  toFun := double
  map_zero' := rfl
  map_add' := double_add

/-- View the site colour as zero or one eighth-turn tick. -/
@[expose] def colorTick (i : Site) : Fin 8 := Fin.ofNat 8 (color i).val

private theorem parity_colorTick (i : Site) : parity (colorTick i) = color i := by
  revert i
  decide +kernel

/-- The prescribed total in quarter-turn rather than eighth-turn ticks. -/
@[expose] def signQuarter (p : Equiv.Perm Site) : Fin 4 := if Equiv.Perm.sign p = 1 then 0 else 2

private theorem double_signQuarter (p : Equiv.Perm Site) :
    double (signQuarter p) = signTotal p := by
  by_cases h : Equiv.Perm.sign p = 1 <;> simp [signQuarter, signTotal, h] <;> rfl

/-- Restore the original eighth-turn tick coordinates from the quarter-turn vector. -/
@[expose] def restore (p : Equiv.Perm Site) (q : Site → Fin 4) (i : Site) : Fin 8 :=
  colorTick (p i) - colorTick i + double (q i)

private theorem sum_restore (p : Equiv.Perm Site) (q : Site → Fin 4) :
    ∑ i, restore p q i = double (∑ i, q i) := by
  simp only [restore, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Equiv.sum_comp p colorTick, sub_self, zero_add]
  exact (map_sum doubleHom q Finset.univ).symm

/-- After the colour change, the only restriction is a sum in the quarter-turn group. -/
theorem compatible_iff_exists_quarter (p : Equiv.Perm Site) (t : Site → Fin 8) :
    Compatible p t ↔
      ∃ q : Site → Fin 4, (∑ i, q i) = signQuarter p ∧ restore p q = t := by
  constructor
  · intro ⟨hp, hs⟩
    have hd (i : Site) : parity (t i - (colorTick (p i) - colorTick i)) = 0 := by
      rw [parity_sub, parity_sub, parity_colorTick, parity_colorTick, hp, sub_self]
    choose q hq using fun i ↦ (exists_double_iff _).mpr (hd i)
    have ht : restore p q = t := by
      funext i
      rw [restore, hq, add_comm, sub_add_cancel]
    refine ⟨q, double_injective ?_, ht⟩
    rw [← sum_restore, ht, hs, double_signQuarter]
  · rintro ⟨q, hq, rfl⟩
    constructor
    · intro i
      simp only [restore, parity_add, parity_double, add_zero, parity_sub, parity_colorTick]
    · rw [sum_restore, hq, double_signQuarter]

/-- Restoring the colour offsets does not identify two distinct vectors. -/
theorem restore_injective (p : Equiv.Perm Site) : Function.Injective (restore p) := by
  intro q r h
  funext i
  exact double_injective (add_left_cancel (congrFun h i))

/-- Any five quarter-turn coordinates determine the last one and hence the full lift. -/
noncomputable def fibreEquiv (p : positions) : (Fin 5 → Fin 4) ≃ Fibre p.val := by
  let extend (e : Fin 5 → Fin 4) : Site → Fin 4 := Fin.snoc e (signQuarter p.val - ∑ j, e j)
  have hsum (e) : ∑ i, extend e i = signQuarter p.val := by
    simp only [Fin.sum_univ_castSucc, extend, Fin.snoc_castSucc, Fin.snoc_last]
    abel
  let f (e : Fin 5 → Fin 4) : Fibre p.val :=
    ⟨restore p.val (extend e), (mem_range_row_iff _ _).mpr
      ⟨p.property, (compatible_iff_exists_quarter _ _).mpr ⟨extend e, hsum e, rfl⟩⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro e g h
    have he := restore_injective p.val (congrArg Subtype.val h)
    funext j
    simpa only [extend, Fin.snoc_castSucc] using congrFun he j.castSucc
  · rintro ⟨t, ht⟩
    obtain ⟨q, hq, rfl⟩ :=
      (compatible_iff_exists_quarter _ _).mp ((mem_range_row_iff _ _).mp ht).2
    refine ⟨fun j ↦ q j.castSucc, Subtype.ext (congrArg (restore p.val) ?_)⟩
    funext i
    refine Fin.lastCases ?_ (fun j ↦ Fin.snoc_castSucc _ _ j) i
    rw [Fin.sum_univ_castSucc] at hq
    simp only [extend, Fin.snoc_last, ← hq]
    abel

/-- Every nonempty positional fibre has 1024 lifts. -/
theorem card_fibre {p : Equiv.Perm Site} (hp : p ∈ positions) : Nat.card (Fibre p) = 1024 := by
  rw [← Nat.card_congr (fibreEquiv ⟨p, hp⟩), Nat.card_fun, Nat.card_fin, Nat.card_fin]
  decide

/-- There are exactly 1024 distinct diagonal lifts. -/
theorem card_kernel : Nat.card (Fibre 1) = 1024 := card_fibre ⟨[], rfl⟩

/-- The whole table is parametrized by one permutation and five free quarter-turn coordinates. -/
noncomputable def rowEquiv : (positions × (Fin 5 → Fin 4)) ≃ Set.range row := by
  let f (k : positions × (Fin 5 → Fin 4)) : Set.range row :=
    ⟨(k.1.val, (fibreEquiv k.1 k.2).val), (fibreEquiv k.1 k.2).property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨p, e⟩ ⟨g, q⟩ h
    have hp : p = g := Subtype.ext (congrArg (fun r : Set.range row ↦ r.val.1) h)
    subst g
    refine Prod.ext rfl ((fibreEquiv p).injective (Subtype.ext ?_))
    exact congrArg (fun r : Set.range row ↦ r.val.2) h
  · rintro ⟨⟨p, t⟩, ht⟩
    let g : positions := ⟨p, ((mem_range_row_iff _ _).mp ht).1⟩
    refine ⟨(g, (fibreEquiv g).symm ⟨t, ht⟩), Subtype.ext (Prod.ext rfl ?_)⟩
    exact congrArg Subtype.val ((fibreEquiv g).apply_symm_apply ⟨t, ht⟩)

/-- The two-square signed action has order 122880. -/
theorem card_rows : Nat.card (Set.range row) = 122880 := by
  rw [← Nat.card_congr rowEquiv, Nat.card_prod, card_positions, Nat.card_fun,
    Nat.card_fin, Nat.card_fin]
  decide

end TDCSG.Smoothing.SquareExtension

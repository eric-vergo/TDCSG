/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ActionReadoutBounds

/-!
# A missing character at eight uses

The residue vector (0,0,0,2,2,2) is equivalent to (1,1,1,3,3,3).
Test its restriction to five pair returns before applying the upper bound.
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift
open scoped Fin.CommRing

namespace TDCSG.Physics.ActionReadout.Square.Eight

private def exponent (d : Exponents) := 2 * (d 3 + d 4 + d 5)

private def missing (d : planar.group) : ℂ := root (exponent d.val)

private def count (y : Slots 8) (s : Site) :=
  (Finset.univ.filter fun i ↦ y i = s).card

private theorem residue {y : Slots 8} (hy : ∀ d : planar.group, character y d = missing d)
    (s : Site) (hs : s ≠ 0) :
    count y s % 4 = (count y 0 + if s.val < 3 then 0 else 2) % 4 := by
  let d : Exponents := fun j ↦ (if j = s then 2 else 0) + (if j = 0 then 6 else 0)
  have hd : d ∈ planar.group := by
    obtain ⟨w, hw⟩ := pair_loop s 0 hs
    refine ⟨w, fun i ↦ (hw i).1, funext fun i ↦ ?_⟩
    rw [(hw i).2]
    by_cases e : i = s <;> simp [d, e, hs]
  let f : Fin 8 →+ Additive ℂ :=
    { toFun := fun a ↦ Additive.ofMul (root a)
      map_zero' := root_zero
      map_add' := root_add }
  have he : root (∑ i, d (y i)) = character y d :=
    congrArg Additive.toMul (map_sum f (fun i ↦ d (y i)) Finset.univ)
  have hr : (∑ i, d (y i)) = exponent d := root_injective (he.trans (hy ⟨d, hd⟩))
  have hv : exponent d = if s.val < 3 then 0 else 4 := by
    unfold d
    fin_cases s <;> decide +kernel
  rw [hv] at hr
  simp only [d, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hr
  change (count y s : Fin 8) * 2 + count y 0 * 6 = _ at hr
  split at hr <;> replace hr := congrArg Fin.val hr <;>
    simp only [Fin.val_add, Fin.val_mul, Fin.val_natCast, show (2 : Fin 8).val = 2 by rfl,
      show (6 : Fin 8).val = 6 by rfl, show (4 : Fin 8).val = 4 by rfl, Fin.val_zero] at hr <;>
    split <;> omega

private theorem absent (y : Slots 8) (hy : ∀ d : planar.group, character y d = missing d) :
    False := by
  have he : ∑ s, count y s = 8 := by
    simpa [count] using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ y
  simp only [Site, Fin.sum_univ_succ] at he
  change count y 0 + (count y 1 + (count y 2 + (count y 3 + (count y 4 +
    (count y 5 + 0))))) = 8 at he
  have h₁ := residue hy 1 (by decide)
  have h₂ := residue hy 2 (by decide)
  have h₃ := residue hy 3 (by decide)
  have h₄ := residue hy 4 (by decide)
  have h₅ := residue hy 5 (by decide)
  norm_num at h₁ h₂ h₃ h₄ h₅
  omega

/-- Eight parallel uses cannot identify the projective action on any
nonempty family of logical columns. -/
theorem impossible {I : Type*} [Finite I] [Nonempty I] (J : I → Space (Slots 8)) :
    ¬Readout projective J := by
  let := Fintype.ofFinite I
  intro h
  have hm (a b : planar.group) : missing (a + b) = missing a * missing b := by
    unfold missing
    rw [← root_add]
    congr 1
    simp only [exponent, AddSubgroup.coe_add, Pi.add_apply, mul_add]
    ac_rfl
  have he : Extends projective planar (fun _ : Fin 8 ↦ 0) [] missing := by
    intro d hd
    have hc : d.val = fun _ ↦ d.val 0 := funext fun i ↦ hd.2 i 0
    have hv : d.val 0 = 0 ∨ d.val 0 = 4 :=
      (scalar_diagonal _).mp (hc ▸ hd.1)
    have hf : root 4 = -1 := by
      rw [show (4 : Fin 8) = 2 + 2 by rfl, root_add, root_two, Complex.I_mul_I]
    simp only [character, missing, exponent, Function.comp_apply, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [show perm [] 0 = 0 by rfl, hd.2 3 0, hd.2 4 0, hd.2 5 0]
    rcases hv with e | e <;> rw [e]
    · simp
    · rw [show (2 * (4 + 4 + 4) : Fin 8) = 0 by rfl, hf, root_zero]
      norm_num
  have hb := extension_bound h (pure_projective J (fun _ ↦ 0)) hm
    (fun _ ↦ norm_root _) (fun _ : Unit ↦ []) (fun _ _ _ ↦ Subsingleton.elim _ _)
    (fun _ ↦ he) ∅ (fun y hy ↦ (absent y hy).elim)
  simp [Fintype.card_ne_zero] at hb

end TDCSG.Physics.ActionReadout.Square.Eight

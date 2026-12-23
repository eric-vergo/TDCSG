/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Exact finite controls for the symmetric spin section criterion -/

namespace TDCSG.Physics.SpinSection.SymmetricReplay

open Equiv

private noncomputable def turn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Perm ι) (hp : p.IsCycle) : Turn ι where
  p := p
  cycle := hp
  z := Units.mk0 (Complex.exp (-((Real.pi : ℂ) * Complex.I) / p.support.card))
    (Complex.exp_ne_zero _)
  lap := by
    have hn : (p.support.card : ℂ) ≠ 0 := by
      exact_mod_cast (show p.support.card ≠ 0 from by have := hp.two_le_card_support; omega)
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_neg, Units.val_one,
      ← Complex.exp_nat_mul, mul_div_cancel₀ _ hn, Complex.exp_neg_pi_mul_I]

private noncomputable def full (n : ℕ) (hn : 2 ≤ n) : Turn (Fin n) :=
  turn (finRotate n) (isCycle_finRotate_of_le hn)

private theorem triple_isThreeCycle (n : ℕ) :
    (swap (⟨0, by omega⟩ : Fin (n + 3)) ⟨2, by omega⟩ *
      swap (⟨0, by omega⟩ : Fin (n + 3)) ⟨1, by omega⟩).IsThreeCycle :=
  Perm.isThreeCycle_swap_mul_swap_same
    (fun h ↦ (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val h))
    (fun h ↦ (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h))
    (fun h ↦ (by decide : (2 : ℕ) ≠ 1) (congrArg Fin.val h))

private noncomputable def triple (n : ℕ) : Turn (Fin (n + 3)) :=
  turn _ (triple_isThreeCycle n).isCycle

private theorem triple_card (n : ℕ) : (triple n).p.support.card = 3 :=
  (triple_isThreeCycle n).card_support

private theorem position_of_rotate {n : ℕ} (hn : 2 ≤ n) (x : Fin n) {T : Set (Turn (Fin n))}
    (hrot : finRotate n ∈ position T) (hswap : swap x (finRotate n x) ∈ position T) :
    position T = ⊤ := by
  rw [eq_top_iff, ← Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le hn)
    (support_finRotate_of_le hn) x, Subgroup.closure_le]
  rintro p (rfl | rfl)
  · exact hrot
  · exact hswap

private noncomputable def fullFour := full 4 (by decide)
private noncomputable def tripleFour := triple 1
private noncomputable def twoFour : Turn (Fin 4) :=
  turn (swap 0 1) (Perm.isCycle_swap (by decide))

private noncomputable def fullSix := full 6 (by decide)
private noncomputable def tripleSix := triple 3

private theorem twoFour_card : twoFour.p.support.card = 2 := by decide

private theorem no_proper_even_full_triple (n : ℕ) (hn : 2 ≤ n + 3) :
    ¬ ∃ a ∈ ({full (n + 3) hn, triple n} : Set _),
      Even a.p.support.card ∧ a.p.support ≠ Finset.univ := by
  rintro ⟨a, rfl | ha, he, hp⟩
  · exact hp (support_finRotate_of_le hn)
  · obtain rfl : a = triple n := ha
    rw [triple_card] at he
    exact (by decide : ¬Even 3) he

private theorem four_positions : position {fullFour, tripleFour} = ⊤ := by
  let G := position {fullFour, tripleFour}
  have hc : fullFour.p ∈ G := mem_position (.inl rfl)
  have ht : tripleFour.p ∈ G := mem_position (.inr rfl)
  have h : (fullFour.p * fullFour.p * tripleFour.p⁻¹ * fullFour.p⁻¹ : Perm (Fin 4)) =
      swap 0 (finRotate 4 0) := by
    apply Equiv.ext
    intro i
    fin_cases i <;> decide
  exact position_of_rotate (by decide) 0 hc (h ▸
    G.mul_mem (G.mul_mem (G.mul_mem hc hc) (G.inv_mem ht)) (G.inv_mem hc))

/-- The four-cycle and three-cycle give full positions, with an odd turn, and fail to split. -/
theorem four_without_proper :
    position {fullFour, tripleFour} = ⊤ ∧ oddTurn {fullFour, tripleFour} ∧
      ¬ Splits {fullFour, tripleFour} :=
  ⟨four_positions, ⟨tripleFour, .inr rfl, by rw [tripleFour, triple_card]; decide⟩, fun h ↦
    no_proper_even_full_triple 1 (by decide)
      ((splits_iff_of_position_eq_top (by decide) four_positions).mp h).1⟩

private theorem four_even_positions : position {fullFour, twoFour} = ⊤ :=
  position_of_rotate (by decide) (0 : Fin 4) (mem_position (a := fullFour) (.inl rfl))
    (mem_position (a := twoFour) (.inr rfl))

/-- The four-cycle and an adjacent half-turn give full positions, but have no odd turn. -/
theorem four_without_odd :
    position {fullFour, twoFour} = ⊤ ∧
      (∃ a ∈ ({fullFour, twoFour} : Set _), a.p.support.card = 2) ∧
      ¬ Splits {fullFour, twoFour} := by
  refine ⟨four_even_positions, ⟨twoFour, .inr rfl, twoFour_card⟩, fun h ↦ ?_⟩
  obtain ⟨a, rfl | ha, ho⟩ := ((splits_iff_four four_even_positions).mp h).2
  · exact (by decide : ¬Odd fullFour.p.support.card) ho
  · obtain rfl : a = twoFour := ha
    exact (by decide : ¬Odd twoFour.p.support.card) ho

/-- Adding the half-turn gives a section on four sites. -/
theorem four_with_both :
    position {twoFour, fullFour, tripleFour} = ⊤ ∧ Splits {twoFour, fullFour, tripleFour} := by
  have hpos : position {twoFour, fullFour, tripleFour} = ⊤ := by
    rw [eq_top_iff, ← four_positions]
    exact position_mono (Set.subset_insert _ _)
  exact ⟨hpos, (splits_iff_four hpos).mpr ⟨⟨twoFour, .inl rfl, twoFour_card⟩,
    ⟨tripleFour, .inr (.inr rfl), by rw [tripleFour, triple_card]; decide⟩⟩⟩

/-- In degree six the full six-cycle and a consecutive three-cycle generate every
position and exhibit the pointwise phase-power obstruction. -/
theorem six_without_proper :
    position {fullSix, tripleSix} = ⊤ ∧ oddTurn {fullSix, tripleSix} ∧
      ¬ Splits {fullSix, tripleSix} := by
  let G := position {fullSix, tripleSix}
  have hc : fullSix.p ∈ G := mem_position (.inl rfl)
  have ht : tripleSix.p ∈ G := mem_position (.inr rfl)
  have h : (fullSix.p * tripleSix.p * fullSix.p * fullSix.p * tripleSix.p *
      fullSix.p * fullSix.p : Perm (Fin 6)) = swap 0 (finRotate 6 0) := by
    apply Equiv.ext
    intro i
    fin_cases i <;> decide
  have hp := position_of_rotate (by decide) 0 hc (h ▸
    G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem hc ht) hc) hc) ht) hc) hc)
  exact ⟨hp, ⟨tripleSix, .inr rfl, by rw [tripleSix, triple_card]; decide⟩, fun h ↦
    no_proper_even_full_triple 3 (by decide)
      ((splits_iff_of_position_eq_top (by decide) hp).mp h).1⟩

private abbrev fourA : Perm (Fin 5) := swap 4 0 * finRotate 5
private abbrev fourB : Perm (Fin 5) := swap 3 4 * fourA * (swap 3 4)⁻¹

private theorem fourA_cycle : fourA.IsCycle :=
  (isCycle_finRotate_of_le (n := 5) (by decide)).swap_mul (x := 4) (by decide) (by decide)

private noncomputable def aFive := turn fourA fourA_cycle
private noncomputable def bFive := turn fourB (fourA_cycle.conj (g := swap 3 4))

/-- Two four-cycles overlap in three sites, generate all positions on five sites,
and split. No half-turn or odd turn is offered as a generator. -/
theorem five_overlapping :
    position {aFive, bFive} = ⊤ ∧ (aFive.p.support ∩ bFive.p.support).card = 3 ∧
      aFive.p.support.card = 4 ∧ bFive.p.support.card = 4 ∧
      ¬ oddTurn {aFive, bFive} ∧ Splits {aFive, bFive} := by
  let G := position {aFive, bFive}
  have ha : fourA ∈ G := mem_position (a := aFive) (.inl rfl)
  have hb : fourB ∈ G := mem_position (a := bFive) (.inr rfl)
  have hcycle : fourB⁻¹ * fourA⁻¹ * fourB⁻¹ * fourA⁻¹ = finRotate 5 := by
    apply Equiv.ext
    intro i
    fin_cases i <;> decide
  have hswap : fourA * fourB * fourB * fourA * fourB = swap 0 (finRotate 5 0) := by
    apply Equiv.ext
    intro i
    fin_cases i <;> decide
  have hword := G.mul_mem (G.inv_mem hb) (G.inv_mem ha)
  have hpos := position_of_rotate (by decide) 0 (hcycle ▸ (G.mul_mem
    (G.mul_mem hword (G.inv_mem hb)) (G.inv_mem ha)))
    (hswap ▸ G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem ha hb) hb) ha) hb)
  refine ⟨hpos, by decide, by decide, by decide, ?_,
    (splits_iff_of_position_eq_top (by decide) hpos).mpr
    ⟨⟨aFive, .inl rfl, by decide, by decide⟩, .inr (by decide)⟩⟩
  rintro ⟨a, rfl | ha, ho⟩
  · exact (by decide : ¬Odd aFive.p.support.card) ho
  · obtain rfl : a = bFive := ha
    exact (by decide : ¬Odd bFive.p.support.card) ho

#print axioms Reach.exists_conj
#print axioms reach_swap_on_support
#print axioms reach_swap_fixed_one
#print axioms Reach.product_sq
#print axioms reach_sign_row
#print axioms exists_even_phase_power
#print axioms splits_iff_of_position_eq_top
#print axioms splits_iff_four
#print axioms four_without_proper
#print axioms four_without_odd
#print axioms four_with_both
#print axioms six_without_proper
#print axioms five_overlapping

end TDCSG.Physics.SpinSection.SymmetricReplay

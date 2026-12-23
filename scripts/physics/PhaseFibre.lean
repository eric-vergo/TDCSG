/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Exact phase-fibre controls on five sites -/

namespace TDCSG.Physics.SpinSection.PhaseFibreReplay

open Equiv

private def fourA : Perm (Fin 5) := swap 4 0 * finRotate 5

private def fourB : Perm (Fin 5) := swap 3 4 * fourA * (swap 3 4)⁻¹

private theorem fourA_cycle : fourA.IsCycle :=
  (isCycle_finRotate_of_le (by decide : 2 ≤ 5)).swap_mul (x := 4) (by decide) (by decide)

private theorem fourB_cycle : fourB.IsCycle := fourA_cycle.conj

private theorem fourA_card : fourA.support.card = 4 := by decide +kernel

private theorem fourB_card : fourB.support.card = 4 := by decide +kernel

private theorem fourB_inv_card : fourB⁻¹.support.card = 4 := by decide +kernel

private noncomputable def root : ℂˣ :=
  Units.mk0 (Complex.exp (-((Real.pi : ℂ) * Complex.I) / 4)) (Complex.exp_ne_zero _)

private theorem root_lap : root ^ 4 = -1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, root, Units.val_mk0,
    ← Complex.exp_nat_mul]
  change Complex.exp (4 * (-((Real.pi : ℂ) * Complex.I) / 4)) = -1
  rw [mul_div_cancel₀ _ (by norm_num : (4 : ℂ) ≠ 0), Complex.exp_neg_pi_mul_I]

private noncomputable def turnA : Turn (Fin 5) := ⟨fourA, fourA_cycle, root, fourA_card ▸ root_lap⟩

private noncomputable def turnB : Turn (Fin 5) := ⟨fourB, fourB_cycle, root, fourB_card ▸ root_lap⟩

private noncomputable def turnBReverse : Turn (Fin 5) :=
  ⟨fourB⁻¹, fourB_cycle.inv, root, fourB_inv_card ▸ root_lap⟩

private theorem positions_of_four_cycles {T : Set (Turn (Fin 5))}
    (ha : fourA ∈ position T) (hb : fourB ∈ position T) : position T = ⊤ := by
  let G := position T
  have hcycle : fourB⁻¹ * fourA⁻¹ * fourB⁻¹ * fourA⁻¹ = finRotate 5 := by decide +kernel
  have hswap : fourA * fourB * fourB * fourA * fourB = swap 0 (finRotate 5 0) := by decide +kernel
  have hword := G.mul_mem (G.inv_mem hb) (G.inv_mem ha)
  have hrot : finRotate 5 ∈ G := hcycle ▸
    G.mul_mem (G.mul_mem hword (G.inv_mem hb)) (G.inv_mem ha)
  have hs : swap 0 (finRotate 5 0) ∈ G := hswap ▸
    G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem ha hb) hb) ha) hb
  rw [eq_top_iff, ← Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le (by decide : 2 ≤ 5))
    (support_finRotate_of_le (by decide)) 0, Subgroup.closure_le]
  rintro _ (rfl | rfl)
  · exact hrot
  · exact hs

private theorem forward_positions : position {turnA, turnB} = ⊤ :=
  positions_of_four_cycles (mem_position (a := turnA) (.inl rfl))
    (mem_position (a := turnB) (.inr rfl))

private theorem reversed_positions : position {turnA, turnBReverse} = ⊤ :=
  positions_of_four_cycles (mem_position (a := turnA) (.inl rfl)) (by
    have h := (position {turnA, turnBReverse}).inv_mem
      (mem_position (a := turnBReverse) (.inr rfl))
    change (fourB⁻¹)⁻¹ ∈ position {turnA, turnBReverse} at h
    simpa only [inv_inv] using h)

private def exponent (p : Perm (Fin 5)) (i : Fin 5) : ℕ := if p i = i then 0 else 1

private def forwardColour (i : Fin 5) : ℕ := if i = 4 then 3 else i.val

private def reversedColour (i : Fin 5) : ℕ := forwardColour i % 2

private theorem forward_exponents :
    (∀ i, ∃ e : Fin 2, exponent fourA i + forwardColour i = 4 * (e : ℕ) + forwardColour (fourA i)) ∧
    (∀ i, ∃ e : Fin 2, exponent fourB i + forwardColour i = 4 * (e : ℕ) + forwardColour (fourB i)) := by
  decide +kernel

private theorem reversed_exponents :
    (∀ i, ∃ e : Fin 2,
      exponent fourA i + reversedColour i = 2 * (e : ℕ) + reversedColour (fourA i)) ∧
    (∀ i, ∃ e : Fin 2,
      exponent fourB⁻¹ i + reversedColour i = 2 * (e : ℕ) + reversedColour (fourB⁻¹ i)) := by
  decide +kernel

private theorem phase_eq_pow (a : Turn (Fin 5)) (ha : a.z = root) (i : Fin 5) :
    a.phase i = root ^ exponent a.p i := by
  by_cases hi : a.p i = i <;> simp [Turn.phase, exponent, ha, hi]

private theorem ratios_le_of_exponents {T : Set (Turn (Fin 5))} (c : Fin 5 → ℕ) (n : ℕ)
    (hz : ∀ a ∈ T, a.z = root)
    (he : ∀ a ∈ T, ∀ i, ∃ e : Fin 2, exponent a.p i + c i = n * (e : ℕ) + c (a.p i)) :
    phaseRatios T ≤ Subgroup.zpowers (root ^ n) := by
  apply (phaseRatios_le_phaseDefects (d := fun i ↦ root ^ c i)).trans
  rw [phaseDefects, Subgroup.closure_le]
  have hg (a : Turn (Fin 5)) (ha : a ∈ T) (i : Fin 5) :
      phaseTwist (fun i ↦ root ^ c i) a.p a.phase i ∈ Subgroup.zpowers (root ^ n) := by
    obtain ⟨e, he⟩ := he a ha i
    simp only [phaseTwist, phase_eq_pow a (hz a ha), ← pow_add]
    rw [he, pow_add, mul_div_cancel_right, pow_mul]
    exact (Subgroup.zpowers (root ^ n)).pow_mem (Subgroup.mem_zpowers _) _
  rintro _ ⟨a, ha, i, j, rfl⟩
  exact (Subgroup.zpowers (root ^ n)).div_mem (hg a ha i) (hg a ha j)

private theorem forward_ratios : phaseRatios {turnA, turnB} = Subgroup.zpowers (root ^ 4) := by
  apply le_antisymm
  · apply ratios_le_of_exponents forwardColour
    · rintro _ (rfl | rfl) <;> rfl
    · rintro _ (rfl | rfl)
      · exact forward_exponents.1
      · exact forward_exponents.2
  · apply Subgroup.zpowers_le.mpr
    have h := (Turn.full (T := {turnA, turnB}) (a := turnA) (.inl rfl)).div_mem_phaseRatios 0 4
    have h0 : 0 ∈ turnA.p.support := by decide +kernel
    have h4 : 4 ∉ turnA.p.support := by decide +kernel
    rw [root_lap]
    rw [ite_eq_left h0, ite_eq_right h4, div_one] at h
    exact h

private def cubeExponent (i : Fin 5) : ℕ :=
  let p := fourB⁻¹ * fourA
  let e (i : Fin 5) := exponent fourB⁻¹ (fourA i) + exponent fourA i
  e (p (p i)) + (e (p i) + e i)

private theorem cube_positions :
    (fourB⁻¹ * fourA) * ((fourB⁻¹ * fourA) * (fourB⁻¹ * fourA)) = 1 := by decide +kernel

private theorem cube_marks : cubeExponent 0 = 6 ∧ cubeExponent 2 = 4 := by decide +kernel

private theorem cube_word : Reach {turnA, turnBReverse} 1 (fun i ↦ root ^ cubeExponent i) := by
  have ha : Reach {turnA, turnBReverse} turnA.p turnA.phase := .step (.inl rfl)
  have hb : Reach {turnA, turnBReverse} turnBReverse.p turnBReverse.phase := .step (.inr rfl)
  have hphase : (fun i ↦ turnBReverse.phase (turnA.p i) * turnA.phase i) =
      fun i ↦ root ^ (exponent fourB⁻¹ (fourA i) + exponent fourA i) := by
    funext i
    rw [phase_eq_pow turnA rfl, phase_eq_pow turnBReverse rfl, ← pow_add]
    rfl
  have hc := hphase ▸ hb.mul ha
  change Reach {turnA, turnBReverse} (fourB⁻¹ * fourA) _ at hc
  have h := hc.mul (hc.mul hc)
  rw [cube_positions] at h
  convert h using 1
  funext i
  simp only [cubeExponent, Perm.mul_apply, ← pow_add]

private theorem reversed_ratios : phaseRatios {turnA, turnBReverse} = Subgroup.zpowers (root ^ 2) := by
  apply le_antisymm
  · apply ratios_le_of_exponents reversedColour
    · rintro _ (rfl | rfl) <;> rfl
    · rintro _ (rfl | rfl)
      · exact reversed_exponents.1
      · exact reversed_exponents.2
  · apply Subgroup.zpowers_le.mpr
    have h := cube_word.div_mem_phaseRatios 0 2
    rw [cube_marks.1, cube_marks.2, show 6 = 2 + 4 by decide, pow_add, mul_div_cancel_right] at h
    exact h

/-- The two forward four-cycles give exactly the even sign rows over the identity. -/
theorem forward_diagonal (s : Fin 5 → ℂˣ) :
    Reach {turnA, turnB} 1 s ↔ (∀ i, s i ∈ Subgroup.zpowers (root ^ 4)) ∧ (∏ i, s i) = 1 := by
  have hproper : ∀ a ∈ ({turnA, turnB} : Set _), a.p.support ≠ Finset.univ := by
    rintro _ (rfl | rfl) <;> decide +kernel
  have hn : ¬ oddTurn ({turnA, turnB} : Set _) := by
    rintro ⟨_, rfl | rfl, he⟩
    · exact (by decide : ¬ Odd 4) (fourA_card ▸ he)
    · exact (by decide : ¬ Odd 4) (fourB_card ▸ he)
  rw [reach_one_iff_of_proper_turns (by decide) forward_positions hproper, forward_ratios]
  simp [hn]

/-- Reversing the second position alone gives every product-one fourth-root row
over the identity. -/
theorem reversed_diagonal (s : Fin 5 → ℂˣ) :
    Reach {turnA, turnBReverse} 1 s ↔
      (∀ i, s i ∈ Subgroup.zpowers (root ^ 2)) ∧ (∏ i, s i) = 1 := by
  have hproper : ∀ a ∈ ({turnA, turnBReverse} : Set _), a.p.support ≠ Finset.univ := by
    rintro _ (rfl | rfl) <;> decide +kernel
  have hn : ¬ oddTurn ({turnA, turnBReverse} : Set _) := by
    rintro ⟨_, rfl | rfl, he⟩
    · exact (by decide : ¬ Odd 4) (fourA_card ▸ he)
    · exact (by decide : ¬ Odd 4) (fourB_inv_card ▸ he)
  rw [reach_one_iff_of_proper_turns (by decide) reversed_positions hproper, reversed_ratios]
  simp [hn]

/-- The two groups have the same full positions and both split. -/
theorem positions_and_splittings :
    position {turnA, turnB} = ⊤ ∧ position {turnA, turnBReverse} = ⊤ ∧
      Splits {turnA, turnB} ∧ Splits {turnA, turnBReverse} := by
  refine ⟨forward_positions, reversed_positions, ?_, ?_⟩
  · apply (splits_iff_of_position_eq_top (by decide) forward_positions).mpr
    exact ⟨⟨turnA, .inl rfl, by decide +kernel, by decide +kernel⟩, .inr (by decide)⟩
  · apply (splits_iff_of_position_eq_top (by decide) reversed_positions).mpr
    exact ⟨⟨turnA, .inl rfl, by decide +kernel, by decide +kernel⟩, .inr (by decide)⟩

/-- The cube word for the reversed turn produces a diagonal row unavailable
with the forward turn. -/
theorem diagonal_separation :
    Reach {turnA, turnBReverse} 1 (fun i ↦ root ^ cubeExponent i) ∧
      ¬ Reach {turnA, turnB} 1 (fun i ↦ root ^ cubeExponent i) := by
  refine ⟨cube_word, fun h ↦ ?_⟩
  have h := (forward_diagonal _).mp h |>.1 0
  rw [cube_marks.1, Subgroup.mem_zpowers_iff] at h
  obtain ⟨n, hn⟩ := h
  have hs : (root ^ 6) ^ 2 = -1 := by
    rw [← pow_mul, show 6 * 2 = 4 * 3 by decide, pow_mul, root_lap]
    exact (by decide : Odd 3).neg_one_pow
  have ht : ((root ^ 4) ^ n) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul, zpow_natCast, root_lap,
      neg_one_sq, one_zpow]
  have hf : (-1 : ℂˣ) = 1 := hs.symm.trans (hn ▸ ht)
  exact (show (-1 : ℂ) ≠ 1 by norm_num) (congrArg Units.val hf)

private theorem empty_turns_position {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Subsingleton (Perm ι)] : position (∅ : Set (Turn ι)) = ⊤ := by
  rw [eq_top_iff]
  intro p _
  rw [Subsingleton.elim p 1]
  exact (position _).one_mem

private theorem empty_turns_normalized {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂˣ) :
    phaseDefects (∅ : Set (Turn ι)) d = phaseRatios (∅ : Set (Turn ι)) := by
  have h : phaseDefects (∅ : Set (Turn ι)) d = ⊥ := by simp [phaseDefects]
  exact le_antisymm (h ▸ bot_le) phaseRatios_le_phaseDefects

/-- The site tests are vacuous on the empty register, where the row is attained. -/
theorem empty_register (p : Perm (Fin 0)) (s : Fin 0 → ℂˣ) : Reach ∅ p s :=
  (reach_iff_phaseTable empty_turns_position (empty_turns_normalized 1)).mpr
    ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- The scalar test on one site permits only the identity phase. -/
theorem singleton_register (z : ℂˣ) : Reach (∅ : Set (Turn (Fin 1))) 1 (fun _ ↦ z) ↔ z = 1 := by
  rw [reach_iff_phaseTable empty_turns_position (empty_turns_normalized 1)]
  simp [phaseDefects, phaseTable]

private noncomputable def halfTurn : Turn (Fin 2) :=
  ⟨swap 0 1, Perm.isCycle_swap (by decide), root ^ 2, by
    rw [show (swap (0 : Fin 2) 1).support.card = 2 by decide, ← pow_mul, root_lap]⟩

private theorem halfTurn_phase (i : Fin 2) : halfTurn.phase i = root ^ 2 := by
  have hi : i ∈ halfTurn.p.support := by fin_cases i <;> decide +kernel
  exact ite_eq_left hi

private theorem halfTurn_positions : position {halfTurn} = ⊤ := by
  rw [eq_top_iff, ← Perm.closure_isSwap, Subgroup.closure_le]
  rintro _ ⟨i, j, hij, rfl⟩
  have h : swap i j = halfTurn.p := by
    fin_cases i <;> fin_cases j <;> (first | contradiction | decide +kernel)
  exact h.symm ▸ mem_position (Set.mem_singleton _)

private theorem halfTurn_normalized :
    phaseDefects {halfTurn} 1 = phaseRatios {halfTurn} := by
  have he : phaseDefects {halfTurn} 1 = ⊥ := by
    apply le_antisymm ?_ bot_le
    rw [phaseDefects, Subgroup.closure_le]
    rintro _ ⟨a, rfl, i, j, rfl⟩
    simp [phaseTwist, halfTurn_phase]
  exact le_antisymm (he ▸ bot_le) phaseRatios_le_phaseDefects

/-- The table recognizes a full turn by its nontrivial scalar and product. -/
theorem full_turn_test :
    Reach {halfTurn} halfTurn.p (fun _ ↦ root ^ 2) ∧
      ¬ Reach {halfTurn} halfTurn.p (fun _ ↦ (1 : ℂˣ)) := by
  have h := reach_iff_phaseTable halfTurn_positions halfTurn_normalized
    (p := halfTurn.p) (s := fun _ ↦ root ^ 2)
  constructor
  · apply h.mpr
    constructor
    · intro i j
      simp [phaseTwist]
    · intro i
      have hm : (signature halfTurn.p, -1, phaseTwist 1 halfTurn.p halfTurn.phase i) ∈
          phaseTable {halfTurn} 1 := Subgroup.subset_closure ⟨_, Set.mem_singleton _, i, rfl⟩
      have hp : (∏ _ : Fin 2, root ^ 2) = -1 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, root_lap]
      simpa [hp, phaseTwist, halfTurn_phase] using hm
  · intro hr
    have hprod := hr.product (by
      rintro ⟨a, rfl, ho⟩
      exact (by decide : ¬ Odd halfTurn.p.support.card) ho)
    have hsign : signature halfTurn.p = -1 := signature_neg (Perm.sign_swap (by decide))
    rw [hsign, Finset.prod_const_one] at hprod
    exact (show (1 : ℂ) ≠ -1 by norm_num) (congrArg Units.val hprod)

/-- Once the twisted entries agree modulo the defects, a single site suffices for
the scalar check. -/
theorem table_at_one {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Set (Turn ι)}
    {d s : ι → ℂˣ} {p : Perm ι} (hpos : position T = ⊤)
    (hd : phaseDefects T d = phaseRatios T) (i : ι) :
    Reach T p s ↔ (∀ j k, phaseTwist d p s j / phaseTwist d p s k ∈ phaseDefects T d) ∧
      (signature p, ∏ j, s j, phaseTwist d p s i) ∈ phaseTable T d := by
  rw [reach_iff_phaseTable hpos hd]
  refine ⟨fun ⟨h, ht⟩ ↦ ⟨h, ht i⟩, fun ⟨h, hi⟩ ↦ ⟨h, fun j ↦ ?_⟩⟩
  simpa [Prod.mul_def, mul_comm (phaseTwist d p s i)] using
    (phaseTable T d).mul_mem hi (phaseTable_scalar_mem (h j i))

#print axioms reach_of_mem_phaseRatios_of_prod_eq_one
#print axioms phaseRatios_le_phaseDefects
#print axioms exists_phaseDefects_eq_phaseRatios
#print axioms exists_phaseDefects_eq_phaseRatios_of_proper_even
#print axioms phaseTable_scalar_mem
#print axioms reach_iff_phaseTable
#print axioms reach_one_iff_of_proper_turns
#print axioms forward_diagonal
#print axioms reversed_diagonal
#print axioms positions_and_splittings
#print axioms diagonal_separation
#print axioms empty_register
#print axioms singleton_register
#print axioms full_turn_test
#print axioms table_at_one

end TDCSG.Physics.SpinSection.PhaseFibreReplay

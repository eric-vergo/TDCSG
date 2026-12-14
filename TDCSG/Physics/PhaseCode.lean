/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.PhaseCodeFull

/-!
# Quantum codes for arithmetic phases

The full-rank classification is `fullCode_iff`, the complete prescribed
weight test is `achievable_iff`. At modulus six the decoder below merely
relabels residues and forgets the branch. It works even for an individual
unknown unit multiplication.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate
open TDCSG.Physics.PhaseSector

namespace TDCSG.Physics.PhaseCode

open DirichletCharacter

private theorem conductor_three {ψ : Label 3} (h : ψ ≠ 1) : ψ.conductor = 3 :=
  (Nat.dvd_prime Nat.prime_three |>.mp ψ.conductor_dvd_level).resolve_left
    (mt eq_one_iff_conductor_eq_one.mpr h)

open scoped Classical in
theorem width_three (ψ : Label 3) : width ψ = if ψ = 1 then 2 else 1 := by
  split_ifs with h
  · rw [h, width, conductor_one]
    decide
  · rw [width, conductor_three h]
    decide

open scoped Classical in
theorem width_six (ψ : Label 6) : width ψ = if ψ = 1 then 4 else 2 := by
  split_ifs with h
  · rw [h, width, conductor_one]
    decide
  have hd : 3 ∣ 6 := by decide
  have hc : Fintype.card (Label 3) = Fintype.card (Label 6) := by
    rw [card_labels, card_labels]
    decide
  obtain ⟨χ, rfl⟩ := ((Fintype.bijective_iff_injective_and_card (changeLevel (R := ℂ) hd)).mpr
    ⟨changeLevel_injective hd, hc⟩).2 ψ
  have hχ : χ ≠ 1 := fun e ↦ h (by rw [e, map_one])
  rw [width, conductor_changeLevel, conductor_three hχ]
  decide

/-- Rows are indexed by the discarded syndrome, columns by output bit.
Unused residues zero and three get their own syndromes with output zero. -/
def sixSite (e : Fin 4) (k : Fin 2) : Option (ZMod 6) :=
  if e = 0 then some (if k = 0 then 1 else 2)
  else if e = 1 then some (if k = 0 then 5 else 4)
  else if k = 0 then some (if e = 2 then 0 else 3)
  else none

/-- Relabel the six computational basis states by syndrome and logical bit. -/
def sixDecoder : Decoder 6 2 (Fin 4) where
  row e k := match sixSite e k with
    | some x => EuclideanSpace.single x 1
    | none => 0
  complete := by
    intro x y
    conv_rhs => rw [PiLp.inner_apply]
    change _ = ∑ i : Fin 6, ⟪x i, y i⟫_ℂ
    simp [Fin.sum_univ_succ, sixSite, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right, RCLike.inner_apply]
    ring!

/-- For each possible unit, both logical columns share the same syndrome. -/
theorem six_branch (u : (ZMod 6)ˣ) (e : Fin 4) (i k : Fin 2) :
    ⟪sixDecoder.row e k, rotate u (pair 6 i)⟫_ℂ =
      if i = k then (if e = (if u = 1 then 0 else 1) then 1 else 0) else 0 := by
  have check : ∀ (v : (ZMod 6)ˣ) (b : Fin 4) (j l : Fin 2),
      (∃ x, sixSite b l = some x ∧ (v : ZMod 6) * x = (if j = 0 then 1 else 2)) ↔
        j = l ∧ b = (if v = 1 then 0 else 1) := by decide
  have h := check u e i k
  simp only [sixDecoder]
  cases hx : sixSite e k with
  | none =>
    simp only [hx, reduceCtorEq, false_and, exists_false, false_iff] at h
    simp [← ite_and, h]
  | some x =>
    simp only [hx, Option.some.injEq, exists_eq_left'] at h
    simp only [EuclideanSpace.inner_single_left, rotate, pair, Matrix.row, phase,
      Matrix.of_apply, EuclideanSpace.single, PiLp.single_apply, h]
    simp [ite_and]

/-- The two branch syndromes remain orthogonal even in the cross terms
of coherent errors. No unit value needs to be supplied to the decoder. -/
theorem six_cross (u v : (ZMod 6)ˣ) (i j k l : Fin 2) :
    ∑ e, ⟪sixDecoder.row e k, rotate u (pair 6 i)⟫_ℂ *
      conj ⟪sixDecoder.row e l, rotate v (pair 6 j)⟫_ℂ =
      if u = v ∧ i = k ∧ j = l then 1 else 0 := by
  have hi : ∀ u v : (ZMod 6)ˣ, (if u = 1 then (0 : Fin 4) else 1) =
      (if v = 1 then 0 else 1) ↔ u = v := by decide
  by_cases hik : i = k <;> by_cases hjl : j = l <;>
    simp [six_branch, hik, hjl, hi, eq_comm]

/-- Erasing the uniformly prepared unit control gives the identity logical
channel, including both off-diagonal entries. -/
theorem six_recovers : Recovers (pair 6) sixDecoder :=
  recovers_of_scalar (pair_code (m := 3) (by decide)).1
    (fun u e ↦ if e = (if u = 1 then 0 else 1) then 1 else 0) six_branch

/-- Every nonzero superposition of the two markers has two equal Schmidt weights. -/
theorem six_weights : Weights (pair 6) (fun _ ↦ 1 / 2) ∧ Full (pair 6) := by
  have h := (pair_code (m := 3) (by decide)).2.2
  have he : uniform 6 = fun _ ↦ 1 / 2 := by
    funext ψ
    simp [uniform, show Nat.totient 6 = 2 by decide]
  exact ⟨he ▸ h.1, h.2⟩

end TDCSG.Physics.PhaseCode

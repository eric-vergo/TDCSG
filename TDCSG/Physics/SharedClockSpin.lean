/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.SharedClockSpinBasic
public import Mathlib.Data.Fintype.Powerset

/-!
# Relative spin signs at the optimal shared-clock cost

On the full six-site register a relative mask is necessarily even. Five
full-turn changes inside the ten-block word realize every even mask.
-/

@[expose] public section

open Equiv TDCSG.Family TDCSG.Physics.SpinMask

namespace TDCSG.Physics.SharedClock

/-- The word `u` differs from `w` by this input sign mask over the six sites. -/
def RelativeSpin (u w : Word) (S : Finset (Fin 6)) : Prop :=
  ∀ (i : Fin 6) (v : SpinFiber), (eval 4 2 2 u).2 (position i, v) =
    (eval 4 2 2 w).2 (position i, if i ∈ S then -v else v)

private theorem relativeSpin_of_spinRun {u w : Word} {S : Finset (Fin 6)}
    (h : spinRun u = spinRun w * flipSpin S) : RelativeSpin u w S := by
  intro i v
  obtain ⟨t, ht⟩ := spinChart_surjective_fiber i v
  have hneg : spinChart (i, false) (-t) = (position i, -v) := by
    have hv := congrArg (fun x : SpinBundle ↦ (x.1, -x.2)) ht
    simpa [spinChart, Matrix.mulVec_neg] using hv
  have hm : spinChart (flipSpin S (i, false)) t =
      (position i, if i ∈ S then -v else v) := by
    by_cases hi : i ∈ S <;> simp only [spinChart_flip, hi, ite_true, ite_false, ht, hneg]
  rw [← ht, ← hm, eval_spinChart, eval_spinChart, h, Perm.mul_apply]

private theorem relativeSpin_unique {u w : Word} {S T : Finset (Fin 6)}
    (hS : RelativeSpin u w S) (hT : RelativeSpin u w T) : S = T := by
  ext i
  have h := (eval 4 2 2 w).2.injective
    ((hS i fun _ ↦ 1).symm.trans (hT i fun _ ↦ 1))
  have hv := congrArg (fun x : SpinBundle ↦ x.2 0) h
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> norm_num [hS, hT] at hv <;> simp [hS, hT]

/-- A relative mask preserves the full positional action. -/
theorem RelativeSpin.run_eq {u w : Word} {S : Finset (Fin 6)}
    (h : RelativeSpin u w S) (i : Fin 6) : run u i = run w i := by
  have he := congrArg Prod.fst (h i 0)
  rw [eval_fst, eval_fst] at he
  exact position_injective (by simpa only [eval_position] using he)

/-- Any two words with the same six-site permutation have a unique relative
sign mask on the full spin fibres, of even cardinality. -/
theorem relativeSpin_existsUnique {u w : Word} (h : ∀ i, run u i = run w i) :
    ∃! S : Finset (Fin 6), Even S.card ∧ RelativeSpin u w S := by
  have hb : baseRun u = baseRun w := by
    exact Perm.ext fun i ↦ by simpa only [baseRun_apply] using h i
  let d := (spinRun w)⁻¹ * spinRun u
  have hd (s : SpinLabel) : spinRun w (d s) = spinRun u s := by
    simp [d, Perm.mul_apply]
  have hf (s : SpinLabel) : (d s).1 = s.1 := by
    apply (baseRun w).injective
    rw [← spinRun_fst_baseRun, hd, spinRun_fst_baseRun, hb]
  have hc : Commute d (flipSpin Finset.univ) :=
    (commute_spinRun w).inv_left.mul_left (commute_spinRun u)
  let S := Finset.univ.filter (fun i ↦ (d (i, false)).2 = true)
  have hm (i : Fin 6) : (d (i, false)).2 = decide (i ∈ S) := by
    simp [S]
  have hdS : d = flipSpin S := by
    apply Perm.ext
    rintro ⟨i, e⟩
    have hfalse : d (i, false) = flipSpin S (i, false) := by
      rw [flipSpin_apply]
      exact Prod.ext (hf (i, false)) (by rw [hm]; by_cases hi : i ∈ S <;> simp [hi])
    cases e with
    | false => exact hfalse
    | true =>
      have he := congrArg (fun p : Perm SpinLabel ↦ p (i, false)) hc.eq
      simp only [Perm.mul_apply, flipSpin_apply, Finset.mem_univ, ite_true,
        Bool.not_false] at he
      rw [he, hfalse]
      by_cases hi : i ∈ S <;> simp [flipSpin_apply, hi]
  have hs : Perm.sign d = 1 := by
    simp [d, sign_spinRun, hb]
  rw [hdS, sign_flipSpin] at hs
  have heven : Even S.card :=
    (neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)).mp hs
  have hr : RelativeSpin u w S := relativeSpin_of_spinRun (by
    rw [← hdS]
    simp [d])
  exact ⟨S, ⟨heven, hr⟩, fun T hT ↦ relativeSpin_unique hT.2 hr⟩

/-- Every actual relative mask is even, with no length restriction. -/
theorem RelativeSpin.even {u w : Word} {S : Finset (Fin 6)} (h : RelativeSpin u w S) :
    Even S.card := by
  obtain ⟨T, ⟨he, ht⟩, _⟩ := relativeSpin_existsUnique h.run_eq
  simpa only [relativeSpin_unique h ht] using he

/-- The active support of a block, pulled back along its suffix in `ten`.
The index is zero-based in multiplication order. -/
def tenSupport (j : ℕ) : Finset (Fin 6) :=
  match ten[j]? with
  | none => ∅
  | some (b, _) => Finset.univ.filter (fun i ↦ spinActive b (run (ten.drop (j + 1)) i))

theorem tenSupport_basis :
    tenSupport 0 = {0, 1, 4, 5} ∧ tenSupport 1 = {2, 3, 4, 5} ∧
      tenSupport 2 = {0, 1, 2, 5} ∧ tenSupport 4 = {0, 2, 4, 5} ∧
      tenSupport 6 = {0, 1, 2, 4} := by decide +kernel

/-- The edited block indices in multiplication order. -/
def spinSlots : List ℕ := [0, 1, 2, 4, 6]

/-- Add a full turn to each of the five selected blocks whose bit is set. -/
def spinTen (r : Fin 32) : Word :=
  ten.zipIdx.map fun ((b, k), j) ↦ (b, k + if r.val.testBit (spinSlots.idxOf j) then
    (if b then 2 else 4) else 0)

/-- The symmetric difference of the transported supports at the selected blocks. -/
def spinTenMask (r : Fin 32) : Finset (Fin 6) :=
  Finset.univ.filter fun i ↦
    let selected := spinSlots.zipIdx.filter fun (j, k) ↦
      r.val.testBit k && decide (i ∈ tenSupport j)
    selected.length % 2 = 1

theorem spinTen_length (r : Fin 32) : (spinTen r).length = 10 := by simp [spinTen, ten]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
-- Replay the full twelve-label action for all 32 choices of block edits.
private theorem spinTen_action (r : Fin 32) :
    spinRun (spinTen r) = spinRun ten * flipSpin (spinTenMask r) := by
  apply Perm.ext
  revert r
  decide +kernel

/-- The actual modified word has exactly the indicated relative sign mask. -/
theorem spinTen_relative (r : Fin 32) : RelativeSpin (spinTen r) ten (spinTenMask r) :=
  relativeSpin_of_spinRun (spinTen_action r)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
-- Check every even subset of the six labels against the span of the five supports.
private theorem spinTen_cover (S : Finset (Fin 6)) (h : S.card % 2 = 0) :
    ∃ r : Fin 32, spinTenMask r = S := by
  revert S
  decide +kernel

/-- The swap at both phases determines the full positional permutation. -/
theorem swaps_iff_run_ten (w : Word) :
    swapAt (-(Real.pi / 4)) w ∧ swapAt (3 * Real.pi / 4) w ↔
      ∀ i, run w i = run ten i := by
  rw [left_iff, right_iff]
  have hl := (left_iff ten).mp ten_spec.2.1
  have hr := (right_iff ten).mp ten_spec.2.2
  constructor
  · rintro ⟨h, h'⟩ i
    rw [congrFun (run_complete w) i, congrFun (run_complete ten) i,
      h.1, h'.1, h'.2, hl.1, hr.1, hr.2]
  intro h
  simpa only [h] using And.intro hl hr

/-- A mask relative to the shared swap has optimal cost ten exactly when it is even.
The spin specification retains all six positional images, including the bays. -/
theorem relativeSpin_optimal (S : Finset (Fin 6)) :
    Optimal 10 (fun w ↦ RelativeSpin w ten S) ↔ Even S.card := by
  constructor
  · rintro ⟨⟨w, _, hw⟩, _⟩
    exact hw.even
  intro h
  obtain ⟨r, hr⟩ := spinTen_cover S (Nat.even_iff.mp h)
  refine ⟨⟨spinTen r, spinTen_length r, hr ▸ spinTen_relative r⟩, fun w hw ↦ ?_⟩
  exact shared_cost.2 w ((swaps_iff_run_ten w).mpr hw.run_eq)

end TDCSG.Physics.SharedClock

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.OrbitAttainmentBasic
import Mathlib.Tactic

/-! # The orbit converse from scalar compressions alone -/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder

namespace TDCSG.Physics.PairedLoss

open LossCirculation (lossBranch)

variable {X Y I : Type*} [Fintype Y] [Fintype I] [DecidableEq I]

private theorem pair_zero (B : Bool → Matrix Y I ℂ)
    (scalar : ∀ r s, ∃ c : ℂ, (B r)ᴴ * B s = c • 1)
    (small : ∀ t : ℂ, t * t = 1 → (B false + t • B true).rank < Fintype.card I) :
    ∀ r, B r = 0 := by
  choose c hc using scalar
  have hz (t : ℂ) (ht : t * t = 1) : B false + t • B true = 0 := by
    let a := (c false false + star t * c true false) +
      t * (c false true + star t * c true true)
    have hm : (B false + t • B true)ᴴ * (B false + t • B true) = a • 1 := by
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul,
        Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hc, a, add_smul,
        smul_add, smul_smul, mul_add]
    by_cases ha : a = 0
    · rw [ha, zero_smul] at hm
      exact Matrix.conjTranspose_mul_self_eq_zero.mp hm
    exact ((small t ht).ne (RouteOverlap.rank_encode_of_scalar _ ha hm)).elim
  have hp := hz 1 (by norm_num)
  have hm := hz (-1) (by norm_num)
  rw [one_smul] at hp
  rw [neg_smul, one_smul, ← sub_eq_add_neg, sub_eq_zero] at hm
  rw [hm, ← two_smul ℂ] at hp
  have h := (smul_eq_zero.mp hp).resolve_left (by norm_num)
  intro r
  cases r
  · exact hm.trans h
  · exact h

variable [Fintype X] [DecidableEq X]

omit [Fintype Y] [Fintype I] [DecidableEq I] [DecidableEq X] in
private theorem zero_at (lost : X → Bool) (kept : X → Y) (A : Matrix X I ℂ)
    (split : Function.Injective fun x ↦ (lost x, kept x))
    (x : X) (zero : lossBranch lost kept (lost x) * A = 0) (i : I) : A x i = 0 := by
  classical
  have h := congrArg (fun M : Matrix Y I ℂ ↦ M (kept x) i) zero
  rw [Matrix.mul_apply, Finset.sum_eq_single x] at h
  · simpa [lossBranch] using h
  · intro t _ ht
    have hn : ¬(lost t = lost x ∧ kept t = kept x) := fun h ↦ ht (split (Prod.ext h.1 h.2))
    simp [lossBranch, hn]
  · simp

/-- For each erased label only the four route Grams at that same label
are needed. No rank or normalization hypothesis is imposed on the nonzero
encoder branch. -/
theorem card_le_orbitBound_of_scalar (lost : Bool → X → Bool) (kept : Bool → X → Y)
    (R : X → X) (hR : Function.Involutive R)
    (transpose : ∀ x, lost true (R x) = lost false x)
    (reflect : ∀ x, kept true (R x) = kept false x)
    (split : Function.Injective fun x ↦ (lost false x, kept false x))
    (A : Matrix X I ℂ) (hne : A ≠ 0)
    (scalar : ∀ r s b, ∃ c : ℂ, (lossBranch (lost r) (kept r) b * A)ᴴ *
      (lossBranch (lost s) (kept s) b * A) = c • 1) :
    Fintype.card I ≤ orbitBound lost R := by
  classical
  have both := transpose_of_involutive hR transpose
  have hsplit (r : Bool) : Function.Injective fun x ↦ (lost r x, kept r x) := by
    cases r
    · exact split
    · intro x y h
      exact hR.injective (split (by simpa only [← transpose, ← reflect, hR x, hR y] using h))
  choose reps size cover using exists_diagonal_cover lost R
  let B (b r : Bool) := lossBranch (lost r) (kept r) b * A
  have bound (b : Bool) : Fintype.card I ≤ max ((oneSide lost b).card + (reps b).card)
      (reps (!b)).card := by
    by_contra! hk
    have hb := (le_max_left ..).trans_lt hk
    have hc := (le_max_right ..).trans_lt hk
    have hz : ∀ r, B b r = 0 := by
      apply pair_zero (B b) (fun r s ↦ scalar r s b)
      intro t ht
      dsimp only [B]
      rw [← Matrix.smul_mul, ← Matrix.add_mul]
      exact (Matrix.rank_mul_le_left _ _).trans_lt
        ((rank_add_smul_le_of_orbit_cover lost kept b R hR both reflect (reps b) (cover b)
          t ht).trans_lt hb)
    have hrow (r : Bool) (x : X) (h : lost r x = b) (i : I) : A x i = 0 :=
      zero_at (lost r) (kept r) A (hsplit r) x (h.symm ▸ hz r) i
    -- Mark the remaining diagonal on both routes. This eliminates the
    -- one-sided count from the second application of the rank bound.
    let mark (_ : Bool) (x : X) := decide (lost false x = !b ∧ lost true x = !b)
    have hmark (r : Bool) (x : X) : mark (!r) (R x) = mark r x := by
      simp only [mark, show lost false (R x) = lost true x from both true x,
        show lost true (R x) = lost false x from both false x, and_comm]
    have hcover (x : X) (hx : mark false x = true) (_ : mark true x = true) :
        x ∈ reps (!b) ∨ R x ∈ reps (!b) := by
      obtain ⟨hf, ht⟩ := of_decide_eq_true hx
      exact cover (!b) x hf ht
    have heq (r : Bool) : B (!b) r = lossBranch (mark r) (kept r) true * A := by
      ext y i
      dsimp only [B]
      rw [Matrix.mul_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hf : lost false x = b
      · simp [hrow false x hf]
      by_cases ht : lost true x = b
      · simp [hrow true x ht]
      have hne (v : Bool) (h : v ≠ b) : v = !b := by
        revert h
        cases v <;> cases b <;> decide
      have hr : lost r x = !b := by
        cases r
        · exact hne _ hf
        · exact hne _ ht
      have hm : mark r x = true := decide_eq_true ⟨hne _ hf, hne _ ht⟩
      simp [lossBranch, hr, hm]
    have hz' : ∀ r, B (!b) r = 0 := by
      apply pair_zero (B (!b)) (fun r s ↦ scalar r s (!b))
      intro t ht
      rw [heq, heq, ← Matrix.smul_mul, ← Matrix.add_mul]
      apply (Matrix.rank_mul_le_left _ _).trans_lt
      have h := rank_add_smul_le_of_orbit_cover mark kept true R hR hmark reflect
        (reps (!b)) hcover t ht
      have hm : oneSide mark true = ∅ := by
        ext x
        simp only [oneSide, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
        exact iff_false_intro fun hx ↦ hx.2 hx.1
      rw [hm, Finset.card_empty, zero_add] at h
      exact h.trans_lt hc
    apply hne
    ext x i
    by_cases hx : lost false x = b
    · exact hrow false x hx i
    · have hx' : lost false x = !b := by
        revert hx
        cases lost false x <;> cases b <;> decide
      exact zero_at _ _ A (hsplit false) x (hx'.symm ▸ hz' false) i
  have hf := bound false
  have ht := bound true
  have h₀ := size false
  have h₁ := size true
  have he := card_oneSide_eq hR both
  simp only [Bool.not_true, Bool.not_false] at hf ht
  dsimp only [orbitBound]
  omega

end TDCSG.Physics.PairedLoss

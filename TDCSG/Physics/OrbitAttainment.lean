/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.OrbitAttainmentDiagonal
public import TDCSG.Physics.OrbitAttainmentFlags
public import TDCSG.Physics.OrbitAttainmentMixed
public import TDCSG.Physics.OrbitAttainmentSplit
import Mathlib.Tactic

/-! # Sharp dimension of binary loss with a hidden reflection -/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.PairedLoss

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  (lost : Bool → X → Bool) (kept : Bool → X → Y)
  (R : X → X) (hR : Function.Involutive R)
  (transpose : ∀ x, lost true (R x) = lost false x)
  (reflect : ∀ x, kept true (R x) = kept false x)
  (inject : Function.Injective (kept false))
  (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)

include hR transpose reflect inject ha

/-- Every positive dimension up to the orbit bound is attained, even when
one route has zero probability. -/
theorem attainable_of_le_orbitBound {k : ℕ} (hk : 0 < k) (size : k ≤ orbitBound lost R) :
    attainable lost kept a k := by
  dsimp only [orbitBound] at size
  rcases le_max_iff.mp size with h | h
  · rcases le_max_iff.mp h with h | h
    · exact attainable_of_diagonal lost kept R hR transpose reflect false inject.injOn a ha hk h
    · exact attainable_of_diagonal lost kept R hR transpose reflect true inject.injOn a ha hk h
  · exact attainable_of_matching lost kept R hR transpose reflect inject a ha hk h

/-- Exact transmission of a positive logical dimension through the hidden
mixture is characterized by three finite counts. -/
theorem attainable_iff_le_orbitBound (nonzero : ∀ r, a r ≠ 0) {k : ℕ} (hk : 0 < k) :
    attainable lost kept a k ↔ k ≤ orbitBound lost R := by
  refine ⟨?_, attainable_of_le_orbitBound lost kept R hR transpose reflect inject a ha hk⟩
  rintro ⟨A, _, S, _, decode, complete, exact⟩
  simpa using card_le_orbitBound lost kept R hR transpose reflect
    (fun _ _ h ↦ inject (congrArg Prod.snd h)) a nonzero (fun _ : Unit ↦ A) decode complete exact

/-- On a nonempty input the largest exactly recoverable dimension is
`max (max s₀ s₁) (m + min s₀ s₁)`, counting diagonal orbits and off-diagonal pairs. -/
theorem isGreatest_orbitBound [Nonempty X] (nonzero : ∀ r, a r ≠ 0) :
    IsGreatest {k | attainable lost kept a k} (orbitBound lost R) := by
  have hp : 0 < orbitBound lost R := Nat.pos_of_ne_zero fun h ↦
    (not_isEmpty_of_nonempty X) ((orbitBound_eq_zero_iff hR
      (transpose_of_involutive hR transpose)).mp h)
  refine ⟨attainable_of_le_orbitBound lost kept R hR transpose reflect inject a ha hp le_rfl, ?_⟩
  intro k h
  rcases k.eq_zero_or_pos with rfl | hk
  · exact Nat.zero_le _
  · exact (attainable_iff_le_orbitBound lost kept R hR transpose reflect inject a ha
      nonzero hk).mp h

/-- A possibly complex pure flag of either route leaves the exact dimension
unchanged as long as the two normalized flags are nonorthogonal. -/
theorem flagAttainable_iff_le_orbitBound {Z : Type*} [Fintype Z] [DecidableEq Z]
    (nonzero : ∀ r, a r ≠ 0) (v : Bool → Z → ℂ)
    (unit : ∀ r, ∑ z, conj (v r z) * v r z = 1)
    (overlap : ∑ z, conj (v false z) * v true z ≠ 0)
    {k : ℕ} (hk : 0 < k) : flagAttainable lost kept a v k ↔ k ≤ orbitBound lost R := by
  constructor
  · rintro ⟨A, _, S, _, decode, complete, exact⟩
    simpa using exact.card_le_orbitBound R hR transpose reflect
      (fun _ _ h ↦ inject (congrArg Prod.snd h)) nonzero unit overlap complete
  · intro h
    exact flagAttainable_of_attainable lost kept a v unit
      (attainable_of_le_orbitBound lost kept R hR transpose reflect inject a ha hk h)

end TDCSG.Physics.PairedLoss

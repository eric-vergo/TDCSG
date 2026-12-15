/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SingleSwap
public import TDCSG.Physics.SingleSwapRecovery
import Mathlib.Tactic

/-! # Exact capacity bounds from the two diagonal orbit counts -/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.PairedLoss

variable {X Y : Type*} [Fintype X] [DecidableEq X]

/-- The complete diagonal orbits, represented by their sets of rows.
A fixed point contributes a singleton. -/
def diagonalOrbits (lost : Bool → X → Bool) (R : X → X) (b : Bool) : Finset (Finset X) :=
  (Finset.univ.filter fun x ↦ lost false x = b ∧ lost true x = b).image fun x ↦ {x, R x}

/-- The best of either diagonal alone and the off-diagonal pairs together
with a largest matching between the two families of diagonal orbits. -/
def orbitBound (lost : Bool → X → Bool) (R : X → X) : ℕ :=
  let s b := (diagonalOrbits lost R b).card
  max (max (s false) (s true)) ((oneSide lost false).card + min (s false) (s true))

variable {lost : Bool → X → Bool} {R : X → X} {b : Bool} {s : Finset X}

theorem mem_diagonalOrbits_iff :
    s ∈ diagonalOrbits lost R b ↔
      ∃ x, (lost false x = b ∧ lost true x = b) ∧ {x, R x} = s := by
  simp [diagonalOrbits]

theorem diagonalOrbit_nonempty (hs : s ∈ diagonalOrbits lost R b) : s.Nonempty := by
  obtain ⟨x, _, rfl⟩ := mem_diagonalOrbits_iff.mp hs
  exact ⟨x, by simp⟩

theorem diagonalOrbit_eq (hR : Function.Involutive R) (hs : s ∈ diagonalOrbits lost R b)
    {x : X} (hx : x ∈ s) : s = {x, R x} := by
  obtain ⟨y, _, rfl⟩ := mem_diagonalOrbits_iff.mp hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · rfl
  · rw [hR, Finset.pair_comm]

theorem diagonalOrbit_lost (transpose : ∀ r x, lost (!r) (R x) = lost r x)
    (hs : s ∈ diagonalOrbits lost R b) {x : X} (hx : x ∈ s) (r : Bool) :
    lost r x = b := by
  obtain ⟨y, ⟨h, h'⟩, rfl⟩ := mem_diagonalOrbits_iff.mp hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · cases r <;> assumption
  · cases r
    · exact (transpose true y).trans h'
    · exact (transpose false y).trans h

omit [DecidableEq X] in
theorem card_oneSide_eq (hR : Function.Involutive R)
    (transpose : ∀ r x, lost (!r) (R x) = lost r x) :
    (oneSide lost false).card = (oneSide lost true).card := by
  have h (e : Bool) (x : X) (hx : x ∈ oneSide lost e) : R x ∈ oneSide lost (!e) := by
    simp only [oneSide, Finset.mem_filter, Finset.mem_univ, true_and] at *
    rw [show lost false (R x) = lost true x from transpose true x,
      show lost true (R x) = lost false x from transpose false x, hx.1]
    revert hx
    cases e <;> cases lost true x <;> simp
  exact Finset.card_bij' (fun x _ ↦ R x) (fun x _ ↦ R x) (h false) (h true)
    (fun x _ ↦ hR x) (fun x _ ↦ hR x)

theorem orbitBound_eq_zero_iff (hR : Function.Involutive R)
    (transpose : ∀ r x, lost (!r) (R x) = lost r x) :
    orbitBound lost R = 0 ↔ IsEmpty X := by
  constructor
  · intro hz
    refine ⟨fun x ↦ ?_⟩
    dsimp only [orbitBound] at hz
    by_cases hx : lost true x = lost false x
    · have hp : 0 < (diagonalOrbits lost R (lost false x)).card :=
        Finset.card_pos.mpr ⟨_, mem_diagonalOrbits_iff.mpr ⟨x, ⟨rfl, hx⟩, rfl⟩⟩
      revert hp
      cases lost false x <;> omega
    · have hp : 0 < (oneSide lost (lost false x)).card :=
        Finset.card_pos.mpr ⟨x, by simp [oneSide, hx]⟩
      have he := card_oneSide_eq hR transpose
      revert hp
      cases lost false x <;> omega
  · intro h
    simp [orbitBound, diagonalOrbits, oneSide]

/-- One representative from each complete orbit covers the diagonal. -/
theorem exists_diagonal_cover (lost : Bool → X → Bool) (R : X → X) (b : Bool) :
    ∃ t : Finset X, t.card ≤ (diagonalOrbits lost R b).card ∧
      ∀ x, lost false x = b → lost true x = b → x ∈ t ∨ R x ∈ t := by
  classical
  let pick (u : diagonalOrbits lost R b) := (diagonalOrbit_nonempty u.property).choose
  refine ⟨Finset.univ.image pick, Finset.card_image_le.trans (by simp), ?_⟩
  intro x hx hx'
  let u : diagonalOrbits lost R b :=
    ⟨_, mem_diagonalOrbits_iff.mpr ⟨x, ⟨hx, hx'⟩, rfl⟩⟩
  have hp : pick u ∈ ({x, R x} : Finset X) := (diagonalOrbit_nonempty u.property).choose_spec
  have ht := Finset.mem_image_of_mem pick (Finset.mem_univ u)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · exact Or.inl (hp ▸ ht)
  · exact Or.inr (hp ▸ ht)

omit [Fintype X] [DecidableEq X] in
theorem transpose_of_involutive (hR : Function.Involutive R)
    (transpose : ∀ x, lost true (R x) = lost false x) (r : Bool) (x : X) :
    lost (!r) (R x) = lost r x := by
  cases r
  · exact transpose x
  · simpa only [Bool.not_true, hR x] using (transpose (R x)).symm

variable [Fintype Y] [DecidableEq Y]

/-- The numerical upper bound holds even for multiple encoder branches.
Here injectivity of the joint lost and kept record on one route suffices. -/
theorem card_le_orbitBound {I P D : Type*} [Fintype I] [Fintype P] [Fintype D]
    [DecidableEq I] (lost : Bool → X → Bool) (kept : Bool → X → Y)
    (R : X → X) (hR : Function.Involutive R)
    (transpose : ∀ x, lost true (R x) = lost false x)
    (reflect : ∀ x, kept true (R x) = kept false x)
    (split : Function.Injective fun x ↦ (lost false x, kept false x))
    (a : Bool → ℂ) (ha : ∀ r, a r ≠ 0)
    (encode : P → Matrix X I ℂ) (decode : D → Matrix I Y ℂ)
    (complete : ∑ d, (decode d)ᴴ * decode d = 1)
    (exact : CrossCell.Exact lost kept a encode decode) : Fintype.card I ≤ orbitBound lost R := by
  have both := transpose_of_involutive hR transpose
  have hsplit (r : Bool) : Function.Injective fun x ↦ (lost r x, kept r x) := by
    cases r
    · exact split
    · intro x y h
      exact hR.injective (split (by simpa only [← transpose, ← reflect, hR x, hR y] using h))
  choose reps size cover using exists_diagonal_cover lost R
  obtain ⟨hf, ht⟩ := card_le_of_binary_orbit_covers lost kept R hR both reflect hsplit reps
    cover a ha encode decode complete exact
  have he := card_oneSide_eq hR both
  have h₀ := size false
  have h₁ := size true
  dsimp only [orbitBound]
  omega

omit [DecidableEq X] in
/-- Exact isometric transmission with a complete decoder. The construction
uses one or two image branches and one completion branch per receiver word. -/
def attainable (lost : Bool → X → Bool) (kept : Bool → X → Y) (a : Bool → ℂ) (k : ℕ) : Prop :=
  ∃ A : Matrix X (Fin k) ℂ, Aᴴ * A = 1 ∧
    ∃ (S : Type) (_ : Fintype S) (decode : S ⊕ Y → Matrix (Fin k) Y ℂ),
      (∑ d, (decode d)ᴴ * decode d = 1) ∧
        CrossCell.Exact lost kept a (fun _ : Unit ↦ A) decode

omit [DecidableEq X] in
/-- Completeness at logical dimension zero is possible exactly on an empty receiver. -/
theorem attainable_zero_iff (lost : Bool → X → Bool) (kept : Bool → X → Y) (a : Bool → ℂ) :
    attainable lost kept a 0 ↔ IsEmpty Y := by
  constructor
  · rintro ⟨A, _, S, _, decode, h, _⟩
    refine ⟨fun y ↦ ?_⟩
    have := congrArg (fun M : Matrix Y Y ℂ ↦ M y y) h
    simp [Matrix.sum_apply] at this
  · intro h
    exact ⟨0, Subsingleton.elim .., Unit, inferInstance, 0, Subsingleton.elim ..,
      fun i ↦ Fin.elim0 i⟩

end TDCSG.Physics.PairedLoss

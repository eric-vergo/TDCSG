/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Hidden locations in a finite router

Joint injectivity of the packed output words identifies both the route and
the input row on the occupied output subspace.
-/

@[expose] public noncomputable section

open scoped ComplexConjugate

namespace TDCSG.Physics.HiddenLocation

variable {G X E R M : Type*}

/-- Appending a coherent marker to a jointly injective record preserves
joint injectivity. -/
theorem injective_marked (kept : G → X → R) (mark : G → X → M)
    (h : Function.Injective fun p : G × X ↦ kept p.1 p.2) :
    Function.Injective fun p : G × X ↦ (kept p.1 p.2, mark p.1 p.2) :=
  fun _ _ he ↦ h (congrArg Prod.fst he)

variable [Fintype X]

/-- Entries when the route is retained coherently and the lost register
is traced out. All routes use the same bases for the lost and packed words. -/
def coherent (a : G → ℂ) (lost : G → X → E) (kept : G → X → R)
    (ρ : Matrix X X ℂ) : Matrix (G × R) (G × R) ℂ := by
  classical
  exact Matrix.of fun p q ↦ ∑ x, ∑ y,
    if lost p.1 x = lost q.1 y ∧ kept p.1 x = p.2 ∧ kept q.1 y = q.2 then
      a p.1 * conj (a q.1) * ρ x y else 0

/-- With the route kept coherently, the two erased words may match even
when they come from different routes. -/
theorem coherent_on_image [DecidableEq E] (a : G → ℂ)
    (lost : G → X → E) (kept : G → X → R) (h : ∀ s, Function.Injective (kept s))
    (ρ : Matrix X X ℂ) (s t : G) (x y : X) :
    coherent a lost kept ρ (s, kept s x) (t, kept t y) =
      if lost s x = lost t y then a s * conj (a t) * ρ x y else 0 := by
  classical
  have hk (g : G) (v w : X) : kept g v = kept g w ↔ v = w :=
    ⟨fun he ↦ h g he, congrArg (kept g)⟩
  simp only [coherent, Matrix.of_apply, hk]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · simp
    · intro v _ hv
      simp [hv]
    · simp
  · intro v _ hv
    simp [hv]
  · simp

variable [Fintype G]

/-- Entries of the routed output after tracing the route and lost registers. -/
def packed (a : G → ℂ) (lost : G → X → E) (kept : G → X → R)
    (ρ : Matrix X X ℂ) (r u : R) : ℂ :=
  ∑ s, coherent a lost kept ρ (s, r) (s, u)

/-- If the packed words identify the route and row jointly, off-diagonal
location blocks vanish and the same-route entries are those of flagged loss. -/
theorem packed_on_image [DecidableEq G] [DecidableEq E] (a : G → ℂ)
    (lost : G → X → E) (kept : G → X → R)
    (h : Function.Injective fun p : G × X ↦ kept p.1 p.2)
    (ρ : Matrix X X ℂ) (s t : G) (x y : X) :
    packed a lost kept ρ (kept s x) (kept t y) =
      if s = t then
        if lost s x = lost t y then a s * conj (a s) * ρ x y else 0
      else 0 := by
  classical
  have hk (g k : G) (v w : X) : kept g v = kept k w ↔ g = k ∧ v = w := by
    constructor
    · intro he
      exact Prod.mk.inj (h he : (g, v) = (k, w))
    · rintro ⟨rfl, rfl⟩
      rfl
  simp only [packed, coherent, Matrix.of_apply]
  rw [Finset.sum_eq_single s]
  · by_cases hs : s = t
    · subst t
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]
        · simp
        · intro v _ hv
          simp [hk, hv]
        · simp
      · intro v _ hv
        simp [hk, hv]
      · simp
    · simp [hk, hs]
  · intro g _ hg
    simp [hk, hg]
  · simp

/-- In the row basis a decoder that discards the identified route has a
logical entry multiplier equal to the weight of matching erased records. -/
theorem decoded_entries [DecidableEq E] (a : G → ℂ)
    (lost : G → X → E) (kept : G → X → R)
    (h : Function.Injective fun p : G × X ↦ kept p.1 p.2)
    (ρ : Matrix X X ℂ) (x y : X) :
    (∑ s, packed a lost kept ρ (kept s x) (kept s y)) =
      (∑ s, if lost s x = lost s y then a s * conj (a s) else 0) * ρ x y := by
  classical
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [packed_on_image a lost kept h]
  by_cases hs : lost s x = lost s y <;> simp [hs]

/-- A common erased record on each route gives exact recovery of all
matrix entries on the indicated rows. -/
theorem decoded_eq_of_common (a : G → ℂ) (lost : G → X → E) (kept : G → X → R)
    (h : Function.Injective fun p : G × X ↦ kept p.1 p.2)
    (ha : ∑ s, a s * conj (a s) = 1)
    (ρ : Matrix X X ℂ) (x y : X) (hxy : ∀ s, lost s x = lost s y) :
    (∑ s, packed a lost kept ρ (kept s x) (kept s y)) = ρ x y := by
  classical
  rw [decoded_entries a lost kept h]
  simp [hxy, ha]

end TDCSG.Physics.HiddenLocation

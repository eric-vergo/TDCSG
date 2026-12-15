/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.OrbitAttainmentBasic
import Mathlib.Tactic

/-! # Matching reflected orbits between erased labels -/

@[expose] public noncomputable section

open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.PairedLoss

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

/-- A column spreads half its mass uniformly over each of two nonempty sets.
Reflection can preserve a set or take it to the other label, provided the
corresponding sizes agree. -/
private theorem attainable_of_sets (lost : Bool → X → Bool) (kept : Bool → X → Y)
    (R : X → X) (hR : Function.Involutive R)
    (transpose : ∀ x, lost true (R x) = lost false x)
    (reflect : ∀ x, kept true (R x) = kept false x)
    (inject : Function.Injective (kept false))
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    {k : ℕ} (hk : 0 < k) (p : Bool → Fin k → Finset X)
    (nonempty : ∀ b i, (p b i).Nonempty)
    (label : ∀ b i x, x ∈ p b i → lost false x = b)
    (unique : ∀ b i j x, x ∈ p b i → x ∈ p b j → i = j)
    (stable : ∀ b i x, x ∈ p b i →
      R x ∈ p (lost true x) i ∧ (p (lost true x) i).card = (p b i).card) :
    attainable lost kept a k := by
  classical
  have : NeZero k := ⟨hk.ne'⟩
  let used (x : X) := ∃ i, x ∈ p (lost false x) i
  let owner (x : X) : Option (Fin k) := if h : used x then some h.choose else none
  let mass (x : X) : ℚ := if h : used x then 1 / 2 / (p (lost false x) h.choose).card else 0
  have howner (x : X) (i : Fin k) : owner x = some i ↔ x ∈ p (lost false x) i := by
    by_cases h : used x
    · simp only [owner, dite_eq_left h, Option.some.injEq]
      exact ⟨fun hi ↦ hi ▸ h.choose_spec, unique _ _ _ x h.choose_spec⟩
    · simp [owner, h, show x ∉ p (lost false x) i from fun hx ↦ h ⟨_, hx⟩]
  have hmass (b : Bool) (i : Fin k) (x : X) (hx : x ∈ p b i) :
      mass x = 1 / 2 / (p b i).card := by
    have hl := label b i x hx
    have h : used x := ⟨i, hl.symm ▸ hx⟩
    have hi := (howner x i).mpr (hl.symm ▸ hx)
    simp only [owner, dite_eq_left h, Option.some.injEq] at hi
    unfold mass
    rw [dite_eq_left h, hi, hl]
  have both := transpose_of_involutive hR transpose
  have inv (x : X) : owner (R x) = owner x ∧ mass (R x) = mass x := by
    by_cases h : used x
    · obtain ⟨i, hx⟩ := h
      obtain ⟨hr, hc⟩ := stable _ i x hx
      have hr' : R x ∈ p (lost false (R x)) i := (both true x).symm ▸ hr
      rw [(howner (R x) i).mpr hr', (howner x i).mpr hx, hmass _ _ _ hr, hmass _ _ _ hx, hc]
      exact ⟨rfl, rfl⟩
    · have hn : ¬used (R x) := by
        rintro ⟨i, hi⟩
        have hr := (stable _ i (R x) hi).1
        rw [hR x, transpose] at hr
        exact h ⟨_, hr⟩
      simp [owner, mass, h, hn]
  have bal (b : Bool) (i : Fin k) :
      (∑ x ∈ Finset.univ.filter (fun x ↦ lost false x = b ∧ owner x = some i),
        mass x) = 1 / 2 := by
    have hs : Finset.univ.filter (fun x ↦ lost false x = b ∧ owner x = some i) = p b i := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, howner]
      exact ⟨fun h ↦ h.1 ▸ h.2, fun hx ↦ ⟨label b i x hx, (label b i x hx).symm ▸ hx⟩⟩
    have hn : ((p b i).card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr (nonempty b i)).ne'
    rw [hs, Finset.sum_congr rfl (hmass b i), Finset.sum_const, nsmul_eq_mul]
    field_simp
  obtain ⟨A, hA, decode, complete, exact⟩ :=
    exact_of_rational_mass_rows lost kept (Function.Embedding.refl X) lost
      (Function.Embedding.refl Bool) (fun _ _ ↦ rfl) R hR transpose reflect inject owner
      (fun x ↦ (inv x).1) mass (fun x ↦ by unfold mass; split <;> positivity)
      (fun x ↦ (inv x).2) bal a ha
  exact ⟨A, hA, Bool, inferInstance, decode, complete, exact⟩

variable [DecidableEq X]

/-- Use all off-diagonal pairs and a matching between the two diagonal orbit
families. Any subset of those columns can be retained. -/
theorem attainable_of_matching (lost : Bool → X → Bool) (kept : Bool → X → Y)
    (R : X → X) (hR : Function.Involutive R)
    (transpose : ∀ x, lost true (R x) = lost false x)
    (reflect : ∀ x, kept true (R x) = kept false x)
    (inject : Function.Injective (kept false))
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    {k : ℕ} (hk : 0 < k)
    (size : k ≤ (oneSide lost false).card +
      min (diagonalOrbits lost R false).card (diagonalOrbits lost R true).card) :
    attainable lost kept a k := by
  classical
  have both := transpose_of_involutive hR transpose
  let n := min (diagonalOrbits lost R false).card (diagonalOrbits lost R true).card
  have he (b : Bool) : Nonempty (Fin n ↪ diagonalOrbits lost R b) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe]
    cases b
    · exact min_le_left ..
    · exact min_le_right ..
  let f (b : Bool) := (he b).some
  let U := ↥(oneSide lost false)
  let off (b : Bool) (u : U) : X := if b then R u else u
  have hoff (b : Bool) (u : U) :
      lost false (off b u) = b ∧ lost true (off b u) = !b ∧ R (off b u) = off (!b) u := by
    have hu := u.property
    simp only [oneSide, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have ht : lost true u = true := by simpa using hu.2
    cases b
    · exact ⟨hu.1, ht, rfl⟩
    · exact ⟨(both true u).trans ht, (both false u).trans hu.1, hR u⟩
  let p (b : Bool) : U ⊕ Fin n → Finset X :=
    Sum.elim (fun u ↦ {off b u}) (fun i ↦ (f b i).val)
  have nonempty (b : Bool) (j : U ⊕ Fin n) : (p b j).Nonempty := by
    cases j with
    | inl u => exact Finset.singleton_nonempty _
    | inr i => exact diagonalOrbit_nonempty (f b i).property
  have label (b : Bool) (j : U ⊕ Fin n) (x : X) (hx : x ∈ p b j) : lost false x = b := by
    cases j with
    | inl u =>
      have hx' : x = off b u := Finset.mem_singleton.mp hx
      exact hx'.symm ▸ (hoff b u).1
    | inr i => exact diagonalOrbit_lost both (f b i).property hx false
  have separate (b : Bool) (u : U) (i : Fin n) (x : X)
      (hu : x ∈ p b (.inl u)) (hi : x ∈ p b (.inr i)) : False := by
    have hx : x = off b u := Finset.mem_singleton.mp hu
    have ht := diagonalOrbit_lost both (f b i).property hi true
    rw [hx, (hoff b u).2.1] at ht
    cases b <;> contradiction
  have unique (b : Bool) (i j : U ⊕ Fin n) (x : X) (hx : x ∈ p b i) (hy : x ∈ p b j) :
      i = j := by
    cases i with
    | inl u =>
      cases j with
      | inl v =>
        have h : off b u = off b v :=
          (Finset.mem_singleton.mp hx).symm.trans (Finset.mem_singleton.mp hy)
        apply congrArg Sum.inl
        apply Subtype.ext
        cases b
        · exact h
        · exact hR.injective h
      | inr j => exact (separate b u j x hx hy).elim
    | inr i =>
      cases j with
      | inl u => exact (separate b u i x hy hx).elim
      | inr j =>
        apply congrArg Sum.inr
        apply (f b).injective
        exact Subtype.ext ((diagonalOrbit_eq hR (f b i).property hx).trans
          (diagonalOrbit_eq hR (f b j).property hy).symm)
  have stable (b : Bool) (j : U ⊕ Fin n) (x : X) (hx : x ∈ p b j) :
      R x ∈ p (lost true x) j ∧ (p (lost true x) j).card = (p b j).card := by
    cases j with
    | inl u =>
      have hx' : x = off b u := Finset.mem_singleton.mp hx
      rw [hx', (hoff b u).2.1, (hoff b u).2.2]
      simp [p]
    | inr i =>
      rw [diagonalOrbit_lost both (f b i).property hx true]
      refine ⟨?_, rfl⟩
      change R x ∈ (f b i).val
      rw [diagonalOrbit_eq hR (f b i).property hx]
      simp
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card (U ⊕ Fin n) by simpa [U, n])
  exact attainable_of_sets lost kept R hR transpose reflect inject a ha hk
    (fun b i ↦ p b (g i)) (fun b i ↦ nonempty b (g i)) (fun b i ↦ label b (g i))
    (fun b i j x hx hy ↦ g.injective (unique b (g i) (g j) x hx hy))
    (fun b i ↦ stable b (g i))

end TDCSG.Physics.PairedLoss

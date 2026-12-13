/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Basic

/-!
# Switch walks in prescribed cosets

Fix both the subgroup and the finite set of representatives. The phase can vary with
the radius, and the walk must visit infinitely many distinct pulled-back centres.
-/

@[expose] public section

open Complex Set
open scoped Real

namespace TDCSG.CriticalRadius

/-- The radii admitting an infinite-range switch walk in the cosets of `H` represented by `A`. -/
def cosetWalkRadii (n : ℕ) (A : Finset ℂ) (H : AddSubgroup ℂ) : Set ℝ :=
  {r | ∃ (p : ℂ) (a c : ℕ → ℂ), (range a).Infinite ∧
    (∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ)) ∧
    (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
    (∀ i, dist p (a i) ≤ r) ∧
    ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i}

variable {n : ℕ} {A : Finset ℂ} {H : AddSubgroup ℂ} {r s : ℝ}

/-- Translating the phase and every pulled-back centre preserves the radius of a walk. -/
theorem mem_cosetWalkRadii_of_translate {p : ℂ} {a c : ℕ → ℂ} (t : ℂ)
    (hinf : (range a).Infinite) (hcover : ∀ i, ∃ b ∈ A, a i + t - b ∈ H)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    r ∈ cosetWalkRadii n A H := by
  refine ⟨p + t, fun i ↦ a i + t, c, ?_, ?_, hcenter, ?_, ?_⟩
  · rw [range_comp' (· + t) a]
    exact hinf.image (add_left_injective t).injOn
  · intro i
    obtain ⟨b, hb, h⟩ := hcover i
    exact ⟨b, hb, ⟨_, h⟩, (add_sub_cancel ..).symm⟩
  · simpa only [dist_add_right] using hactive
  · simpa only [add_sub_add_right_eq_sub] using hstep

/-- If a translate of a coset cover refines another cover, every radius for the finer
cover works for the coarser one, by translating the phase and centres together. -/
theorem cosetWalkRadii_subset_of_translate {B : Finset ℂ} {J : AddSubgroup ℂ}
    (hJ : J ≤ H) (t : ℂ) (hB : ∀ b ∈ B, ∃ a ∈ A, ∃ z : H, b + t = a + (z : ℂ)) :
    cosetWalkRadii n B J ⊆ cosetWalkRadii n A H := by
  rintro r ⟨p, x, c, hinf, hcover, hcenter, hactive, hstep⟩
  refine mem_cosetWalkRadii_of_translate t hinf (fun i ↦ ?_) hcenter hactive hstep
  obtain ⟨b, hb, z, hz⟩ := hcover i
  obtain ⟨a, ha, w, hw⟩ := hB b hb
  refine ⟨a, ha, ?_⟩
  rw [hz, add_right_comm, hw, add_assoc, add_sub_cancel_left]
  exact H.add_mem w.2 (hJ z.2)

/-- At order zero the difference between pulled-back and physical centre is constant. -/
theorem cosetWalkRadii_zero_order (A : Finset ℂ) (H : AddSubgroup ℂ) :
    cosetWalkRadii 0 A H = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro r ⟨p, a, c, hinf, -, hcenter, -, hstep⟩
  have heq (i : ℕ) : a i = a 0 - c 0 + c i := by
    induction i with
    | zero => rw [sub_add_cancel]
    | succ i ih =>
      obtain ⟨k, hk⟩ := hstep i
      simp only [Nat.cast_zero, div_zero, neg_zero, exp_zero, one_pow, one_mul] at hk
      linear_combination hk + ih
  have hfin : ({leftCenter, rightCenter} : Set ℂ).Finite := (finite_singleton _).insert _
  refine hinf ((hfin.image (a 0 - c 0 + ·)).subset ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨_, hcenter i, (heq i).symm⟩

/-- A walk in prescribed cosets remains admissible at larger radii. -/
theorem mem_cosetWalkRadii_of_le (hrs : r ≤ s) (hr : r ∈ cosetWalkRadii n A H) :
    s ∈ cosetWalkRadii n A H := by
  obtain ⟨p, a, c, hinf, hcover, hcenter, hactive, hstep⟩ := hr
  exact ⟨p, a, c, hinf, hcover, hcenter, fun i ↦ (hactive i).trans hrs, hstep⟩

/-- Every radius supporting a walk in prescribed cosets is nonnegative. -/
theorem nonneg_of_mem_cosetWalkRadii (hr : r ∈ cosetWalkRadii n A H) : 0 ≤ r := by
  obtain ⟨_, _, _, -, -, -, hactive, -⟩ := hr
  exact dist_nonneg.trans (hactive 0)

/-- The admissible radii in prescribed cosets are bounded below, even when empty. -/
theorem bddBelow_cosetWalkRadii (n : ℕ) (A : Finset ℂ) (H : AddSubgroup ℂ) :
    BddBelow (cosetWalkRadii n A H) :=
  ⟨0, fun _ ↦ nonneg_of_mem_cosetWalkRadii⟩

end TDCSG.CriticalRadius

end

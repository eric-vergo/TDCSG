/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.DenseCosetOrders
public import TDCSG.CriticalRadius.FixedCosetWalk
import TDCSG.CriticalRadius.SplitTriangle

/-!
# Normalizing dense coset walks

Selecting an injective ray from a walk of infinite range and translating its pulled-back
centres together with the seed preserves a finite coset cover by the same subgroup.
-/

@[expose] public section

open Complex Set

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r : ℝ} {p c₀ : ℂ} {H : AddSubgroup ℂ}

/-- A dense coset walk admits an injective ray normalized at its initial physical centre. -/
theorem HasDenseCosetWalk.exists_hasCosetSwitchRay (h : HasDenseCosetWalk n r) :
    ∃ (p c₀ : ℂ) (H : AddSubgroup ℂ) (k : H →+ ℤ), Dense (H : Set ℂ) ∧
      (∀ (B : ℤ) (R : ℝ), {z : H | |k z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
      HasCosetSwitchRay n r p c₀ H := by
  classical
  have hn := h.order_ne_zero
  obtain ⟨p, a, c, A, H, k, hdense, hproper, hinf, hcover, hc, hactive, hstep⟩ := h
  obtain ⟨b, d, hinj, hsub, hstep'⟩ :=
    exists_injective_switch_walk_in_range hn hinf hc hactive hstep
  have hvis (i : ℕ) : ∃ j, a j = b i ∧ c j = d i := by
    obtain ⟨j, he⟩ := hsub (mem_range_self i)
    exact ⟨j, Prod.mk.inj he⟩
  choose j hj hj' using hvis
  let z := d 0 - b 0
  refine ⟨p + z, d 0, H, k, hdense, hproper, fun i ↦ b i + z, d, A.image (· + z),
    add_sub_cancel _ _, rfl, ⟨?_, fun i ↦ hj' i ▸ hc (j i), ?_, ?_⟩, ?_⟩
  · intro i l he
    obtain ⟨hb, hd⟩ := Prod.mk.inj he
    exact hinj (Prod.ext (add_right_cancel hb) hd)
  · intro i
    rw [dist_add_right, ← hj]
    exact hactive _
  · intro i
    simpa only [add_sub_add_right_eq_sub] using hstep' i
  · intro i
    obtain ⟨u, hu, huH⟩ := hcover (j i)
    exact ⟨u + z, Finset.mem_image_of_mem _ hu, by rw [add_sub_add_right_eq_sub, ← hj]; exact huH⟩

/-- A normalized coset ray gives a dense coset walk when its subgroup is dense and
has a proper integer height. -/
theorem HasCosetSwitchRay.hasDenseCosetWalk (h : HasCosetSwitchRay n r p c₀ H)
    {k : H →+ ℤ} (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |k z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) :
    HasDenseCosetWalk n r := by
  obtain ⟨a, c, A, -, -, hray, hcover⟩ := h
  exact ⟨p, a, c, A, H, k, hdense, hproper, hray.infinite_range_pulledBack, hcover,
    hray.center, hray.active, hray.step⟩

end TDCSG.CriticalRadius

end

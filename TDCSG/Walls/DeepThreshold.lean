/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.DeepClearance
public import TDCSG.Walls.DeepRing

/-!
# The sharp contact radius for simple middle-level walks
-/

@[expose] public section

open scoped goldenRatio

namespace TDCSG.Five.Label

private theorem deep_chain_sites {u : ℂ} {B : ℝ} {l : List Label} {a b : Label}
    (h : (a :: b :: l).IsChain (DeepNeighbor u B)) :
    ∀ c ∈ a :: b :: l, (∃ x, GridClosed u x c) ∧ Deep c := by
  induction l generalizing a b with
  | nil =>
      obtain ⟨he, -⟩ := List.isChain_cons_cons.mp h
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨he.1.1.1, he.2.1⟩
      · exact ⟨he.1.2.1.1, he.2.2⟩
  | cons d l ih =>
      obtain ⟨he, ht⟩ := List.isChain_cons_cons.mp h
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨he.1.1.1, he.2.1⟩
      · exact ih ht c hc

/-- Every simple middle-level walk has a terminal contact strictly outside
all prior disks precisely below twice the inverse golden ratio. -/
theorem deep_walk_exposure_iff {r : ℝ} (hr : 0 < r) :
    (∀ {u : ℂ} {B : ℝ} {l : List Label} {a : Label}, GenericShift u →
      (l ++ [a]).IsChain (DeepNeighbor u B) → (l ++ [a]).Nodup →
      ∃ z : ℂ, ‖z - 2 * proj a‖ = r ∧ ∀ b ∈ l, r < ‖z - 2 * proj b‖) ↔
      r < 2 * (φ - 1) := by
  constructor
  · intro h
    by_contra! hr'
    have hu : ‖(101 : ℂ)⁻¹‖ ≤ 1 / 100 := by
      rw [norm_inv, Complex.norm_ofNat]
      norm_num
    obtain ⟨B, hB⟩ := deepRing_deepChain hu
    obtain ⟨z, hz, hout⟩ := h (genericShift_inv_natCast (N := 101) (by decide))
      (deepRing_append_endpoint ▸ hB) (deepRing_append_endpoint ▸ deepRing_nodup)
    obtain ⟨b, hb, hc⟩ := deepRing_covered hr' hz
    exact (hout b hb).not_ge hc
  · intro hr' u B l a hu hchain hdistinct
    let z := 2 * proj a + r * deepGap a
    refine ⟨z, ?_, ?_⟩
    · rw [show z - 2 * proj a = r * deepGap a by unfold z; ring, norm_mul, norm_deepGap,
        mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    · intro b hb
      have h : ∀ c ∈ l ++ [a], (∃ x, GridClosed u x c) ∧ Deep c := by
        cases l with
        | nil => simp at hb
        | cons d l =>
            cases l with
            | nil => exact deep_chain_sites hchain
            | cons e l => exact deep_chain_sites hchain
      obtain ⟨⟨x, hx⟩, ha⟩ := h a (by simp)
      obtain ⟨⟨y, hy⟩, hb'⟩ := h b (List.mem_append_left _ hb)
      have hne : a ≠ b := by
        rintro rfl
        exact (List.nodup_append.mp hdistinct).2.2 a hb a (by simp) rfl
      rw [norm_sub_rev, show 2 * proj b - z = 2 * (proj b - proj a) - r * deepGap a by
        unfold z
        ring]
      exact deep_clearance hu hx hy ha hb' hne hr hr' 

end TDCSG.Five.Label

end

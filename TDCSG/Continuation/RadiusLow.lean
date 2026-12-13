/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.RadiusShort
public import TDCSG.Continuation.GermFullness
import TDCSG.Supercritical.Necklace

/-!
# Fullness below and at the secant bound

The one-turn and two-turn source domains are open pieces of the overlap of source
and target. The no-return theorem separates each piece from the other possible
source and target choices. Connected continuation thus stays in the same piece.
-/

public section

open Metric Set TDCSG.Supercritical
open scoped Real

namespace TDCSG.Continuation

variable {n : ℕ} {r : ℝ} {x c d : ℂ} {f g : ℂ → ℂ} {U : Set ℂ}

private theorem split_union (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ)) (hne : c ≠ d) :
    openUnion r = ball c r ∪ ball d r := by
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · exact (hne rfl).elim
  · rfl
  · exact union_comm _ _
  · exact (hne rfl).elim

private theorem one_turn_subset (hn : 5 ≤ n) (hr : r ≤ (Real.cos (π / n))⁻¹)
    (hf : DiskTurn n c f) (hne : f ≠ id) (hx : x ∈ ball c r)
    (hsub : U ⊆ openUnion r ∩ f ⁻¹' openUnion r) (hU : IsPreconnected U) (h : x ∈ U) :
    U ⊆ ball c r := by
  obtain ⟨d, hd, hcd⟩ : ∃ d ∈ ({leftCenter, rightCenter} : Set ℂ), c ≠ d := by
    rcases hf.1 with h | h
    · exact ⟨rightCenter, by simp, by rw [h]; norm_num [leftCenter, rightCenter]⟩
    · have he : c = rightCenter := h
      exact ⟨leftCenter, by simp, by rw [he]; norm_num [leftCenter, rightCenter]⟩
  rw [split_union hf.1 hd hcd] at hsub
  refine hU.subset_left_of_subset_union (v := ball d r ∩ f ⁻¹' ball d r) isOpen_ball
    (isOpen_ball.inter (isOpen_ball.preimage hf.continuous)) ?_ ?_ ⟨x, h, hx⟩
  · exact disjoint_left.mpr fun _ hy hz ↦ hf.excludes hn hr hne hd hcd hy hz.1 hz.2
  · intro y hy
    obtain ⟨ha, hb⟩ := hsub hy
    rcases ha with ha | ha
    · exact Or.inl ha
    rcases hb with hb | hb
    · exact Or.inl (hf.mem_iff.mp hb)
    · exact Or.inr ⟨ha, hb⟩

private theorem two_turn_subset (hn : 5 ≤ n) (hr : r ≤ (Real.cos (π / n))⁻¹)
    (hf : DiskTurn n c f) (hg : DiskTurn n d g) (hcd : c ≠ d) (hf' : f ≠ id) (hg' : g ≠ id)
    (hx : x ∈ ball c r) (hy : f x ∈ ball d r)
    (hsub : U ⊆ openUnion r ∩ (g ∘ f) ⁻¹' openUnion r) (hU : IsPreconnected U) (h : x ∈ U) :
    U ⊆ ball c r ∩ f ⁻¹' ball d r := by
  rw [split_union hf.1 hg.1 hcd] at hsub
  refine hU.subset_left_of_subset_union (isOpen_ball.inter (isOpen_ball.preimage hf.continuous))
    ((isOpen_ball (x := d) (ε := r)).union
      ((isOpen_ball (x := c) (ε := r)).preimage (hg.continuous.comp hf.continuous)))
    ?_ ?_ ⟨x, h, hx, hy⟩
  · apply disjoint_left.mpr
    rintro z ⟨ha, hb⟩ (hc | hc)
    · exact hf.excludes hn hr hf' hg.1 hcd ha hc hb
    · exact hg.excludes hn hr hg' hf.1 hcd.symm hb (hf.mem_iff.mpr ha) hc
  · intro z hz
    obtain ⟨ha, hb⟩ := hsub hz
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · exact Or.inr (Or.inr hb)
      · exact Or.inl ⟨ha, hg.mem_iff.mp hb⟩
    · exact Or.inr (Or.inl ha)

/-- Even at the secant bound, every connected part of the overlap meeting a strict
realization domain is contained in that domain. -/
theorem full_of_le_secant (hn : 5 ≤ n) (hr : r ≤ (Real.cos (π / n))⁻¹) : Full n r := by
  rintro g U hsub hU ⟨x, hx, hstrict⟩ z hz
  cases (strictDomain_iff_short hn hr).mp hstrict with
  | refl => exact Short.strict hn .refl
  | one hf ha =>
    by_cases he : g = id
    · subst g
      exact Short.strict hn .refl
    exact hf.strict hn (one_turn_subset hn hr hf he ha hsub hU hx hz)
  | two hf hg hcd hf' hg' ha hb =>
    obtain ⟨hp, hq⟩ := two_turn_subset hn hr hf hg hcd hf' hg' ha hb hsub hU hx hz
    exact strict_comp (hf.strict hn hp) (hg.strict hn hq)

theorem full_five_of_le_inner (hr : r ≤ √5 - 1) : Full 5 r :=
  full_of_le_secant le_rfl (by rwa [necklace_inner_five])

private theorem finite_diskTurns (hn : 5 ≤ n) :
    {f : ℂ → ℂ | ∃ c, DiskTurn n c f}.Finite := by
  let F (p : ℂ × Fin n) (z : ℂ) := p.1 + Letter.factor n .a ^ (p.2 : ℕ) * (z - p.1)
  have hs : ({leftCenter, rightCenter} : Set ℂ).Finite := by simp
  refine ((hs.prod (finite_univ (α := Fin n))).image F).subset ?_
  rintro f ⟨c, hc, k, hk⟩
  refine ⟨(c, ⟨k % n, Nat.mod_lt k (by omega)⟩), ⟨hc, mem_univ _⟩, ?_⟩
  funext z
  rw [hk, pow_eq_pow_mod k (show Letter.factor n .a ^ n = 1 from
    exp_rotationAngle_pow_self (by omega))]

/-- Only finitely many global maps have nonempty strict domains at a small radius. -/
theorem finite_strict_motions (hn : 5 ≤ n) (hr : r ≤ (Real.cos (π / n))⁻¹) :
    {g : ℂ → ℂ | (strictDomain n r g).Nonempty}.Finite := by
  have ht := finite_diskTurns hn
  refine ((ht.union ((ht.prod ht).image (fun p ↦ p.2 ∘ p.1))).insert id).subset ?_
  rintro g ⟨x, hx⟩
  cases (strictDomain_iff_short hn hr).mp hx with
  | refl => exact mem_insert _ _
  | one hf _ => exact Or.inr (Or.inl ⟨_, hf⟩)
  | two hf hg _ _ _ _ _ => exact Or.inr (Or.inr ⟨(_, _), ⟨⟨_, hf⟩, ⟨_, hg⟩⟩, rfl⟩)

end TDCSG.Continuation

end

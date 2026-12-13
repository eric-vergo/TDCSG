/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.AttainmentRecenter
import TDCSG.Family.ShiftWord

/-!
# Transport of small-endpoint realization

A family of allowed radii is closed under taking the maximum of two of its members.
This transports the small-endpoint theorem along independent paths at source and target,
both for strict and for closed activation.
-/

public section

open TDCSG.CriticalRadius TDCSG.Family

namespace TDCSG.Continuation

variable {n : ℕ} {r δ : ℝ} {x y : ℂ} {g : ℂ → ℂ}

/-- Realize a specified motion by moving both endpoints into the small ball. -/
theorem realize_of_descent (hn : n ≠ 0) (P : ℝ → Prop)
    (hcore : ∀ w : List Letter, ∀ z : ℂ, ‖z‖ ≤ δ → ‖globalWord n w z‖ ≤ δ →
      ∃ t, P t ∧ Active n t (globalWord n w) z)
    (hg : ∃ w, globalWord n w = g)
    (hx : ∃ s, P s ∧ ∃ y ∈ orbit n n s s x, ‖y‖ ≤ δ)
    (hy : ∃ s, P s ∧ ∃ y ∈ orbit n n s s (g x), ‖y‖ ≤ δ) :
    ∃ s, P s ∧ Active n s g x := by
  have hmax {a b : ℝ} (ha : P a) (hb : P b) : P (max a b) := by
    rcases le_total a b with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  obtain ⟨w, rfl⟩ := hg
  obtain ⟨s, hs, p, hp, hp'⟩ := hx
  obtain ⟨t, ht, q, hq, hq'⟩ := hy
  obtain ⟨a, ha, rfl⟩ := (mem_orbit_iff_active hn).mp hp
  obtain ⟨b, hb, rfl⟩ := (mem_orbit_iff_active hn).mp hq
  obtain ⟨a', ha', he, -⟩ := ha.exists_inverse
  obtain ⟨b', hb', hf, -⟩ := hb.exists_inverse
  obtain ⟨u, hu, -⟩ := ha'
  obtain ⟨v, hv, -⟩ := hb
  have heq : globalWord n (u ++ w ++ v) = b ∘ globalWord n w ∘ a' := by
    funext z
    rw [globalWord_append, globalWord_append, hu, hv]
    rfl
  obtain ⟨d, hd, hm⟩ := hcore (u ++ w ++ v) _ hp' (by
    simpa only [heq, Function.comp_apply, he x] using hq')
  rw [heq] at hm
  refine ⟨_, hmax (hmax hs hd) ht, ?_⟩
  have ha'' := (ha.mono (le_max_left s d)).comp (hm.mono (le_max_right s d))
  have he' : (b ∘ globalWord n w ∘ a') ∘ a = b ∘ globalWord n w :=
    funext fun z ↦ by simp only [Function.comp_apply, he z]
  rw [he'] at ha''
  have ht' := (ha''.mono (le_max_left _ t)).comp (hb'.mono (le_max_right _ t))
  rwa [show b' ∘ b ∘ globalWord n w = globalWord n w from funext fun z ↦ hf _] at ht'

theorem strict_of_descent (hn : n ≠ 0)
    (hcore : ∀ w : List Letter, ∀ z : ℂ, ‖z‖ ≤ δ → ‖globalWord n w z‖ ≤ δ →
      z ∈ strictDomain n r (globalWord n w))
    (hg : ∃ w, globalWord n w = g)
    (hx : ∃ y ∈ strictOrbit n r x, ‖y‖ ≤ δ)
    (hy : ∃ y ∈ strictOrbit n r (g x), ‖y‖ ≤ δ) :
    x ∈ strictDomain n r g := by
  obtain ⟨p, ⟨s, hs, hp⟩, hp'⟩ := hx
  obtain ⟨q, ⟨t, ht, hq⟩, hq'⟩ := hy
  exact realize_of_descent hn (· < r) hcore hg ⟨s, hs, p, hp, hp'⟩ ⟨t, ht, q, hq, hq'⟩

theorem active_of_descent (hn : n ≠ 0)
    (hcore : ∀ w : List Letter, ∀ z : ℂ, ‖z‖ ≤ δ → ‖globalWord n w z‖ ≤ δ →
      Active n r (globalWord n w) z)
    (hg : ∃ w, globalWord n w = g)
    (hx : ∃ y ∈ orbit n n r r x, ‖y‖ ≤ δ)
    (hy : ∃ y ∈ orbit n n r r (g x), ‖y‖ ≤ δ) :
    Active n r g x := by
  obtain ⟨_, rfl, ha⟩ := realize_of_descent hn (· = r)
    (fun w z hz hw ↦ ⟨_, rfl, hcore w z hz hw⟩) hg ⟨_, rfl, hx⟩ ⟨_, rfl, hy⟩
  exact ha

end TDCSG.Continuation

end

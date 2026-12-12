/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Basic

/-!
# Reachability on a chord

Infinitely many return parameters for finitely many words give an infinite orbit.
A wrapped translation with no nonzero period gives such parameters.
-/

@[expose] public section

open Complex Relation Set

namespace TDCSG.CriticalRadius

/-- Reachability on the chord `t ↦ p + t * V` by a finite list of return words. -/
def ChordReach (n : ℕ) (r : ℝ) (p V : ℂ) (W : List (List Letter)) : ℝ → ℝ → Prop :=
  ReflTransGen fun t s ↦ ∃ w ∈ W, applyWord n r w (p + (t : ℂ) * V) = p + (s : ℂ) * V

/-- A wrapped translation with no nonzero period reaches infinitely many chord parameters. -/
theorem infinite_chordReach_of_wrapped_translation {n : ℕ} {r a b δ : ℝ}
    {p V : ℂ} {W : List (List Letter)} (hzero : 0 ∈ Ico a b) (hδ : 0 < δ) (hδ' : δ < b - a)
    (hleft : ∀ t ∈ Ico a b, t < b - δ → ChordReach n r p V W t (t + δ))
    (hright : ∀ t ∈ Ico a b, b - δ ≤ t → ChordReach n r p V W t (t + δ - (b - a)))
    (hperiod : ∀ k m : ℤ, (k : ℝ) * δ + m * (b - a) = 0 → k = 0) :
    {s | ChordReach n r p V W 0 s}.Infinite := by
  have hiter (k : ℕ) : ∃ t : ℝ, ∃ m : ℤ,
      t ∈ Ico a b ∧ t = k * δ + m * (b - a) ∧ ChordReach n r p V W 0 t := by
    induction k with
    | zero => exact ⟨0, 0, hzero, by simp, .refl⟩
    | succ k ih =>
      obtain ⟨t, m, ht, heq, hreach⟩ := ih
      rcases lt_or_ge t (b - δ) with h | h
      · refine ⟨t + δ, m, ⟨by linarith [ht.1], by linarith⟩, ?_, hreach.trans (hleft t ht h)⟩
        rw [heq, Nat.cast_succ]
        ring
      · refine ⟨t + δ - (b - a), m - 1, ⟨by linarith, by linarith [ht.2]⟩, ?_,
          hreach.trans (hright t ht h)⟩
        rw [heq, Nat.cast_succ, Int.cast_sub, Int.cast_one]
        ring
  choose t m _ heq hreach using hiter
  refine infinite_of_injective_forall_mem (f := t) (fun k l hkl ↦ ?_) hreach
  have h := hperiod ((k : ℤ) - l) (m k - m l) (by
    push_cast
    linear_combination -(heq k) + (heq l) + hkl)
  exact_mod_cast sub_eq_zero.mp h

/-- An infinite set of reachable parameters on a nondegenerate chord gives an infinite
orbit of the seed. -/
theorem infinite_orbit_of_infinite_chordReach {n : ℕ} {r : ℝ} {p V : ℂ}
    {W : List (List Letter)} (hV : V ≠ 0)
    (hreach : {s | ChordReach n r p V W 0 s}.Infinite) :
    (orbit n n r r p).Infinite := by
  let f (t : ℝ) : ℂ := p + (t : ℂ) * V
  refine infinite_of_injOn_mapsTo (f := f) ?_ ?_ hreach
  · intro t _ s _ hts
    exact ofReal_injective (mul_right_cancel₀ hV (add_left_cancel hts))
  · intro s hs
    change ChordReach n r p V W 0 s at hs
    unfold ChordReach at hs
    induction hs with
    | refl => simpa [f] using mem_orbit_self n n r r p
    | @tail t s _ hts ih =>
      obtain ⟨w, _, hw⟩ := hts
      change applyWord n r w (f t) = f s at hw
      rw [← hw]
      exact applyWord_mem_orbit w ih

end TDCSG.CriticalRadius

end

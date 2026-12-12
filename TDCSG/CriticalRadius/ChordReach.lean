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

open Complex Equiv Relation Set

namespace TDCSG.CriticalRadius

/-- Reachability on the chord `t ↦ p + t * V` by a finite list of return words. -/
def ChordReach (n : ℕ) (r : ℝ) (p V : ℂ) (W : List (List Letter)) : ℝ → ℝ → Prop :=
  ReflTransGen fun t s ↦ ∃ w ∈ W, applyWord n r w (p + (t : ℂ) * V) = p + (s : ℂ) * V

/-- Appending words applies the first word and then the second. -/
theorem applyWord_append (n : ℕ) (r : ℝ) (w v : List Letter) (z : ℂ) :
    applyWord n r (w ++ v) z = applyWord n r v (applyWord n r w z) := by
  induction w generalizing z with
  | nil => rfl
  | cons l w ih => exact ih (l.perm n r z)

private def inverseLetter : Letter → Letter
  | .a => .aInv
  | .aInv => .a
  | .b => .bInv
  | .bInv => .b

private theorem perm_inverseLetter (n : ℕ) (r : ℝ) (l : Letter) :
    (inverseLetter l).perm n r = (l.perm n r)⁻¹ := by
  cases l <;> simp [inverseLetter, Letter.perm]

private theorem applyWord_reverse_inverse (n : ℕ) (r : ℝ) (w : List Letter) (z : ℂ) :
    applyWord n r (w.reverse.map inverseLetter) (applyWord n r w z) = z := by
  induction w generalizing z with
  | nil => rfl
  | cons l w ih =>
    rw [List.reverse_cons, List.map_append, applyWord_append]
    change (inverseLetter l).perm n r
      (applyWord n r (w.reverse.map inverseLetter) (applyWord n r w (l.perm n r z))) = z
    rw [ih, perm_inverseLetter]
    exact (l.perm n r).symm_apply_apply z

/-- Every permutation in the matching group is represented by a rotation word. -/
theorem exists_applyWord_eq {n : ℕ} {r : ℝ} {g : Perm ℂ} (hg : g ∈ GG n n r r) :
    ∃ w, ∀ z, applyWord n r w z = g z := by
  rw [GG_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl | rfl
    · exact ⟨[.a], fun _ ↦ rfl⟩
    · exact ⟨[.b], fun _ ↦ rfl⟩
  | one => exact ⟨[], fun _ ↦ rfl⟩
  | mul g h _ _ ihg ihh =>
    obtain ⟨w, hw⟩ := ihg
    obtain ⟨v, hv⟩ := ihh
    exact ⟨v ++ w, fun z ↦ by rw [applyWord_append, hv, hw, Perm.mul_apply]⟩
  | inv g _ ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w.reverse.map inverseLetter, fun z ↦ ?_⟩
    have h := applyWord_reverse_inverse n r w (g⁻¹ z)
    rw [hw, show g (g⁻¹ z) = z from g.apply_symm_apply z] at h
    exact h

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
theorem infinite_orbit_of_infinite_chordReach_at {n : ℕ} {r x : ℝ} {p V : ℂ}
    {W : List (List Letter)} (hV : V ≠ 0)
    (hreach : {s | ChordReach n r p V W x s}.Infinite) :
    (orbit n n r r (p + (x : ℂ) * V)).Infinite := by
  let f (t : ℝ) : ℂ := p + (t : ℂ) * V
  refine infinite_of_injOn_mapsTo (f := f) ?_ ?_ hreach
  · intro t _ s _ hts
    exact ofReal_injective (mul_right_cancel₀ hV (add_left_cancel hts))
  · intro s hs
    change ChordReach n r p V W x s at hs
    unfold ChordReach at hs
    induction hs with
    | refl => exact mem_orbit_self n n r r (f x)
    | @tail t s _ hts ih =>
      obtain ⟨w, _, hw⟩ := hts
      change applyWord n r w (f t) = f s at hw
      rw [← hw]
      exact applyWord_mem_orbit w ih

/-- Infinitely many reachable chord parameters from zero give an infinite orbit of the seed. -/
theorem infinite_orbit_of_infinite_chordReach {n : ℕ} {r : ℝ} {p V : ℂ}
    {W : List (List Letter)} (hV : V ≠ 0)
    (hreach : {s | ChordReach n r p V W 0 s}.Infinite) :
    (orbit n n r r p).Infinite := by
  simpa only [ofReal_zero, zero_mul, add_zero] using
    infinite_orbit_of_infinite_chordReach_at hV hreach

end TDCSG.CriticalRadius

end

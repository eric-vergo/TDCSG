/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FamilyCosetCover
public import TDCSG.CriticalRadius.SplitExamples
import TDCSG.CriticalRadius.SevenContacts
import TDCSG.CriticalRadius.SwitchPrefix

/-!
# Bounded coset covers of finite switch walks

Arbitrarily long injective switch prefixes at radii decreasing to `r` yield an infinite
switch walk at `r`. A uniform bound on the number of covering cosets passes to the infinite
walk even if the subgroup and the coset representatives vary with the prefix.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace TDCSG.CriticalRadius

/-- An injective switch prefix through vertex `m` at radius `r` whose pulled-back centres
are covered by at most `M` cosets of a subgroup with a proper integer height. -/
def HasBoundedCosetSwitchPrefix (n M m : ℕ) (r : ℝ) : Prop :=
  ∃ (p : ℂ) (a c : ℕ → ℂ) (l : ℕ → Fin M) (H : AddSubgroup ℂ) (h : H →+ ℤ)
    (b : Fin M → ℂ),
    (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
    InjOn (fun i ↦ (a i, c i)) (Iic m) ∧
    (∀ i ≤ m, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
    (∀ i ≤ m, dist p (a i) ≤ r) ∧
    (∀ i < m, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
    ∀ i ≤ m, a i - b (l i) ∈ H

/-- If every length admits an injective switch prefix with a uniformly bounded number of
covering cosets at the slightly enlarged radius, there is an infinite-range switch walk
with the same coset bound at the limiting radius. -/
theorem exists_infinite_switch_walk_of_bounded_coset_prefixes {n M : ℕ} (hn : n ≠ 0) {r : ℝ}
    (hprefix : ∀ m, HasBoundedCosetSwitchPrefix n M m (r + 1 / ((m : ℝ) + 1))) :
    ∃ (p : ℂ) (a c : ℕ → ℂ) (l : ℕ → Fin M) (H : AddSubgroup ℂ) (h : H →+ ℤ)
      (b : Fin M → ℂ),
      (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
      (range a).Infinite ∧
      (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ i, dist p (a i) ≤ r) ∧
      (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
      ∀ i, a i - b (l i) ∈ H := by
  classical
  unfold HasBoundedCosetSwitchPrefix at hprefix
  choose p a c l H h b hproper hinj hcenter hactive hswitch hcover using hprefix
  obtain ⟨p', a', c', l', hinf', hcenter', hp', hstep', hprefix⟩ :=
    exists_infinite_switch_walk_of_labeled_prefixes (l := l) hn
      (fun _ ↦ le_rfl) hinj hcenter hactive hswitch
  let e (i : ℕ) := (a' (i + 1) - a' i, l' (i + 1), l' i)
  have hefin : (range e).Finite := by
    refine ((finite_range_switch_displacement hn hcenter' hstep').prod
      (finite_univ : (univ : Set (Fin M × Fin M)).Finite)).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨mem_range_self i, mem_univ _⟩
  -- One witness prefix contains an occurrence of every labelled displacement.
  choose first hfirst using fun t : range e ↦ t.2
  let : Finite (range e) := hefin.to_subtype
  obtain ⟨N, hN⟩ := (finite_range first).bddAbove
  obtain ⟨m, hm, hmatch⟩ := hprefix (N + 1)
  let b' (u : Fin M) : ℂ := b m u - a m 0
  have htransition (i : ℕ) :
      a' (i + 1) - a' i - (b m (l' (i + 1)) - b m (l' i)) ∈ H m := by
    obtain ⟨j, hj, he⟩ : ∃ j ≤ N, e j = e i :=
      ⟨first ⟨e i, mem_range_self i⟩, hN (mem_range_self _), hfirst _⟩
    change (e i).1 - (b m (e i).2.1 - b m (e i).2.2) ∈ H m
    rw [← he]
    have hj₀ := hj.trans (Nat.le_succ N)
    have hj₁ := Nat.succ_le_succ hj
    obtain ⟨ha₀, _, hl₀⟩ := hmatch j hj₀
    obtain ⟨ha₁, _, hl₁⟩ := hmatch (j + 1) hj₁
    change a' (j + 1) - a' j - (b m (l' (j + 1)) - b m (l' j)) ∈ H m
    rw [ha₁, ha₀, sub_sub_sub_cancel_right, hl₁, hl₀]
    rw [show a m (j + 1) - a m j - (b m (l m (j + 1)) - b m (l m j)) =
      (a m (j + 1) - b m (l m (j + 1))) - (a m j - b m (l m j)) by abel]
    exact (H m).sub_mem (hcover m (j + 1) (hj₁.trans hm)) (hcover m j (hj₀.trans hm))
  refine ⟨p', a', c', l', H m, h m, b', hproper m, hinf', hcenter', hp', hstep', fun i ↦ ?_⟩
  induction i with
  | zero =>
    obtain ⟨ha, _, hl⟩ := hmatch 0 (Nat.zero_le _)
    change a' 0 - (b m (l' 0) - a m 0) ∈ H m
    rw [ha, sub_self, hl, zero_sub, neg_sub]
    exact hcover m 0 (Nat.zero_le _)
  | succ i ih =>
    rw [show a' (i + 1) - b' (l' (i + 1)) =
      (a' i - b' (l' i)) + (a' (i + 1) - a' i - (b m (l' (i + 1)) - b m (l' i))) by
        dsimp [b']
        abel]
    exact (H m).add_mem ih (htransition i)

/-- Arbitrarily long injective switch prefixes with a fixed coset bound near the
critical radius force that radius to be algebraic. -/
theorem isAlgebraic_criticalRadius_of_bounded_coset_prefixes {n M : ℕ} (hn : n ≠ 0)
    (hprefix : ∀ m, HasBoundedCosetSwitchPrefix n M m (criticalRadius n + 1 / ((m : ℝ) + 1))) :
    IsAlgebraic ℚ (criticalRadius n) := by
  obtain ⟨p, a, c, l, H, h, b, hproper, hinf, hcenter, hactive, hstep, hcover⟩ :=
    exists_infinite_switch_walk_of_bounded_coset_prefixes hn hprefix
  exact isAlgebraic_criticalRadius_of_finite_family_coset_cover hn (fun _ ↦ H) b (fun _ ↦ h)
    (fun _ ↦ hproper) hinf (fun i ↦ ⟨l i, hcover i⟩) hcenter hactive hstep

end TDCSG.CriticalRadius

namespace TDCSG.Seven

open CriticalRadius

/-- If the candidate is the order-seven critical radius, each coset bound is ruled out
already at some finite switch prefix length, even at the corresponding enlarged radius. -/
theorem exists_not_bounded_coset_switch_prefix_of_criticalRadius_eq_candidate
    (hr : criticalRadius 7 = candidate) (M : ℕ) :
    ∃ m, ¬ HasBoundedCosetSwitchPrefix 7 M m (candidate + 1 / ((m : ℝ) + 1)) := by
  by_contra! hprefix
  rw [← hr] at hprefix
  obtain ⟨p, a, c, l, H, h, b, hproper, hinf, hcenter, hactive, hstep, hcover⟩ :=
    exists_infinite_switch_walk_of_bounded_coset_prefixes (by decide) hprefix
  exact not_finite_family_coset_cover_of_criticalRadius_eq_candidate hr
    (fun _ ↦ H) b (fun _ ↦ h) (fun _ ↦ hproper) hinf hcenter hactive hstep
    (fun i ↦ ⟨l i, hcover i⟩)

end TDCSG.Seven

end

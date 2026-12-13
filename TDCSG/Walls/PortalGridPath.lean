/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PortalGrid
public import TDCSG.Walls.PortalFrame
import TDCSG.CriticalRadius.ChordReach
import TDCSG.Family.ShiftWord

/-!
# A good column and a good row force strip membership

In an `N` by `N` array with edge budget `B`, first travel from the origin
along row zero to a good column among the first `n`. If `B * n` does not
exceed the distance to either cut, the first segment needs no avoidance.
From there, follow the good column to a good row, then that row in either
direction. The whole path costs at most `3 * B * N`, and all its prefixes
after the first segment avoid the forbidden frames.
-/

@[expose] public section

open Set TDCSG.CriticalRadius TDCSG.Family

namespace TDCSG.Five.Label

local notation "R" => criticalRadius 5

variable {B N : ℕ} {D : Set ℂ} {x y z : ℂ}

private def SafeRoute (D : Set ℂ) (M : ℕ) (x y : ℂ) : Prop :=
  ∃ w : List Letter, w.length ≤ M ∧ applyWord 5 R w x = y ∧
    ∀ u v, w = u ++ v → applyWord 5 R u x ∉ D

private theorem SafeRoute.append {M P : ℕ} (h : SafeRoute D M x y)
    (h' : SafeRoute D P y z) : SafeRoute D (M + P) x z := by
  obtain ⟨w, hw, he, hp⟩ := h
  obtain ⟨v, hv, he', hp'⟩ := h'
  refine ⟨w ++ v, by rw [List.length_append]; omega,
    by rw [applyWord_append, he, he'], ?_⟩
  intro a b hab
  rcases List.append_eq_append_iff.mp hab with ⟨u, rfl, hu⟩ | ⟨u, hu, -⟩
  · rw [applyWord_append, he]
    exact hp' u b hu
  · exact hp a u hu

private theorem reverse_step (w : List Letter) (x : ℂ) :
    applyWord 5 R (w.reverse.map inverseLetter) (applyWord 5 R w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    rw [List.reverse_cons, List.map_append, applyWord_append]
    change (inverseLetter l).perm 5 R
      (applyWord 5 R (w.reverse.map inverseLetter) (applyWord 5 R w (l.perm 5 R x))) = x
    have he : (inverseLetter l).perm 5 R = (l.perm 5 R)⁻¹ := by
      cases l <;> simp [inverseLetter, Letter.perm]
    rw [ih, he]
    exact (l.perm 5 R).symm_apply_apply x

private theorem route_step (hx : GridGood D B x) (w : List Letter)
    (hw : w.length ≤ B) (he : applyWord 5 R w x = y) : SafeRoute D B x y := by
  refine ⟨w, hw, he, fun u v huv ↦ hx u ?_⟩
  rw [huv, List.length_append] at hw
  omega

private theorem safe_line (p : ℕ → ℂ)
    (hstep : ∀ i, i + 1 < N → ∃ w : List Letter, w.length ≤ B ∧ applyWord 5 R w (p i) = p (i + 1))
    (hgood : ∀ i < N, GridGood D B (p i)) {i j : ℕ} (hi : i < N) (hj : j < N)
    (L : ℕ) (hij : i ≤ j + L) (hji : j ≤ i + L) :
    SafeRoute D (B * L) (p i) (p j) := by
  induction L generalizing i with
  | zero =>
    have h : i = j := by omega
    subst j
    refine ⟨[], Nat.zero_le _, rfl, ?_⟩
    intro u v he
    have hu : u = [] := (List.append_eq_nil_iff.mp he.symm).1
    subst u
    exact hgood i hi [] (Nat.zero_le _)
  | succ L ih =>
    rw [Nat.mul_succ, add_comm]
    rcases lt_trichotomy i j with h | h | h
    · obtain ⟨w, hw, he⟩ := hstep i (by omega)
      exact (route_step (hgood i hi) w hw he).append (ih (by omega) (by omega) (by omega))
    · subst j
      exact (route_step (hgood i hi) [] (Nat.zero_le _) rfl).append (ih hi (by omega) (by omega))
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      obtain ⟨w, hw, he⟩ := hstep u hi
      have hr : applyWord 5 R (w.reverse.map inverseLetter) (p (u + 1)) = p u := by
        rw [← he, reverse_step]
      exact (route_step (hgood _ hi) _ (by simpa using hw) hr).append
        (ih (by omega) (by omega) (by omega))

/-- Reaching a good column before the cuts allows every point on any good
row to be reached through a route avoiding portal frames after the initial
free prefix. -/
theorem GridBound.mem_strip {f : ℕ × ℕ → ℂ} {ε : ℝ} {lo hi : ℤ}
    (h : GridBound R B N f) (hx : x = (f (0, 0) + 1) / 2)
    (hlo : PortalLevel x ε lo) (hhi : PortalLevel x ε hi) (hl : lo ≤ -2) (hh : 2 ≤ hi)
    {i j k n : ℕ} (hi' : i < n) (hn : n < N) (hj : j < N) (hk : k < N)
    (hc : ((B * n : ℕ) : ℤ) ≤ min (-lo) hi)
    (hcol : ∀ a < N, GridGood (portalBad x ε lo hi (3 * B * N)) B (f (i, a)))
    (hrow : ∀ a < N, GridGood (portalBad x ε lo hi (3 * B * N)) B (f (a, j))) :
    f (k, j) ∈ insert (f (0, 0)) (portalStrip x lo hi (3 * B * N)) := by
  have hiN := hi'.trans hn
  have hN : 0 < N := by omega
  have hstart := safe_line (D := ∅) (fun a ↦ f (a, 0))
    (fun a ha ↦ (h a (by omega) 0 hN).1 ha) (fun _ _ _ _ ↦ notMem_empty _)
    hN hiN n (by omega) (by omega)
  have hdown := safe_line (fun a ↦ f (i, a))
    (fun a ha ↦ (h i hiN a (by omega)).2 ha) hcol hN hj N (by omega) (by omega)
  have hacross := safe_line (fun a ↦ f (a, j))
    (fun a ha ↦ (h a (by omega) j hj).1 ha) hrow hiN hk N (by omega) (by omega)
  obtain ⟨w, hw, he, -⟩ := hstart
  obtain ⟨v, hv, he', hav⟩ := hdown.append hacross
  have hlen : (w ++ v).length ≤ 3 * B * N := by
    rw [List.length_append, mul_assoc]
    have := hw.trans (Nat.mul_le_mul_left B hn.le)
    omega
  have havoid : ∀ u p, w ++ v = u ++ p → min (-lo) hi ≤ (u.length : ℤ) →
      applyWord 5 R u (f (0, 0)) ∉ portalBad x ε lo hi (3 * B * N) := by
    intro u p hup hu
    rcases List.append_eq_append_iff.mp hup with ⟨a, rfl, ha⟩ | ⟨a, ha, -⟩
    · rw [applyWord_append, he]
      exact hav a p ha
    · have hlen' := congrArg List.length ha
      rw [List.length_append] at hlen'
      have : a = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [this, List.append_nil] at ha
      rw [← ha, he]
      exact hcol 0 hN [] (Nat.zero_le _)
  have hout := applyWord_mem_portalStrip hx hlo hhi hl hh hlen havoid
  rw [applyWord_append, he, he'] at hout
  exact hout

end TDCSG.Five.Label

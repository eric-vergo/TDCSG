/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PairedPenroseIndex
public import TDCSG.Walls.PairedChord
import TDCSG.CriticalRadius.ChordReach
import TDCSG.Family.ShiftWord

/-!
# Sharp two-site threshold for Penrose edges

The square-cell index needs at most twelve grid steps per edge. Reversing
a common word reverses both trajectories, irrespective of which letters
were idle at each site.
-/

@[expose] public section

open Set

namespace TDCSG.Five.Label

open CriticalRadius Family Supercritical

local notation "R" => criticalRadius 5

variable {r : ℝ} {B : ℕ} {f : ℕ × ℕ → ℂ × ℂ}

private def Move (r : ℝ) (B : ℕ) (p q : ℂ × ℂ) : Prop :=
  ∃ w : List Letter, w.length ≤ B ∧ applyWord 5 r w p.1 = q.1 ∧ applyWord 5 r w p.2 = q.2

private theorem Move.append {p q t : ℂ × ℂ} {C : ℕ} (h : Move r B p q) (h' : Move r C q t) :
    Move r (B + C) p t := by
  obtain ⟨w, hw, he, he'⟩ := h
  obtain ⟨v, hv, ht, ht'⟩ := h'
  exact ⟨w ++ v, by rw [List.length_append]; exact Nat.add_le_add hw hv,
    by rw [applyWord_append, he, ht], by rw [applyWord_append, he', ht']⟩

private theorem reverse_word (w : List Letter) (z : ℂ) :
    applyWord 5 r (w.reverse.map inverseLetter) (applyWord 5 r w z) = z := by
  induction w generalizing z with
  | nil => rfl
  | cons l w ih =>
    rw [List.reverse_cons, List.map_append, applyWord_append]
    change (inverseLetter l).perm 5 r
      (applyWord 5 r (w.reverse.map inverseLetter) (applyWord 5 r w (l.perm 5 r z))) = z
    have he : (inverseLetter l).perm 5 r = (l.perm 5 r)⁻¹ := by
      cases l <;> simp [inverseLetter, Letter.perm]
    rw [ih, he]
    exact (l.perm 5 r).symm_apply_apply z

private theorem Move.symm {p q : ℂ × ℂ} (h : Move r B p q) : Move r B q p := by
  obtain ⟨w, hw, he, he'⟩ := h
  exact ⟨w.reverse.map inverseLetter, by simpa, by rw [← he, reverse_word],
    by rw [← he', reverse_word]⟩

private theorem move_line (g : ℕ → ℂ × ℂ) (h : ∀ i, Move r B (g i) (g (i + 1)))
    {i j L : ℕ} (hij : i ≤ j + L) (hji : j ≤ i + L) : Move r (L * B) (g i) (g j) := by
  induction L generalizing i with
  | zero =>
    obtain rfl : i = j := by omega
    exact ⟨[], Nat.zero_le _, rfl, rfl⟩
  | succ L ih =>
    rw [Nat.succ_mul, add_comm]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (h i).append (ih (by omega) (by omega))
    · exact ⟨[], Nat.zero_le _, rfl, rfl⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      exact (h i).symm.append (ih (by omega) (by omega))

/-- Independent bounds on both index differences give a common word between
the corresponding ordered pairs. -/
theorem PairGrid.walk (h : PairGrid r B f) {p q : ℕ × ℕ} {L M : ℕ}
    (h₁ : p.1 ≤ q.1 + L) (h₂ : q.1 ≤ p.1 + L)
    (h₃ : p.2 ≤ q.2 + M) (h₄ : q.2 ≤ p.2 + M) :
    ∃ w : List Letter, w.length ≤ (L + M) * B ∧
      applyWord 5 r w (f p).1 = (f q).1 ∧ applyWord 5 r w (f p).2 = (f q).2 := by
  rw [Nat.add_mul]
  exact (move_line (fun i ↦ f (i, p.2)) (fun i ↦ (h i p.2).1) h₁ h₂).append
    (move_line (fun j ↦ f (q.1, j)) (fun j ↦ (h q.1 j).2) h₃ h₄)

/-- Pull a common-word grid back along the Borel index of Penrose vertices. -/
theorem PairGrid.penrose (h : PairGrid r B f) (k : ℕ) :
    PairPenroseBound k r (penroseBudget k * B) (f ∘ penroseIndex k) := by
  intro x y e
  obtain ⟨h₁, h₂, h₃, h₄⟩ := penroseIndex_step e
  exact h.walk (p := penroseIndex k x) (q := penroseIndex k y) h₁ h₂ h₃ h₄

/-- A pair code on Penrose vertices forces the grid threshold. -/
theorem PairPenroseBound.criticalRadius_le {k : ℕ} {g : ℂ → ℂ × ℂ}
    (h : PairPenroseBound k r B g) (hg : InjOn g (penroseSide k)) : R ≤ r := by
  obtain ⟨u, hi, hu, hw⟩ := h.grid
  exact criticalRadius_le_of_pairGrid (fun p q e ↦ hi (hg (hu p) (hu q) e)) hw

/-- At equality all initial phases give Penrose codes with a common bound of 288. -/
theorem pairTrack_penrose (k : ℕ) (x y : ℝ) :
    PairPenroseBound k R 288
      (fun p ↦ (pairTrack x (penroseIndex k p).1, -pairTrack y (penroseIndex k p).2)) :=
  (pairTrack_grid x y).penrose k

/-- Exact threshold with two distinct sites inside the disk union at every vertex. -/
theorem pairPenrose_embedding_distinct_iff (k : ℕ) (r : ℝ) :
    (∃ g : ℂ → ℂ × ℂ, InjOn g (penroseSide k) ∧
      (∀ p, (g p).1 ∈ closedUnion r ∧ (g p).2 ∈ closedUnion r ∧ (g p).1 ≠ (g p).2) ∧
      ∃ B, PairPenroseBound k r B g) ↔ R ≤ r := by
  constructor
  · rintro ⟨g, hi, _, B, h⟩
    exact h.criticalRadius_le hi
  · intro hr
    obtain ⟨f, hf, hm, B, h⟩ := (pairGrid_embedding_distinct_iff r).mpr hr
    exact ⟨f ∘ penroseIndex k, fun _ hx _ hy e ↦ penroseIndex_injOn k hx hy (hf e),
      fun _ ↦ hm _, _, h.penrose k⟩

/-- Exact threshold for injecting the vertex set with bounded common edge words. -/
theorem pairPenrose_embedding_iff (k : ℕ) (r : ℝ) :
    (∃ g : ℂ → ℂ × ℂ, InjOn g (penroseSide k) ∧ ∃ B, PairPenroseBound k r B g) ↔ R ≤ r := by
  constructor
  · rintro ⟨g, hi, B, h⟩
    exact h.criticalRadius_le hi
  · intro hr
    obtain ⟨g, hi, _, h⟩ := (pairPenrose_embedding_distinct_iff k r).mpr hr
    exact ⟨g, hi, h⟩

end TDCSG.Five.Label

end

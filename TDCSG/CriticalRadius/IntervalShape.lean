/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalCutoff
import Mathlib.Data.Set.Finite.Lattice

/-!
# Finite activity tests for bounded interval components

A finite set of label and offset pairs determines the translated shape of every component
of bounded size with a given root label. The offsets are algebraic when the shifts are.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalSystem

open Relation Set

variable {ι κ : Type*} (G : IntervalSystem ι κ)

/-- The component of `u` at parameter `t`, translated so its root has coordinate zero. -/
def shape (t : ℝ) (u : ι × ℝ) : Set (ι × ℝ) :=
  move (-u.2) '' G.comp (G.edges t) u

/-- The component of `u` at parameter `t` is finite and has at most `M` vertices. -/
def Small (t : ℝ) (u : ι × ℝ) (M : ℕ) : Prop :=
  (G.comp (G.edges t) u).Finite ∧ (G.comp (G.edges t) u).ncard ≤ M

/-- Membership in the translated shape is membership in the component after translating back. -/
theorem mem_shape_iff {t : ℝ} {u v : ι × ℝ} :
    v ∈ G.shape t u ↔ move u.2 v ∈ G.comp (G.edges t) u := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [move_move, neg_add_cancel, move_zero]
  · intro hv
    exact ⟨move u.2 v, hv, move_neg_move _ _⟩

@[simp] theorem ncard_shape (t : ℝ) (u : ι × ℝ) :
    (G.shape t u).ncard = (G.comp (G.edges t) u).ncard := by
  exact ncard_image_of_injective _ (move_injective _)

@[simp] theorem finite_shape_iff {t : ℝ} {u : ι × ℝ} :
    (G.shape t u).Finite ↔ (G.comp (G.edges t) u).Finite := by
  exact finite_image_iff (move_injective _).injOn

/-- Equal shapes have the same component cardinality. -/
theorem ncard_comp_eq_of_shape_eq {H : IntervalSystem ι κ} {t s : ℝ} {u v : ι × ℝ}
    (h : G.shape t u = H.shape s v) :
    (G.comp (G.edges t) u).ncard = (H.comp (H.edges s) v).ncard := by
  rw [← G.ncard_shape t u, ← H.ncard_shape s v, h]

/-- Equal shapes have the same finiteness and size tests. -/
theorem small_iff_of_shape_eq {H : IntervalSystem ι κ} {t s : ℝ} {u v : ι × ℝ} {M : ℕ}
    (h : G.shape t u = H.shape s v) : G.Small t u M ↔ H.Small s v M := by
  simp only [Small, ← finite_shape_iff, ← ncard_shape, h]

private theorem shape_eq_comp_edgesOn (t : ℝ) (i : ι) (x : ℝ) :
    G.shape t (i, x) = G.comp (G.edgesOn {v | G.Active t (move x v)}) (i, 0) := by
  let E := G.edgesOn {v | G.Active t (move x v)}
  have hroot : move x (i, 0) = (i, x) := by simp [move]
  have htranslate (p : κ × ℝ) : move x p ∈ G.edges t ↔ p ∈ E := by
    simp only [E, edges, edgesOn, mem_ofPred_eq, left_move, right_move]
  ext v
  rw [G.mem_shape_iff]
  change G.Reach (G.edges t) (i, x) (move x v) ↔ G.Reach E (i, 0) v
  constructor
  · intro h
    have h' := h.move (s := -x) (F := E) fun p hp ↦
      (htranslate _).1 (by rwa [move_move, neg_add_cancel, move_zero])
    simpa only [← hroot, move_neg_move] using h'
  · intro h
    simpa only [hroot] using h.move (s := x) (F := G.edges t) fun p hp ↦ (htranslate p).2 hp

/-- The vertices reached from `u` by at most the given number of steps. -/
private def stepBall (E : Set (κ × ℝ)) (u : ι × ℝ) : ℕ → Set (ι × ℝ)
  | 0 => {u}
  | n + 1 => stepBall E u n ∪ ⋃ v ∈ stepBall E u n, {w | G.Step E v w}

private theorem stepBall_subset_succ (E : Set (κ × ℝ)) (u : ι × ℝ) (n : ℕ) :
    G.stepBall E u n ⊆ G.stepBall E u (n + 1) :=
  subset_union_left

private theorem mem_stepBall_self (E : Set (κ × ℝ)) (u : ι × ℝ) (n : ℕ) :
    u ∈ G.stepBall E u n := by
  induction n with
  | zero => exact mem_singleton u
  | succ n ih => exact G.stepBall_subset_succ E u n ih

private theorem mem_stepBall_succ {E : Set (κ × ℝ)} {u v w : ι × ℝ} {n : ℕ}
    (hv : v ∈ G.stepBall E u n) (hs : G.Step E v w) : w ∈ G.stepBall E u (n + 1) :=
  Or.inr (mem_iUnion₂.2 ⟨v, hv, hs⟩)

private theorem finite_stepBall [Finite κ] (E : Set (κ × ℝ)) (u : ι × ℝ) (n : ℕ) :
    (G.stepBall E u n).Finite := by
  induction n with
  | zero => exact finite_singleton u
  | succ _ ih => exact ih.union (ih.biUnion fun _ _ ↦ finite_neighbors)

private theorem stepBall_subset_comp (E : Set (κ × ℝ)) (u : ι × ℝ) (n : ℕ) :
    G.stepBall E u n ⊆ G.comp E u := by
  induction n with
  | zero => exact singleton_subset_iff.2 mem_comp_self
  | succ n ih =>
    intro w hw
    rw [stepBall, mem_union, mem_iUnion₂] at hw
    rcases hw with hw | ⟨v, hv, hs⟩
    · exact ih hw
    · exact ReflTransGen.tail (ih hv) hs

private theorem stepBall_mono_edges {E F : Set (κ × ℝ)} (hEF : E ⊆ F)
    (u : ι × ℝ) (n : ℕ) :
    G.stepBall E u n ⊆ G.stepBall F u n := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    intro w hw
    rw [stepBall, mem_union, mem_iUnion₂] at hw
    rcases hw with hw | ⟨v, hv, hs⟩
    · exact G.stepBall_subset_succ F u n (ih hw)
    · exact G.mem_stepBall_succ (ih hv) (Step.mono hs hEF)

private theorem comp_subset_stepBall_of_ncard_le {E : Set (κ × ℝ)} {u : ι × ℝ} {M : ℕ}
    (hfin : (G.comp E u).Finite) (hM : (G.comp E u).ncard ≤ M) :
    G.comp E u ⊆ G.stepBall E u M := by
  -- Each layer is the whole component, or grows whenever another step is allowed.
  have hsize (n : ℕ) :
      G.comp E u ⊆ G.stepBall E u n ∨ n + 1 ≤ (G.stepBall E u n).ncard := by
    induction n with
    | zero => exact Or.inr (by simp [stepBall])
    | succ n ih =>
      rcases ih with h | h
      · exact Or.inl (h.trans (G.stepBall_subset_succ E u n))
      by_cases heq : G.stepBall E u n = G.stepBall E u (n + 1)
      · left
        rw [← heq]
        refine G.comp_subset_of_step (G.mem_stepBall_self E u n) ?_
        intro v w hv hs
        rw [heq]
        exact G.mem_stepBall_succ hv hs
      · right
        have hlt := ncard_lt_ncard
          (Set.ssubset_iff_subset_ne.2 ⟨G.stepBall_subset_succ E u n, heq⟩)
          (hfin.subset (G.stepBall_subset_comp E u (n + 1)))
        exact Nat.succ_le_of_lt (h.trans_lt hlt)
  refine (hsize M).resolve_right fun h ↦ ?_
  have hball := ncard_le_ncard (G.stepBall_subset_comp E u M) hfin
  exact Nat.not_succ_le_self M (h.trans (hball.trans hM))

private theorem step_edgesOn_congr {A B : Set (ι × ℝ)} {u v : ι × ℝ}
    (hu : u ∈ A ↔ u ∈ B) (hv : v ∈ A ↔ v ∈ B) :
    G.Step (G.edgesOn A) u v ↔ G.Step (G.edgesOn B) u v := by
  constructor
  · intro h
    exact h.to_edgesOn (hu.1 h.mem_of_edgesOn.1) (hv.1 h.mem_of_edgesOn.2)
  · intro h
    exact h.to_edgesOn (hu.2 h.mem_of_edgesOn.1) (hv.2 h.mem_of_edgesOn.2)

/-- Finite activity tests work uniformly over families of windows with the same translations.
The parameter `r t` gives an optional uniform erosion of the windows at `t`. -/
theorem exists_finite_shape_test_windows [Finite κ] (ha : ∀ e, IsAlgebraic ℚ (G.shift e))
    (i : ι) (M : ℕ) (l u : ℝ → ι → ℝ) (r : ℝ → ℝ) :
    let H (t : ℝ) := { G with lo := l t, hi := u t }
    ∃ F : Set (ι × ℝ), F.Finite ∧ (i, 0) ∈ F ∧ (∀ p ∈ F, IsAlgebraic ℚ p.2) ∧
      (∀ t x, (H t).Small (r t) (i, x) M → (H t).shape (r t) (i, x) ⊆ F) ∧
      ∀ t x s y, (∀ p ∈ F, (H t).Active (r t) (move x p) ↔ (H s).Active (r s) (move y p)) →
        (H t).Small (r t) (i, x) M → (H t).shape (r t) (i, x) = (H s).shape (r s) (i, y) := by
  intro H
  let root : ι × ℝ := (i, 0)
  let F := G.stepBall univ root (M + 1)
  let A (t x : ℝ) := {p : ι × ℝ | (H t).Active (r t) (move x p)}
  have hsmall {t x : ℝ} (h : (H t).Small (r t) (i, x) M) :
      G.comp (G.edgesOn (A t x)) root ⊆ G.stepBall univ root M := by
    have hshape : (H t).shape (r t) (i, x) = G.comp (G.edgesOn (A t x)) root :=
      (H t).shape_eq_comp_edgesOn (r t) i x
    have hfin : ((H t).shape (r t) (i, x)).Finite := (H t).finite_shape_iff.2 h.1
    have hcard : ((H t).shape (r t) (i, x)).ncard ≤ M := by simpa only [ncard_shape] using h.2
    rw [hshape] at hfin hcard
    exact (G.comp_subset_stepBall_of_ncard_le hfin hcard).trans
      (G.stepBall_mono_edges (subset_univ _) root M)
  have hsub (t x : ℝ) (h : (H t).Small (r t) (i, x) M) : G.comp (G.edgesOn (A t x)) root ⊆ F :=
    (hsmall h).trans (G.stepBall_subset_succ univ root M)
  refine ⟨F, G.finite_stepBall univ root _, G.mem_stepBall_self univ root _, ?_, ?_, ?_⟩
  · intro p hp
    have hr : G.Reach univ root p := G.stepBall_subset_comp univ root _ hp
    simpa only [root, sub_zero] using hr.isAlgebraic_sub ha
  · intro t x h
    rw [(H t).shape_eq_comp_edgesOn (r t) i x]
    exact hsub t x h
  · intro t x s y hactive h
    rw [(H t).shape_eq_comp_edgesOn (r t) i x, (H s).shape_eq_comp_edgesOn (r s) i y]
    refine Subset.antisymm ?_ ?_
    · intro v hv
      change G.Reach (G.edgesOn (A t x)) root v at hv
      induction hv with
      | refl => exact mem_comp_self
      | tail hr hs ih =>
        exact ReflTransGen.tail ih ((G.step_edgesOn_congr (hactive _ (hsub t x h hr))
          (hactive _ (hsub t x h (ReflTransGen.tail hr hs)))).1 hs)
    · refine G.comp_subset_of_step mem_comp_self ?_
      intro v w hv hs
      -- One extra layer includes every possible neighbor of the small component.
      have hwF : w ∈ F := G.mem_stepBall_succ (hsmall h hv) (hs.mono (subset_univ _))
      exact ReflTransGen.tail hv ((G.step_edgesOn_congr (hactive _ (hsub t x h hv))
        (hactive _ hwF)).2 hs)

/-- A finite set of algebraic offsets contains every shape of size at most `M` rooted at label
`i`. Agreement of activity on these offsets preserves such a shape. -/
theorem exists_finite_shape_test [Finite κ] (ha : ∀ e, IsAlgebraic ℚ (G.shift e))
    (i : ι) (M : ℕ) :
    ∃ F : Set (ι × ℝ), F.Finite ∧ (i, 0) ∈ F ∧ (∀ p ∈ F, IsAlgebraic ℚ p.2) ∧
      (∀ t x, G.Small t (i, x) M → G.shape t (i, x) ⊆ F) ∧
      ∀ t x s y, (∀ p ∈ F, G.Active t (move x p) ↔ G.Active s (move y p)) →
        G.Small t (i, x) M → G.shape t (i, x) = G.shape s (i, y) := by
  exact G.exists_finite_shape_test_windows ha i M (fun _ ↦ G.lo) (fun _ ↦ G.hi) id

end TDCSG.CriticalRadius.IntervalSystem

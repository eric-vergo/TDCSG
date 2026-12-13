/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.OrigamiRealize

/-!
# Necessary radius for a square return

For every positive degree, realization at irrational speed implies infinitude
of the disk group. At degree zero every radius admits the empty realization.
-/

public section

namespace TDCSG.Suspension.Origami

open Set CriticalRadius.IntervalWalk

variable {n d : ℕ} {r r' s : ℝ} {O : Origami d}

theorem Realized.mono (h : O.Realized n r s) (hr : r ≤ r') : O.Realized n r' s := by
  obtain ⟨P, W, hi, hf, hw⟩ := h
  refine ⟨P, W, hi, hf, fun p ↦ ?_⟩
  obtain ⟨w, hm, hv, he⟩ := hw p
  refine ⟨w, hm, hv.mono hr, ?_⟩
  rw [applyWord_eq_globalWord_of_valid (hv.mono hr),
    ← applyWord_eq_globalWord_of_valid hv, he]

theorem realized_zero (E : Origami 0) : E.Realized n r s :=
  ⟨fun _ ↦ 0, ∅, fun p ↦ Fin.elim0 p.1, finite_empty, fun p ↦ Fin.elim0 p.1⟩

theorem iterate_step_snd (O : Origami d) (s : ℝ) (p : State d) (k : ℕ) :
    ((O.step s)^[k] p).2.val = Int.fract (p.2.val + k * s) := by
  induction k with
  | zero => simp [Int.fract_eq_self.mpr p.2.property]
  | succ k ih =>
    rw [Function.iterate_succ_apply', step_snd, ih, Int.fract_fract_add, Nat.cast_succ,
      add_mul, one_mul, add_assoc]

theorem iterate_step_injective (O : Origami d) (hs : Irrational s) (p : State d) :
    Function.Injective (fun k : ℕ ↦ (O.step s)^[k] p) := by
  intro i j he
  have h := congrArg (fun q : State d ↦ q.2.val) he
  simp only [iterate_step_snd] at h
  obtain ⟨m, hm⟩ := Int.fract_eq_fract.mp h
  by_contra hne
  have hn : (i : ℤ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  apply (hs.intCast_mul hn).ne_int m
  push_cast
  linear_combination hm

/-- Every point in any injective section implementing the return has infinite orbit. -/
theorem infinite_orbit_of_step (hs : Irrational s) {P : State d → ℂ}
    (hi : Function.Injective P)
    (hw : ∀ p, ∃ w, applyWord n r w (P p) = P (O.step s p)) (p : State d) :
    (orbit n n r r (P p)).Infinite := by
  refine Set.infinite_of_injective_forall_mem (hi.comp (O.iterate_step_injective hs p)) ?_
  intro k
  change P ((O.step s)^[k] p) ∈ _
  induction k with
  | zero => exact mem_orbit_self _ _ _ _ _
  | succ k ih =>
    obtain ⟨w, he⟩ := hw ((O.step s)^[k] p)
    rw [Function.iterate_succ_apply', ← he]
    exact applyWord_mem_orbit w ih

theorem Realized.infinite_GG (h : O.Realized n r s) (hd : 0 < d) (hs : Irrational s) :
    Infinite (GG n n r r) := by
  obtain ⟨P, W, hi, _, hw⟩ := h
  refine infinite_GG_of_infinite_orbit (infinite_orbit_of_step (O := O) (n := n) (r := r)
    hs hi ?_ (⟨0, hd⟩, ⟨0, le_rfl, one_pos⟩))
  intro p
  obtain ⟨w, _, _, he⟩ := hw p
  exact ⟨w, he⟩

theorem Realized.criticalRadius_le (h : O.Realized n r s) (hd : 0 < d) (hs : Irrational s) :
    criticalRadius n ≤ r :=
  TDCSG.criticalRadius_le (h.infinite_GG hd hs)

end TDCSG.Suspension.Origami

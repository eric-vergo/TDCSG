/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.ItineraryValidity
public import TDCSG.Continuation.GermTaylor
public import TDCSG.Continuation.GermRadius

/-!
# Concatenation and germ transport

The full concatenation realizes the displacement to the iterated phase. Its cost is
the maximum of the costs at the successive seeds. Whenever this is below the
chosen radius it induces a slope-one motion preserving every Taylor coefficient.
-/

@[expose] public section

open Set Function
open TDCSG.Continuation TDCSG.Family TDCSG.CriticalRadius.IntervalWalk

namespace TDCSG.Suspension.Chord

noncomputable section

variable {n : ℕ} (C : Chord n) {t r : ℝ}

/-- The actual list of letters for the first `k` returns. -/
def path (t : ℝ) : ℕ → List Letter
  | 0 => []
  | k + 1 => C.word t ++ path (C.next t) k

theorem path_add (t : ℝ) (k l : ℕ) :
    C.path t (k + l) = C.path t k ++ C.path (C.next^[k] t) l := by
  induction k generalizing t with
  | zero => simp [path]
  | succ k ih => rw [Nat.succ_add, path, path, ih, iterate_succ_apply, List.append_assoc]

theorem path_global (t : ℝ) (k : ℕ) (z : ℂ) :
    globalWord n (C.path t k) z = z + (C.point (C.next^[k] t) - C.point t) := by
  induction k generalizing t z with
  | zero => simp [path, globalWord]
  | succ k ih =>
    rw [path, globalWord_append, ih, C.globalWord_eq, iterate_succ_apply]
    abel

theorem path_valid (ht : t ∈ Ico (-C.half) C.half) (k : ℕ) :
    WordValid n (criticalRadius n) (C.path t k) (C.point t) (C.point t) := by
  induction k generalizing t with
  | zero => trivial
  | succ k ih =>
    rw [path, wordValid_append_iff, C.globalWord_eq, add_sub_cancel]
    exact ⟨C.valid ht, ih (C.next_mem ht)⟩

theorem path_apply (ht : t ∈ Ico (-C.half) C.half) (k : ℕ) :
    applyWord n (criticalRadius n) (C.path t k) (C.point t) = C.point (C.next^[k] t) := by
  rw [applyWord_eq_globalWord_of_valid (C.path_valid ht k), C.path_global, add_sub_cancel]

/-- The second cost is evaluated at the endpoint of the first path. -/
theorem path_cost_add (t : ℝ) (k l : ℕ) :
    wordCost n (C.path t (k + l)) (C.point t) =
      max (wordCost n (C.path t k) (C.point t))
        (wordCost n (C.path (C.next^[k] t) l) (C.point (C.next^[k] t))) := by
  rw [C.path_add, wordCost, System.price_append, run_disks, C.path_global, add_sub_cancel]
  rfl

theorem path_cost_lt {k : ℕ} (h : ∀ i < k, C.Regular (C.next^[i] t)) :
    wordCost n (C.path t k) (C.point t) < criticalRadius n := by
  induction k generalizing t with
  | zero => exact C.radius_pos
  | succ k ih =>
    rw [path, wordCost, System.price_append, run_disks, C.globalWord_eq, add_sub_cancel]
    refine max_lt (C.cost_lt (h 0 (Nat.zero_lt_succ _))) (ih ?_)
    intro i hi
    exact h (i + 1) (Nat.succ_lt_succ hi)

theorem path_radius_le (t : ℝ) (k : ℕ) :
    radius n (fun z ↦ z + (C.point (C.next^[k] t) - C.point t)) (C.point t) ≤
      ENNReal.ofReal (wordCost n (C.path t k) (C.point t)) := by
  rw [← funext (C.path_global t k)]
  exact radius_le_wordCost _ _ _

/-- Motion of the specified path at any radius strictly exceeding its cost. -/
def motion {k : ℕ} (h : wordCost n (C.path t k) (C.point t) < r) :
    Motion n r (C.point t) (C.point (C.next^[k] t)) where
  slope := 1
  legal := by
    refine ⟨_, h, (active_iff_reachableFrame C.order_ne).mp ⟨C.path t k, ?_, ?_⟩⟩
    · funext z
      simp only [one_mul, C.path_global]
    · exact (wordCost_le_iff (wordCost_nonneg _ _ _)).mp le_rfl

theorem motion_act {k : ℕ} (h : wordCost n (C.path t k) (C.point t) < r) (z : ℂ) :
    (C.motion h).act z = globalWord n (C.path t k) z := by
  rw [C.path_global]
  simp only [motion, Motion.act, one_mul]
  abel

theorem coeff_transport {k : ℕ} (h : wordCost n (C.path t k) (C.point t) < r)
    (p : HolGerm (C.point t)) (j : ℕ) :
    ((C.motion h).transport p).coeff j = p.coeff j := by
  simp [Continuation.coeff_transport, motion]

end
end TDCSG.Suspension.Chord
end

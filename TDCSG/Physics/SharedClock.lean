/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SharedClockGeometry

/-!
# Shared words on the four-tick clock

For distinct endpoints with a changed directed separation, the two disjointness
tests are sufficient at the half-tick reference phase. Two distinct allowed
shifts force a reflection of the main register. Its exact cost is nine or ten.
-/

@[expose] public section

open Real TDCSG.Physics.SpinMask TDCSG.Physics.SensorBlocks TDCSG.Physics.ThickClock

namespace TDCSG.Physics.SharedClock

/-- Sharp positional cost in signed powers. -/
def Optimal (n : ℕ) (P : Word → Prop) : Prop :=
  (∃ w, w.length = n ∧ P w) ∧ ∀ w, P w → n ≤ w.length

/-- The ten-block word in multiplication order, with a left quarter-turn acting first. -/
def ten : Word :=
  [(true, 1), (false, 1), (true, 1), (false, 3), (true, 1),
    (false, 1), (true, 1), (false, 3), (true, 1), (false, 1)]

/-- The requested adjacent swap, leaving both remaining ticks unconstrained. -/
def swapAt (x : ℝ) : Word → Prop := Moves (Circle.exp x) 2 (2 : ZMod 4) 3 3 2

theorem left_iff (w : Word) : swapAt (-(π / 4)) w ↔ run w 2 = 3 ∧ run w 3 = 2 :=
  moves_iff_run 2 3 3 2 w

theorem right_iff (w : Word) : swapAt (3 * π / 4) w ↔ run w 0 = 1 ∧ run w 1 = 0 := by
  unfold swapAt
  rw [← opposite_phase, moves_phase, moves_iff_run]
  rfl

/-- Individual controls. The second registration swaps two active ticks on the
reference square, so the exterior reversal bound alone would not cover it. -/
theorem single_costs :
    Optimal 7 (swapAt (-(π / 4))) ∧ Optimal 7 (swapAt (3 * π / 4)) := by
  have h₀ := (square_test 0).mpr (by decide)
  have h₁ := (square_test 1).mpr (by decide)
  have h₂ := mt (square_test 2).mp (by decide)
  refine ⟨ThickClock.sharp (by norm_num) (by norm_num) (by decide) h₀ h₁ (by decide)
    h₂ (mt (square_test (2 + 1)).mp (by decide)), ?_, ?_⟩
  · obtain ⟨w, hw, hm⟩ := seven (by norm_num) (by norm_num) ⟨_, h₀⟩ ⟨_, h₂⟩
      (by decide : (1 : ZMod 4) ≠ 0) (by decide : (0 : ZMod 4) ≠ 1)
    exact ⟨w, hw, (right_iff w).mpr ((moves_iff_run _ _ _ _ _).mp hm)⟩
  intro w hw
  obtain ⟨ha, hb⟩ := (right_iff w).mp hw
  have ht : ∀ z : Fin 6, z ≠ 1 → z ≠ 0 → 7 ≤ cost 1 0 z := by decide +kernel
  refine le_trans ?_ (cost_le w)
  rw [ha, hb]
  apply ht
  · rw [← ha]; exact (run_injective w).ne (by decide)
  rw [← hb]; exact (run_injective w).ne (by decide)

theorem ten_spec : ten.length = 10 ∧ swapAt (-(π / 4)) ten ∧ swapAt (3 * π / 4) ten := by
  rw [left_iff, right_iff]
  decide +kernel

/-- The minimum for a single word working at both specified angles. -/
theorem shared_cost : Optimal 10 (fun w ↦ swapAt (-(π / 4)) w ∧ swapAt (3 * π / 4) w) := by
  refine ⟨⟨ten, ten_spec⟩, fun w hw ↦ ?_⟩
  obtain ⟨ha, hb⟩ := (right_iff w).mp hw.2
  have h := cost_le w
  rw [ha, hb, ((left_iff w).mp hw.1).1] at h
  exact h

/-- A reflection fixing two opposite ticks costs nine. Exchanging both adjacent
pairs costs ten. The axis is specified by the sum of each tick and its image. -/
theorem reflection_cost (r : ZMod 4) :
    Optimal (if r.val % 2 = 0 then 9 else 10)
      (fun w ↦ ∀ i : ZMod 4, run w (main i) = main (r - i)) := by
  have hc : ∀ s : ZMod 4, cost (main (s - 0)) (main (s - 1)) (main (s - 2)) =
      if s.val % 2 = 0 then 9 else 10 := by decide +kernel
  rw [← hc r]
  constructor
  · have hd : ∀ s : ZMod 4, main (s - 0) ≠ main (s - 1) ∧ main (s - 0) ≠ main (s - 2) ∧
        main (s - 1) ≠ main (s - 2) := by decide +kernel
    obtain ⟨w, hw, h₀, h₁, h₂⟩ := attain _ _ _ (hd r)
    refine ⟨w, hw, fun i ↦ ?_⟩
    rw [run_complete w, h₀, h₁, h₂]
    clear hw h₀ h₁ h₂
    revert r i
    decide +kernel
  intro w hw
  have h := cost_le w
  change cost (run w (main 0)) (run w (main 1)) (run w (main 2)) ≤ w.length at h
  rwa [hw, hw, hw] at h

variable {a b c d s t : ZMod 4} {T : Set (ZMod 4)}

/-- With a changed directed separation, two compatible shifts must be opposite.
Both separations are odd and one reverses the other. -/
theorem opposite_shifts (hab : b ≠ a) (hcd : d ≠ c) (hne : d - c ≠ b - a)
    (he : Clear T (b - a)) (hf : Clear T (d - c)) (hs : s ∈ T) (ht : t ∈ T) (hst : s ≠ t) :
    t - s = 2 ∧ d - c = -(b - a) ∧
      ∀ x : ZMod 4, x = 0 ∨ x = b - a ∨ x = -2 ∨ x = b - a - 2 := by
  have h : ∀ e f g : ZMod 4, (e ≠ 0 ∧ f ≠ 0 ∧ f ≠ e ∧ g ≠ 0) →
      g ≠ e → -g ≠ e → g ≠ f → -g ≠ f →
      g = 2 ∧ f = -e ∧ e ≠ 2 := by decide +kernel
  have hc : ∀ e : ZMod 4, e ≠ 0 → e ≠ 2 → ∀ x : ZMod 4,
      x = 0 ∨ x = e ∨ x = -2 ∨ x = e - 2 := by decide +kernel
  suffices t - s = 2 ∧ d - c = -(b - a) ∧ b - a ≠ 2 from
    ⟨this.1, this.2.1, hc _ (sub_ne_zero.mpr hab) this.2.2⟩
  apply h _ _ _ ⟨sub_ne_zero.mpr hab, sub_ne_zero.mpr hcd, hne, sub_ne_zero.mpr hst.symm⟩
  · intro h; exact he s hs (by rw [← h, add_sub_cancel]; exact ht)
  · intro h; exact he t ht (by rw [← h, neg_sub, add_sub_cancel]; exact hs)
  · intro h; exact hf s hs (by rw [← h, add_sub_cancel]; exact ht)
  · intro h; exact hf t ht (by rw [← h, neg_sub, add_sub_cancel]; exact hs)

private theorem shared_reflection (hab : b ≠ a) (hcd : d ≠ c) (hne : d - c ≠ b - a)
    (he : Clear T (b - a)) (hf : Clear T (d - c)) (hs : s ∈ T) (ht : t ∈ T) (hst : s ≠ t)
    (w : Word) :
    Shared reference 2 T a b c d w ↔
      ∀ i : ZMod 4, run w (main i) = main (a + c - (s + s) - i) := by
  obtain ⟨hgap, hrev, hcover⟩ := opposite_shifts hab hcd hne he hf hs ht hst
  have hp (v : ZMod 4) (hv : v ∈ T) : v + v = s + s := by
    by_cases h : s = v
    · rw [h]
    have ht' := (opposite_shifts hab hcd hne he hf hs hv h).1
    have hd : ∀ i j : ZMod 4, j - i = 2 → j + j = i + i := by decide +kernel
    exact hd _ _ ht'
  have ha (v : ZMod 4) (hv : v ∈ T) : a + c - (s + s) - (a - v) = c - v := by
    rw [← hp v hv]; abel
  have hb (v : ZMod 4) (hv : v ∈ T) : a + c - (s + s) - (b - v) = d - v := by
    rw [← hp v hv]
    linear_combination (norm := abel) -hrev
  simp only [shared_iff, moves_iff_run]
  constructor
  · intro hw i
    have h₁ (v : ZMod 4) (hv : v ∈ T) : run w (main (a - v)) =
        main (a + c - (s + s) - (a - v)) := by rw [ha v hv, (hw v hv).1]
    have h₂ (v : ZMod 4) (hv : v ∈ T) : run w (main (b - v)) =
        main (a + c - (s + s) - (b - v)) := by rw [hb v hv, (hw v hv).2]
    rcases hcover (i - (a - s)) with h | h | h | h
    · rw [sub_eq_zero.mp h]; exact h₁ s hs
    · rw [show i = b - s by linear_combination (norm := abel) h]; exact h₂ s hs
    · rw [show i = a - t by linear_combination (norm := abel) h + hgap]; exact h₁ t ht
    rw [show i = b - t by linear_combination (norm := abel) h + hgap]; exact h₂ t ht
  intro hw v hv
  rw [hw, hw, ha v hv, hb v hv]
  exact ⟨rfl, rfl⟩

/-- In the compatible case with at least two shifts, the minimum depends only on the
parity of the sum of the first input and output. -/
theorem multiple_cost (hab : b ≠ a) (hcd : d ≠ c) (hne : d - c ≠ b - a)
    (he : Clear T (b - a)) (hf : Clear T (d - c)) (hT : T.Nontrivial) :
    Optimal (if (a + c).val % 2 = 0 then 9 else 10) (Shared reference 2 T a b c d) := by
  obtain ⟨s, hs, t, ht, hst⟩ := hT
  have hp : ∀ u v : ZMod 4, (u - (v + v)).val % 2 = u.val % 2 := by decide +kernel
  have h := reflection_cost (a + c - (s + s))
  rw [hp] at h
  simpa only [Optimal, shared_reflection hab hcd hne he hf hs ht hst] using h

/-- At the reference square the collision tests suffice for every shift set,
including the empty set. The same ten-block budget works for every feasible request. -/
theorem square_iff (hab : b ≠ a) (hcd : d ≠ c) (hne : d - c ≠ b - a) :
    (∃ w : Word, w.length ≤ 10 ∧ Shared reference 2 T a b c d w) ↔
      Clear T (b - a) ∧ Clear T (d - c) := by
  refine ⟨fun ⟨_, _, hw⟩ ↦ necessary hne hw, ?_⟩
  rintro ⟨he, hf⟩
  by_cases hT : T.Subsingleton
  · by_cases hn : T.Nonempty
    · obtain ⟨s, hs⟩ := hn
      obtain ⟨w, hw, hm⟩ := seven (by norm_num) (by norm_num)
        ⟨_, (square_test 0).mpr (by decide)⟩ ⟨_, mt (square_test 2).mp (by decide)⟩
        (show b - s ≠ a - s from sub_left_injective.ne hab)
        (show d - s ≠ c - s from sub_left_injective.ne hcd)
      refine ⟨w, by omega, shared_iff.mpr fun t ht ↦ ?_⟩
      rw [hT ht hs]
      exact hm
    exact ⟨[], by decide, fun s hs ↦ (hn ⟨s, hs⟩).elim⟩
  obtain ⟨w, hw, hm⟩ := (multiple_cost hab hcd hne he hf (Set.not_subsingleton_iff.mp hT)).1
  exact ⟨w, by split at hw <;> omega, hm⟩

end TDCSG.Physics.SharedClock

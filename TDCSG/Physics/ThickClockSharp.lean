/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ThickClock

/-!
# Sharpness for reversal of adjacent exterior ticks
-/

@[expose] public section

open Equiv Metric TDCSG.Continuation.CyclicSensor TDCSG.Physics.SpinMask
open TDCSG.Physics.SensorBlocks

namespace TDCSG.Physics.ThickClock

noncomputable section

variable {p : ℕ} [NeZero p] {u : Circle} {R : ℝ}

private theorem one_step (hR : 1 ≤ R) (u : Circle) (w : Word) (hw : w.length ≤ 1) :
    ∃ s : ZMod p, ∀ i, ¬ Active u R i → (eval p 2 R w).1 (site u i) = site u (i + s) := by
  cases w with
  | nil => exact ⟨0, by simp⟩
  | cons b w =>
    have he : w = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at hw; omega)
    subst w
    obtain ⟨b, k⟩ := b
    cases b <;> simp only [eval_single, gate_zpow_fst (zero_le_one.trans hR),
      center, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨-k, fun i _ ↦ by rw [shift hR, sub_eq_add_neg]⟩
    exact ⟨0, fun i hi ↦ by rw [idle hi, add_zero]⟩

private theorem two_steps (hR : 1 ≤ R) (u : Circle) (w : Word) (hw : w.length ≤ 2) :
    ∃ (s : ZMod p) (k : ℤ), ∀ i, ¬ Active u R i →
      (eval p 2 R w).1 (site u i) = (diskPerm 2 rightCenter R ^ k) (site u (i + s)) := by
  cases w with
  | nil => exact ⟨0, 0, by simp⟩
  | cons b w =>
    obtain ⟨s, hs⟩ := one_step (p := p) hR u w (by rw [List.length_cons] at hw; omega)
    obtain ⟨b, k⟩ := b
    cases b <;> simp only [eval, Prod.fst_mul, Perm.mul_apply,
      gate_zpow_fst (zero_le_one.trans hR), center, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨s - (k : ZMod p), 0, fun i hi ↦ by
        rw [hs i hi, shift hR, zpow_zero, Perm.one_apply, add_sub_assoc]⟩
    exact ⟨s, k, fun i hi ↦ by rw [hs i hi]⟩

-- At the middle of six blocks each initially exterior tick is either still on
-- the main ring with the common shift y, or parked after the common shift x.
private def Mid (u : Circle) (R : ℝ) (p : ℕ) [NeZero p] (w : Word) : Prop :=
  ∃ x y : ZMod p, ∀ i, ¬ Active u R i →
    (Active u R (i + x) → (eval p 2 R w).1 (site u i) = bay u (i + x)) ∧
    (¬ Active u R (i + x) → (eval p 2 R w).1 (site u i) = site u (i + y))

private theorem middle (hR : 1 ≤ R) (hr : R < 3) (u : Circle) (p : ℕ) [NeZero p]
    (w : Word) (hw : w.length ≤ 3) : Mid u R p w := by
  unfold Mid
  cases w with
  | nil => exact ⟨0, 0, fun i hi ↦ by simp [hi]⟩
  | cons b w =>
    obtain ⟨s, k, hs⟩ := two_steps (p := p) hR u w (by rw [List.length_cons] at hw; omega)
    obtain ⟨b, m⟩ := b
    cases b <;> simp only [eval, Prod.fst_mul, Perm.mul_apply,
      gate_zpow_fst (zero_le_one.trans hR), center, Bool.false_eq_true, ↓reduceIte]
    · rcases half R k with hk | hk
      · refine ⟨0, s - (m : ZMod p), fun i hi ↦ ?_⟩
        simp [hi, hs i hi, hk, shift hR, add_sub_assoc]
      refine ⟨s, s - (m : ZMod p), fun i hi ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩⟩
      · rw [hs i hi, hk, park ha, hold hr]
      rw [hs i hi, idle ha, shift hR, add_sub_assoc]
    rcases half R (m + k) with hk | hk
    · refine ⟨0, s, fun i hi ↦ ?_⟩
      rw [add_zero]
      refine ⟨fun h ↦ (hi h).elim, fun _ ↦ ?_⟩
      rw [hs i hi, ← Perm.mul_apply, ← zpow_add, hk, Perm.one_apply]
    refine ⟨s, s, fun i hi ↦ ?_⟩
    rw [hs i hi, ← Perm.mul_apply, ← zpow_add]
    exact ⟨fun ha ↦ by rw [hk, park ha], fun ha ↦ idle ha _⟩

private theorem compare_middle {x y s t : ZMod p} {v w : Word} {a c : ZMod p}
    (hv : (Active u R (a + x) → (eval p 2 R v).1 (site u a) = bay u (a + x)) ∧
      (¬ Active u R (a + x) → (eval p 2 R v).1 (site u a) = site u (a + y)))
    (hw : (Active u R (c + s) → (eval p 2 R w).1 (site u c) = bay u (c + s)) ∧
      (¬ Active u R (c + s) → (eval p 2 R w).1 (site u c) = site u (c + t)))
    (he : (eval p 2 R v).1 (site u a) = (eval p 2 R w).1 (site u c)) :
    (Active u R (a + x) ∧ Active u R (c + s) ∧ a + x = c + s) ∨
      (¬ Active u R (a + x) ∧ ¬ Active u R (c + s) ∧ a + y = c + t) := by
  by_cases ha : Active u R (a + x) <;> by_cases hc : Active u R (c + s)
  · rw [hv.1 ha, hw.1 hc] at he
    exact .inl ⟨ha, hc, site_injective u (sub_right_injective he)⟩
  · exact (bay_ne_site u _ _ (((hv.1 ha).symm.trans he).trans (hw.2 hc))).elim
  · exact (bay_ne_site u _ _ (((hw.1 hc).symm.trans he.symm).trans (hv.2 ha))).elim
  exact .inr ⟨ha, hc, site_injective u (((hv.2 ha).symm.trans he).trans (hw.2 hc))⟩

/-- A single parking position that clears both directed separations. -/
def Common (u : Circle) (R : ℝ) (e f : ZMod p) : Prop :=
  ∃ i, Active u R i ∧ ¬ Active u R (i + e) ∧ ¬ Active u R (i + f)

/-- For exterior endpoints a change of separation within six blocks requires
one common parking position, with either the first or the second tick parked. -/
theorem short (hR : 1 ≤ R) (hr : R < 3) {a b c d : ZMod p} {w : Word}
    (ha : ¬ Active u R a) (hb : ¬ Active u R b) (hc : ¬ Active u R c) (hd : ¬ Active u R d)
    (hne : d - c ≠ b - a) (hm : Moves u R a b c d w) (hw : w.length ≤ 6) :
    Common u R (b - a) (d - c) ∨ Common u R (a - b) (c - d) := by
  obtain ⟨x, y, hv⟩ := middle hR hr u p (w.drop 3) (by rw [List.length_drop]; omega)
  obtain ⟨s, t, hu⟩ := middle hR hr u p (undo (w.take 3)) (by
    simp only [undo, List.length_map, List.length_reverse, List.length_take]; omega)
  have meet (i j : ZMod p) (he : (eval p 2 R w).1 (site u i) = site u j) :
      (eval p 2 R (w.drop 3)).1 (site u i) =
        (eval p 2 R (undo (w.take 3))).1 (site u j) := by
    rw [← List.take_append_drop 3 w, eval_append, Prod.fst_mul, Perm.mul_apply] at he
    rw [eval_undo, Prod.fst_inv, ← he, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
  have bad (l r : ZMod p) (h₁ : a + l = c + r) (h₂ : b + l = d + r) : False := by
    apply hne
    rw [← add_sub_add_right_eq_sub d c r, ← h₁, ← h₂, add_sub_add_right_eq_sub]
  rcases compare_middle (hv _ ha) (hu _ hc) (meet _ _ hm.1) with
    ⟨h₁, _, he⟩ | ⟨h₁, h₂, he⟩ <;>
    rcases compare_middle (hv _ hb) (hu _ hd) (meet _ _ hm.2) with
      ⟨h₃, _, hf⟩ | ⟨h₃, h₄, hf⟩
  · exact (bad _ _ he hf).elim
  · refine .inl ⟨_, h₁, ?_, ?_⟩
    · rwa [show a + x + (b - a) = b + x by abel]
    rwa [he, show c + s + (d - c) = d + s by abel]
  · refine .inr ⟨_, h₃, ?_, ?_⟩
    · rwa [show b + x + (a - b) = a + x by abel]
    rwa [hf, show d + s + (c - d) = c + s by abel]
  exact (bad _ _ he hf).elim

private theorem up_to_two (hR : 1 ≤ R) (u : Circle) (w : Word) (hw : w.length ≤ 2) :
    ∃ s : ZMod p, ∀ i, ¬ Active u R i →
      (eval p 2 R w).1 (site u i) = bay u (i + s) ∨
      (eval p 2 R w).1 (site u i) = site u (i + s) := by
  obtain ⟨s, k, hs⟩ := two_steps (p := p) hR u w hw
  refine ⟨s, fun i hi ↦ ?_⟩
  rw [hs i hi]
  by_cases h : Active u R (i + s)
  · rcases half R k with hk | hk
    · exact .inr (by rw [hk, Perm.one_apply])
    exact .inl (by rw [hk, park h])
  exact .inr (idle h _)

/-- Every change in directed separation between exterior endpoints costs at least five. -/
theorem five_le (hR : 1 ≤ R) {a b c d : ZMod p} {w : Word}
    (ha : ¬ Active u R a) (hb : ¬ Active u R b) (hc : ¬ Active u R c) (hd : ¬ Active u R d)
    (hne : d - c ≠ b - a) (hm : Moves u R a b c d w) : 5 ≤ w.length := by
  by_contra! hw
  obtain ⟨x, hv⟩ := up_to_two (p := p) hR u (w.drop 2) (by rw [List.length_drop]; omega)
  obtain ⟨s, hu⟩ := up_to_two (p := p) hR u (undo (w.take 2)) (by
    simp only [undo, List.length_map, List.length_reverse, List.length_take]; omega)
  have meet (i j : ZMod p) (hi : ¬ Active u R i) (hj : ¬ Active u R j)
      (he : (eval p 2 R w).1 (site u i) = site u j) : i + x = j + s := by
    rw [← List.take_append_drop 2 w, eval_append, Prod.fst_mul, Perm.mul_apply] at he
    have h := hu j hj
    rw [eval_undo, Prod.fst_inv, ← he, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply] at h
    rcases hv i hi with h₁ | h₁ <;> rcases h with h₂ | h₂
    · exact site_injective u (sub_right_injective (h₁.symm.trans h₂))
    · exact (bay_ne_site u _ _ (h₁.symm.trans h₂)).elim
    · exact (bay_ne_site u _ _ (h₂.symm.trans h₁)).elim
    exact site_injective u (h₁.symm.trans h₂)
  apply hne
  rw [← add_sub_add_right_eq_sub d c s, ← meet _ _ ha hc hm.1, ← meet _ _ hb hd hm.2,
    add_sub_add_right_eq_sub]

private theorem park_once (hR : 1 ≤ R) (hr : R < 3) {a b c d : ZMod p}
    (h : Common u R (b - a) (d - c)) : ∃ w : Word, w.length = 5 ∧ Moves u R a b c d w := by
  obtain ⟨i, hi, hb, hd⟩ := h
  refine ⟨[(false, (i - c).val), (true, 1), (false, ((b - a) - (d - c)).val),
    (true, 1), (false, (a - i).val)], rfl, ?_⟩
  simp only [Moves, eval, Prod.fst_mul, gate_zpow_fst (zero_le_one.trans hR),
    center, Bool.false_eq_true, ↓reduceIte, Perm.mul_apply, Prod.fst_one, Perm.one_apply,
    shift hR, Int.cast_natCast, ZMod.natCast_zmod_val, sub_sub_cancel,
    show b - (a - i) = i + (b - a) by abel]
  constructor
  · rw [zpow_one, park hi, hold hr, release hi, shift hR, Int.cast_natCast,
      ZMod.natCast_zmod_val, sub_sub_cancel]
  · rw [idle hb, shift hR, Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_assoc,
      sub_sub_cancel, idle hd, shift hR, Int.cast_natCast, ZMod.natCast_zmod_val]
    congr 1
    abel

/-- Exact five-block criterion for exterior pairs changing their directed separation. -/
theorem five_iff (hR : 1 ≤ R) (hr : R < 3) {a b c d : ZMod p}
    (ha : ¬ Active u R a) (hb : ¬ Active u R b) (hc : ¬ Active u R c) (hd : ¬ Active u R d)
    (hne : d - c ≠ b - a) :
    (∃ w : Word, w.length = 5 ∧ Moves u R a b c d w) ↔
      Common u R (b - a) (d - c) ∨ Common u R (a - b) (c - d) := by
  constructor
  · rintro ⟨w, hw, hm⟩
    exact short hR hr ha hb hc hd hne hm (by omega)
  rintro (h | h)
  · exact park_once hR hr h
  obtain ⟨w, hw, he, hf⟩ := park_once hR hr h
  exact ⟨w, hw, hf, he⟩

/-- Reversing two adjacent exterior ticks costs exactly seven when the active set is
nonempty and has no isolated tick. This includes a contiguous run of length at least two. -/
theorem reverse_adjacent (hR : 1 ≤ R) (hr : R < 3) (hp : 2 < p)
    (hi : ∃ i : ZMod p, Active u R i)
    (hn : ∀ i : ZMod p, Active u R i → Active u R (i + 1) ∨ Active u R (i - 1))
    {a : ZMod p} (ha : ¬ Active u R a) (hb : ¬ Active u R (a + 1)) :
    (∃ w : Word, w.length = 7 ∧ Moves u R a (a + 1) (a + 1) a w) ∧
      ∀ w, Moves u R a (a + 1) (a + 1) a w → 7 ≤ w.length := by
  have : Fact (1 < p) := ⟨by omega⟩
  have h : a + 1 ≠ a := by simp
  refine ⟨seven hR hr hi ⟨a, ha⟩ h h.symm, fun w hw ↦ ?_⟩
  by_contra! hl
  have hd : a - (a + 1) ≠ a + 1 - a := by
    intro he
    have hz : ((2 : ℕ) : ZMod p) = 0 := by
      rw [show ((2 : ℕ) : ZMod p) = (a + 1 - a) - (a - (a + 1)) by push_cast; ring,
        he, sub_self]
    have := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt hp, ZMod.val_zero] at this
    contradiction
  have hs := short hR hr ha hb hb ha hd hw (by omega)
  simp only [Common, add_sub_cancel_left, sub_add_eq_sub_sub, sub_self, zero_sub,
    ← sub_eq_add_neg] at hs
  rcases hs with ⟨i, hi, h₁, h₂⟩ | ⟨i, hi, h₂, h₁⟩ <;> exact (hn i hi).elim h₁ h₂

end

end TDCSG.Physics.ThickClock

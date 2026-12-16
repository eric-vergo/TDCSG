/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tensor.AdaptiveProfileBasic

/-! # The cyclic boundary adversary -/

@[expose] public noncomputable section

open TDCSG.Tiling PatternCapacity

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.AdaptiveProfile

open StripLabels

variable {m b q : ℕ} {z : Fin m × Site → ℂ}

private def flipTwo (u : Word m) (a b : Fin m) : Word m :=
  fun i ↦ if i = a ∨ i = b then !u i else u i

private theorem mismatches_flipTwo_iff (u c : Word m) {a b : Fin m} (hab : a ≠ b) :
    mismatches (flipTwo u a b) c = mismatches u c ↔ (u a = u b ↔ c a ≠ c b) := by
  let f (w : Word m) (i : Fin m) : ℕ := if w i ≠ c i then 1 else 0
  have hsum (w : Word m) :
      mismatches w c = (∑ i ∈ (Finset.univ.erase a).erase b, f w i) + f w b + f w a := by
    rw [Finset.sum_erase_add _ _ (by simp [Ne.symm hab]), Finset.sum_erase_add _ _ (by simp)]
    rw [mismatches, Finset.card_eq_sum_ones, Finset.sum_filter]
  have he : (∑ i ∈ (Finset.univ.erase a).erase b, f (flipTwo u a b) i) =
      ∑ i ∈ (Finset.univ.erase a).erase b, f u i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hb := (Finset.mem_erase.mp hi).1
    have ha := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [f, flipTwo, ha, hb]
  rw [hsum, hsum, he, add_assoc, add_assoc, Nat.add_left_cancel_iff]
  simpa only [f, flipTwo, true_or, or_true, ite_true] using (by decide : ∀ x y p r : Bool,
    ((if (!y) ≠ r then 1 else 0) + (if (!x) ≠ p then 1 else 0) =
      (if y ≠ r then 1 else 0) + (if x ≠ p then 1 else 0)) ↔ (x = y ↔ p ≠ r))
    (u a) (u b) (c a) (c b)

/-- A hidden word fixed by the first boundary has a collision supported on the
groups adjacent to each other boundary, and that boundary distinguishes the two inputs. -/
theorem cyclic_adversary (hb : 2 ≤ b) (e : Fin b ↪o Fin m) (first : Fin b) :
    ∃ u : Word m, ∀ j : Fin b, j ≠ first → ∃ v : Word m,
      ∀ (t : Fin b) (o : Bool),
        (mismatches u (cut m (e t).val o) = mismatches v (cut m (e t).val o)) ↔ t ≠ j := by
  let parity (i : Fin b) := decide (i.val % 2 = 1) ^^ decide (b % 2 = 0 ∧ i < first)
  let u := Function.extend e parity (fun _ ↦ false)
  have hu (i : Fin b) : u (e i) = parity i := e.injective.extend_apply _ _ _
  have hcut (t i : Fin b) (o : Bool) :
      cut m (e t).val o (e i) = if i < t then !o else o := by
    simp only [cut, ← Fin.lt_def, e.lt_iff_lt]
  refine ⟨u, fun j hj ↦ ?_⟩
  by_cases hj0 : j.val = 0
  · let l : Fin b := ⟨b - 1, by omega⟩
    have hlf : ¬l < first := by
      have := first.isLt
      simp only [Fin.lt_def, l]
      omega
    have hjf : j < first := by
      rw [Fin.lt_def]
      have hn : j.val ≠ first.val := fun h ↦ hj (Fin.ext h)
      omega
    have hlj : l ≠ j := by
      intro h
      have hh := congrArg Fin.val h
      dsimp only [l] at hh
      omega
    have hsame : u (e l) = u (e j) := by
      simp only [hu, parity, hlf, hjf, and_false, and_true, decide_false, Bool.xor_false,
        hj0, Nat.zero_mod, Nat.zero_ne_one, Bool.false_xor]
      rw [decide_eq_decide]
      change (b - 1) % 2 = 1 ↔ b % 2 = 0
      omega
    refine ⟨flipTwo u (e l) (e j), fun t o ↦ ?_⟩
    rw [eq_comm, mismatches_flipTwo_iff _ _ (e.injective.ne hlj), hsame, eq_self, true_iff,
      hcut, hcut]
    have hlt : ¬l < t := by
      have := t.isLt
      simp only [Fin.lt_def, l]
      omega
    have hjt : j < t ↔ t ≠ j := by
      rw [Fin.lt_def, Ne, Fin.ext_iff]
      omega
    cases o <;> simp [hlt, hjt]
  · let l : Fin b := ⟨j.val - 1, by omega⟩
    have hlj : l ≠ j := by
      intro h
      have hh := congrArg Fin.val h
      dsimp only [l] at hh
      omega
    have hbefore : l < first ↔ j < first := by
      simp only [Fin.lt_def, l]
      have hn : j.val ≠ first.val := fun h ↦ hj (Fin.ext h)
      omega
    have hdifferent : u (e l) ≠ u (e j) := by
      rw [hu, hu]
      simp only [parity, hbefore, ne_eq, Bool.xor_left_inj, decide_eq_decide, l]
      omega
    refine ⟨flipTwo u (e l) (e j), fun t o ↦ ?_⟩
    rw [eq_comm, mismatches_flipTwo_iff _ _ (e.injective.ne hlj), hcut, hcut]
    have ht : t = j ↔ l < t ∧ ¬j < t := by
      rw [Fin.ext_iff]
      simp only [Fin.lt_def, l]
      omega
    have hlt : j < t → l < t := by
      simp only [Fin.lt_def, l]
      omega
    by_cases h : t = j
    · subst t
      have hl : l < j := (ht.mp rfl).1
      cases o <;> simp [hdifferent, hl]
    · by_cases hl : l < t
      · have hr : j < t := by
          by_contra hn
          exact h (ht.mpr ⟨hl, hn⟩)
        simp [hdifferent, hl, hr, h]
      · have hr : ¬ j < t := fun hh ↦ hl (hlt hh)
        simp [hdifferent, hl, hr, h]

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.AdaptiveProfile

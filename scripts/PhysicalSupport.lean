/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/

import TDCSG.Tiling

/-! # Physical repeated parity checks through the tiling interface -/

open TDCSG TDCSG.Tiling.TripleCode TDCSG.Tiling.PhysicalSupport TDCSG.Tiling.Distance

namespace PhysicalSupportChecks

example : ∃ u x, Realizes 3 3 3 680 u x :=
  nine (by decide) (by decide) le_rfl

example : ∃ u x, Realizes 3 6 3 680 u x :=
  nine (by decide) (by decide) le_rfl

example : ∃ u x, Realizes 4 4 3 680 u x :=
  nine (by decide) (by decide) le_rfl

example : ∃ u x, Realizes 5 7 16 1000 u x :=
  exists_realization (a := 3) (by decide) (by decide) (by decide) (by decide) (by norm_num)

/-- Distinct shifts in a common orbit give exactly the support of the
distance-three code. There is also an excluded reading in that orbit. -/
theorem selected {m n : ℕ} {r : ℝ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hr : 1000 ≤ r) :
    distance column = 3 ∧ ∃ (u : Addr 3 → ℂ) (x : (Fin 3 → Bool) → ℂ),
      Function.Injective u ∧ Function.Injective x ∧
      (∀ j, u j ∈ orbit m n r r 0) ∧ (∀ p, x p ∈ orbit m n r r 0) ∧
      (∀ y, (∃ i, column i y ≠ 0) ↔ ∃ p, ∀ j, u j - x p ∈ orbit m n r r 0 ↔ y j = true) ∧
      ∃ z ∈ orbit m n r r 0, ∃ y, (∀ j, u j - z ∈ orbit m n r r 0 ↔ y j = true) ∧
        ∀ i, column i y = 0 := by
  obtain ⟨u, x, h⟩ := nine hm hn (show 680 ≤ r by linarith)
  exact ⟨distance_eq, u, x, h.addresses, h.shifts, h.address_mem, h.shift_mem, h.support,
    h.outside_support (by decide)⟩

example : ¬ Function.Injective (word 0) := by
  intro h
  have e : (false, false, false) = (true, false, false) := h (funext fun j ↦ j.2.elim0)
  cases e

example : ¬ (∃ i, column i (fun j ↦ decide (j.2 = 0)) ≠ 0) := by
  rw [column, support_encode_iff]
  rintro ⟨p, hp⟩
  have h := (hp (0, 0)).trans (hp (0, 1)).symm
  contradiction

example : ¬ (∀ c : ℕ, 0 < c → ∃ u x, Realizes 3 6 c 680 u x) := by
  rw [all_copies_iff (by decide) (by decide) le_rfl]
  decide

example : ∀ c : ℕ, 0 < c → ∃ u x, Realizes 5 5 c 680 u x :=
  (all_copies_iff (by decide) (by decide) le_rfl).mpr (by decide)

/-- Every prefix of at least three copies keeps the distance at three. -/
theorem mixed :
    ∃ (u : Fin 3 × ℕ → ℂ) (x : (Fin 3 → Bool) → ℂ), Function.Injective u ∧
      ∀ c : ℕ, 3 ≤ c →
        Realizes 3 4 c 680 (fun j ↦ u (j.1, j.2.val)) x ∧ distance (encode c) = 3 := by
  obtain ⟨u, x, hi, h⟩ := (prefixes_iff (m := 3) (n := 4) (r := 680) (by decide)
    (by decide) le_rfl).mpr (by decide)
  refine ⟨u, x, hi, fun c hc ↦ ⟨h c (by omega), ?_⟩⟩
  have : NeZero c := ⟨by omega⟩
  exact distance_encode.trans (min_eq_right hc)

/-- At fixed positive spacing even the fivefold lists have bounded size. -/
example : ∃ c : ℕ, 0 < c ∧ ¬ ∃ u x, Realizes 5 5 c 680 u x ∧
    ∀ i j : Fin c, i ≠ j → (1 : ℝ) / 100 ≤ dist (u (0, i)) (u (0, j)) := by
  obtain ⟨N, hN⟩ := spacing_bound (by norm_num : (1 : ℝ) ≤ 680)
    (by norm_num : 0 < (1 : ℝ) / 100)
  refine ⟨N + 1, by omega, ?_⟩
  rintro ⟨u, x, h, hs⟩
  exact (Nat.not_succ_le_self N) (hN _ _ _ _ _ h hs)

#print axioms grid
#print axioms positions
#print axioms distinguish
#print axioms exists_realization
#print axioms sqrt_copies
#print axioms nine
#print axioms Realizes.outside_support
#print axioms selected
#print axioms infinite_offsets
#print axioms Realizes.card_le
#print axioms prefixes_iff
#print axioms all_copies_iff
#print axioms spacing_bound
#print axioms mixed

end PhysicalSupportChecks

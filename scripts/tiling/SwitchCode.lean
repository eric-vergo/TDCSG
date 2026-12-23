/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Tiling
import TDCSG.Tensor.CutDiscrepancyGeometry

/-! # Sharpness, repeated rows and nonlocal pairs -/

open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tiling.SwitchCode
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Walls.SwitchTable TDCSG.Tiling.PatternSynthesis

namespace TDCSG.Tiling.SwitchCodeCheck

variable {m k : ℕ}

/-- Read all bits in order, twice. -/
def parallel (m : ℕ) : Fin m × Bool ≃ Fin (2 * m) :=
  ((Equiv.prodComm (Fin m) Bool).trans (Equiv.prodCongr finTwoEquiv.symm
    (Equiv.refl _))).trans finProdFinEquiv

theorem parallel_row (t : Fin m) (b : Bool) :
    row (parallel m (t, b)) = PatternCapacity.cut m t.val b := by
  rw [PatternCapacity.cut_row]
  congr 1
  apply Fin.ext
  cases b
  · change t.val + m * 0 = t.val + 0
    simp
  · change t.val + m * 1 = t.val + m
    simp

theorem parallel_directed (m : ℕ) : Directed row (parallel m) := by
  intro i t b
  have h (a : Bool) : (parallel m (t, a)).val = t.val + (if a then m else 0) := by
    cases a
    · change t.val + m * 0 = t.val + 0
      simp
    · change t.val + m * 1 = t.val + m
      simp
  have hh (x y : Bool) : (x ≠ y) ↔ ¬ (x = true ↔ y = true) := by decide +revert
  cases b <;> simp only [Fin.ext_iff, h, Bool.false_eq_true, ↓reduceIte, hh, ← Bool.not_eq_true,
    row_true, next] <;> split <;> simp <;> omega

private theorem oriented (t : Fin m) (x y : Fin (2 * m)) (hx : row x t = false)
    (hy : row y t = true) (he : ∀ j, j ≠ t → row x j = row y j) :
    next x = y ∨ next y = x := by
  have h := parallel_directed m
  rcases PatternCapacity.raising_pairs t x y hx hy he with ⟨ha, _⟩ | ⟨_, ha⟩
  · left
    have ha' := row_injective m (ha.trans (parallel_row t false).symm)
    subst x
    apply row_injective m
    funext j
    by_cases hj : j = t
    · rw [hj, after h, hy]; rfl
    · rw [← he j hj, unchanged h _ _ j hj]
  · right
    have ha' := row_injective m (ha.trans (parallel_row t true).symm)
    subst y
    apply row_injective m
    funext j
    by_cases hj : j = t
    · rw [hj, after h, hx]; rfl
    · rw [he j hj, unchanged h _ _ j hj]

theorem parallel_local (t : Fin m) : Local row t := by
  intro x y hn he
  cases h : row x t
  · exact oriented t x y h (by grind) he
  · exact (oriented t y x (by grind) h (fun j hj ↦ (he j hj).symm)).symm

theorem active (hm : 2 ≤ m) : Active (PatternCapacity.column m) := by
  let i : Fin (m / 2) := ⟨0, by omega⟩
  intro t b
  refine ⟨i, PatternCapacity.word m i b, ?_, ?_⟩
  · rw [PatternCapacity.column_word, ite_eq_left rfl]
    intro hz
    have hn := uniform_normalized Bool
    simp [hz] at hn
  · simp [PatternCapacity.word, PatternCapacity.cut, i]

/-- The hypotheses of the bound hold at the claimed integer optimum for
every width from six on. -/
theorem sharp (hm : 6 ≤ m) :
    Directed row (parallel m) ∧ Function.Injective (row (m := m)) ∧
    (∀ t : Fin m, Local row t) ∧
    Supported row (PatternCapacity.column m) ∧ Active (PatternCapacity.column m) ∧
    IsCode (PatternCapacity.column m) ∧
    (∀ t, Recoverable (PatternCapacity.column m) {t}) ∧
    3 ≤ m / 2 ∧ 2 * (m / 2) ≤ m := by
  have hs : Supported row (PatternCapacity.column m) := PatternCapacity.supported _
  have ha := active (m := m) (by omega)
  have hr := PatternCapacity.recoverable (m := m) (by omega)
  exact ⟨parallel_directed _, row_injective _, parallel_local, hs, ha, PatternCapacity.isCode _,
    hr, by omega, card_le (parallel_directed _) (row_injective _) parallel_local hs ha
      (PatternCapacity.isCode _) hr (by omega)⟩

/-- Interchange just the first two switches of the return trip. -/
def changed := (parallel 6).trans (Equiv.swap 6 7)

def table (i : Fin (2 * 6)) := walk changed (fun _ ↦ false) i.val

set_option maxHeartbeats 1000000 in
theorem changed_data : Directed table changed ∧ Function.Injective table ∧
    (∀ t, Local table t) ∧ (∀ i, table 7 ≠ row i) ∧
    (∀ i b, ∃ x, table x = PatternCapacity.word 6 i b) := by
  unfold Walls.SwitchTable.Directed Local Function.Injective
  decide

theorem changed_support : Supported table (PatternCapacity.column 6) := by
  intro i w hw
  unfold PatternCapacity.column at hw
  split at hw
  · next he =>
      rcases he with rfl | rfl <;> exact changed_data.2.2.2.2 _ _
  · contradiction

theorem changed_bound {V : Fin k → Word 6 → ℂ} (hs : Supported table V)
    (hc : IsCode V) (hr : ∀ t, Recoverable V {t}) : k ≤ 3 := by
  by_cases hk : 3 ≤ k
  · have := dimension_le changed_data.1 hs hc hr hk
    omega
  omega

def chord := ((consecutive 3).trans (Equiv.swap 1 2)).trans (Equiv.swap 3 4)

def six (i : Fin (2 * 3)) := walk chord (fun _ ↦ false) i.val

theorem shortcut : Directed six chord ∧ Function.Injective six ∧ ¬Local six 1 := by
  unfold Walls.SwitchTable.Directed Function.Injective Local
  decide

def repeated (i : Fin (2 * 2)) := walk (consecutive 2) (fun _ ↦ false) i.val

theorem repeats : Directed repeated (consecutive 2) ∧ repeated 0 = repeated 2 := by
  unfold Walls.SwitchTable.Directed
  decide

/-- Even allowing all complex phases, the changed menu has optimum three.
Only the upper bound assumes an arbitrary encoder. -/
theorem changed_optimum :
    IsGreatest {k : ℕ | ∃ V : Fin k → Word 6 → ℂ,
      Supported table V ∧ IsCode V ∧ ∀ t, Recoverable V {t}} 3 := by
  refine ⟨⟨PatternCapacity.column 6, changed_support, PatternCapacity.isCode 6,
    PatternCapacity.recoverable (by decide)⟩, ?_⟩
  rintro k ⟨V, hs, hc, hr⟩
  exact changed_bound hs hc hr

theorem shortcut_bound {V : Fin k → Word 3 → ℂ} (hs : Supported six V)
    (hc : IsCode V) (hr : ∀ t, Recoverable V {t}) : k ≤ 2 := by
  by_contra! hk
  have := dimension_le shortcut.1 hs hc hr hk
  omega

theorem repeated_bound {V : Fin k → Word 2 → ℂ} (hs : Supported repeated V)
    (hc : IsCode V) (hr : ∀ t, Recoverable V {t}) : k ≤ 2 := by
  by_contra! hk
  have := walk_dimension_le (consecutive 2) (fun _ ↦ false) hs hc hr hk
  omega

/-- Every affine menu on a single placement obeys the same dimension bound,
even with ties or if no single angle reads all the occupied words. -/
theorem affine_bound (hm : 0 < m) (z : Fin m × Site → ℂ) {V : Fin k → Word m → ℂ}
    (hs : ∀ i w, V i w ≠ 0 → Realizable z w) (hc : IsCode V)
    (hr : ∀ t, Recoverable V {t}) (hk : 3 ≤ k) : 2 * k ≤ m := by
  obtain ⟨e, v, he⟩ := exists_covering_walk hm z
  apply walk_dimension_le e v _ hc hr hk
  intro i w hw
  exact (he w (hs i w hw)).imp fun _ h ↦ h.symm

end TDCSG.Tiling.SwitchCodeCheck

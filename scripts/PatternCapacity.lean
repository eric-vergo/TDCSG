/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Tiling

/-! # Downstream checks of the common table's erasure capacity -/

noncomputable section

open scoped ComplexConjugate
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tiling.PatternCapacity

namespace TDCSG.Tiling.PatternCapacityCheck

theorem small_dimensions : ∀ m : Fin 10, 2 ≤ m.val →
    IsGreatest {k : ℕ | 0 < k ∧ ∃ V : Fin k → (Fin m.val → Bool) → ℂ,
      IsCode V ∧ Supported V ∧ ∀ t, Recoverable V {t}}
      ((![0, 0, 1, 1, 2, 2, 3, 3, 4, 4] : Fin 10 → ℕ) m) := by
  intro m hm
  rw [(by decide : ∀ i : Fin 10,
    (![0, 0, 1, 1, 2, 2, 3, 3, 4, 4] : Fin 10 → ℕ) i = i.val / 2) m]
  exact capacity hm

theorem nine_sites : IsCode (column 9) ∧ Supported (column 9) ∧
    (∀ t, Recoverable (column 9) {t}) ∧ distance (column 9) = 2 :=
  ⟨isCode _, supported _, recoverable (by decide), distance_eq (by decide)⟩

/-- Equality on every physical word in the original four-tap ordering, including
the unused words. The taps were at times 0, 2, 5 and 7. -/
theorem puncture (i : Bool) (w : Fin 4 → Bool) :
    column 4 (if i then 1 else 0) (w ∘ SampleTable.order) = FactorLeak.Puncture.column i w := by
  by_cases hw : ∃ b, FactorLeak.Puncture.column b w ≠ 0
  · obtain ⟨p, rfl⟩ := (SampleTable.encoder_support w).mp hw
    rw [SampleTable.column_eq]
    have hp : ∀ p, SampleTable.row (SampleTable.codeRow p) ∘ SampleTable.order =
        word 4 (if p.1 then 1 else 0) p.2 := by decide
    rw [hp, column_word]
    rcases p with ⟨j, b⟩
    cases i <;> cases j <;> simp [ket]
  push Not at hw
  rw [hw i, column]
  apply ite_eq_right
  have hp : ∀ i : Bool, ∀ w : Fin 4 → Bool,
      (w ∘ SampleTable.order = word 4 (if i then 1 else 0) false ∨
        w ∘ SampleTable.order = word 4 (if i then 1 else 0) true) →
      ∃ p, SampleTable.row (SampleTable.codeRow p) = w := by decide
  intro he
  obtain ⟨j, hj⟩ := (SampleTable.encoder_support w).mpr (hp i w he)
  exact hj (hw j)

/-- Exhaust all ten unordered pairs and all other known losses at length five. -/
theorem five (s : Finset (Fin 5)) :
    Recoverable (column 5) s ↔ s.card ≤ 1 ∨
      s = {2, 3} ∨ s = {2, 4} ∨ s = {3, 4} := by
  rw [recoverable_iff (by decide)]
  exact (by
    unfold Safe
    decide : ∀ s : Finset (Fin 5), Safe s ↔ s.card ≤ 1 ∨
      s = {2, 3} ∨ s = {2, 4} ∨ s = {3, 4}) s

/-- Sites are at integer positions in table order with the ordinary path metric.
Separation one is a connected pair and separation two is a scattered pair. -/
theorem matched :
    ∀ d ∈ ({1, 2} : Finset ℕ), ∃ i j k l : Fin 5,
      Int.natAbs (i.val - (j.val : ℤ)) = d ∧
      Int.natAbs (k.val - (l.val : ℤ)) = d ∧
      Recoverable (column 5) {i, j} ∧ ¬ Recoverable (column 5) {k, l} := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl
  · refine ⟨2, 3, 0, 1, by decide, by decide, (five _).mpr (by decide), ?_⟩
    rw [five]
    decide
  · refine ⟨2, 4, 0, 2, by decide, by decide, (five _).mpr (by decide), ?_⟩
    rw [five]
    decide

/-- Within the first block the diagonal logical entries are identical.
Both constant outcomes have probability one half. -/
theorem block_diagonal (i : Fin (5 / 2)) (b : Bool) :
    unitGram (column 5) {0, 1} (fun _ ↦ b) (fun _ ↦ b) i i = 1 / 2 := by
  let s : Finset (Fin 5) := {0, 1}
  obtain ⟨a, ha⟩ := (by decide : ∀ i b, ∃ a,
    (Distance.split s (word 5 i a)).1 = (fun _ ↦ b)) i b
  simpa only [ha, ite_true] using gram_entry (s := s) (by decide) i i a a

/-- At the same separation the pair crossing the block boundary reveals a bit. -/
theorem cross_diagonal (i : Fin (5 / 2)) :
    unitGram (column 5) {1, 2} (fun _ ↦ false) (fun _ ↦ false) i i =
      if i = 0 then 1 / 2 else 0 := by
  let s : Finset (Fin 5) := {1, 2}
  by_cases hi : i = 0
  · subst i
    have he : (Distance.split s (word 5 0 false)).1 = (fun _ ↦ false) := by decide
    simpa only [he, ite_true] using gram_entry (s := s) (by decide) 0 0 false false
  have hz : branch (column 5) s i (fun _ ↦ false) = 0 := by
    funext r
    apply ite_eq_right
    intro he
    have hf : ∀ j : Fin (5 / 2), j ≠ 0 → ∀ b,
        (Distance.split s (word 5 j b)).1 ≠ (fun _ ↦ false) := by decide
    rcases he with he | he
    · exact hf i hi false (congrArg Prod.fst ((Distance.split s).eq_symm_apply.mp he.symm))
    · exact hf i hi true (congrArg Prod.fst ((Distance.split s).eq_symm_apply.mp he.symm))
  change unitGram (column 5) s (fun _ ↦ false) (fun _ ↦ false) i i = _
  rw [unitGram, hz]
  simp [overlap, hi]

/-- Losing the entire first block preserves both lost histograms but leaks a coherence. -/
theorem block_leak :
    unitGram (column 5) {0, 1} (fun _ ↦ false) (fun _ ↦ true) 0 1 = 1 / 2 := by
  let s : Finset (Fin 5) := {0, 1}
  have he : (Distance.split s (word 5 0 false)).1 = (fun _ ↦ false) := by decide
  have hf : (Distance.split s (word 5 1 false)).1 = (fun _ ↦ true) := by decide
  have hk : (Distance.split s (word 5 0 false)).2 =
      (Distance.split s (word 5 1 false)).2 := by decide
  simpa only [he, hf, hk, ite_true] using gram_entry (s := s) (by decide) 0 1 false false

/-- Use both adjacent classes at two sites. -/
def naive (i : Bool) (w : Fin 2 → Bool) : ℂ :=
  if w 0 ^^ w 1 = i then uniform Bool else 0

private theorem naive_support : Supported naive := by
  exact fun _ w _ ↦ (by decide : ∀ w : Fin 2 → Bool, ∃ t, PatternSynthesis.row t = w) w

private theorem half : conj (uniform Bool) * uniform Bool = 1 / 2 := by
  have hu := uniform_normalized Bool
  norm_num at hu
  linear_combination hu / 2

private theorem sum_four (f : (Fin 2 → Bool) → ℂ) :
    ∑ w, f w = f ![true, true] + f ![true, false] +
      (f ![false, true] + f ![false, false]) := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rfl

theorem naive_isometry : IsCode naive := by
  intro i j
  rw [overlap, sum_four]
  cases i <;> cases j <;> simp [naive, half] <;> ring

theorem naive_diagonal (t : Fin 2) (w : Fin 2 → Bool) : Scalar (cylinder naive {t} w) := by
  refine ⟨1 / 2, fun i j ↦ ?_⟩
  rw [cylinder, sum_four]
  fin_cases t <;> cases i <;> cases j <;> cases h : w 0 <;> cases g : w 1 <;>
    simp [naive, half, h, g]

theorem naive_raising :
    unitGram naive {0} (fun _ ↦ false) (fun _ ↦ true) false true = 1 / 2 := by
  rw [naive_support.raising (by decide)]
  simp [naive, cut, half]

theorem naive_fails : ¬ Recoverable naive {0} := by
  intro h
  obtain ⟨_, he⟩ := detects_iff.mp h.detects (fun _ ↦ false) (fun _ ↦ true)
  have hx := he false true
  rw [naive_raising] at hx
  norm_num at hx

end TDCSG.Tiling.PatternCapacityCheck

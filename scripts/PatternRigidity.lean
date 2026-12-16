/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Tiling

/-! # Equality, leakage in two logical bases and odd-length controls -/

noncomputable section

open scoped ComplexConjugate Matrix
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tiling.PatternRigidity
open TDCSG.Tiling.PatternCapacity (Supported amplitudes cut column)

namespace TDCSG.Tiling.PatternRigidityCheck

theorem span_six : Submodule.span ℂ (Set.range (amplitudes (column 6))) = ⊤ :=
  (PatternCapacity.supported 6).span_all (PatternCapacity.isCode _)
    (fun t ↦ (PatternCapacity.recoverable (by decide) t).detects)

/-- Include both parities, every phase choice and every unitary, off support too. -/
theorem six (p : Fin 2) (z : Fin (6 / 2) → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (U : Matrix (Fin (6 / 2)) (Fin (6 / 2)) ℂ) (hU : Uᴴ * U = 1) (s : Finset (Fin 6)) :
    Recoverable (mix (cat p z) U) s ↔ s.card ≤ 1 := by
  obtain ⟨hc, hs, hr⟩ := (normal_form (m := 6) (by decide) (by decide)).mpr
    ⟨p, z, U, hz, hU, rfl⟩
  exact recoverable_iff (by decide) (by decide) hc hs hr s

/-- Every four-site pair, including the wrapped pair at odd parity. -/
theorem wrapped (z : Fin (4 / 2) → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (s : Finset (Fin 4)) (hs : s.card = 2) :
    (∃ i j, i ≠ j ∧ ∃ e f, unitGram (cat 1 z) s e f i j ≠ 0) ↔
      s = {1, 2} ∨ s = {0, 3} := by
  rw [coherence_iff (by decide) (by decide) (Finset.card_pos.mp (by omega)) hz]
  exact (by
    unfold Missing
    decide : ∀ t : Finset (Fin 4), t.card = 2 → (Missing 1 t ↔
      t = {1, 2} ∨ t = {0, 3})) s hs

/-- A single loss can reveal both populations and coherences. -/
theorem both (z : Fin (6 / 2) → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    let s : Finset (Fin 6) := {0, 1, 2}
    (¬ ∀ e i j, unitGram (cat 0 z) s e e i i = unitGram (cat 0 z) s e e j j) ∧
      ∃ i j, i ≠ j ∧ ∃ e f, unitGram (cat 0 z) s e f i j ≠ 0 := by
  dsimp only
  rw [populations_iff (by decide) (by decide) (by decide) hz,
    coherence_iff (by decide) (by decide) (by decide) hz]
  unfold OneBand Missing
  decide

def rotation : Matrix (Fin 2) (Fin 2) ℂ := !![3/5, 4/5; -4/5, 3/5]

theorem unitary : rotationᴴ * rotation = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rotation, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Complex.star_def,
      map_ofNat]

theorem original :
    Matrix.of (unitGram (cat (m := 4) 0 (fun _ ↦ 1)) {0, 1} (fun _ ↦ false) (fun _ ↦ true)) =
      !![0, 1/2; 1/2, 0] := by
  let s : Finset (Fin 4) := {0, 1}
  have h₁ : ∀ i, lost 0 s i (decide (i ≠ 0)) = fun _ ↦ false := by decide
  have h₂ : ∀ j, lost 0 s j (decide (j = 0)) = fun _ ↦ true := by decide
  have h₃ : ∀ i j, kept 0 s i (decide (i ≠ 0)) = kept 0 s j (decide (j = 0)) ↔ i ≠ j :=
    by decide
  have ha (b : Bool) : coeff 1 b = uniform Bool := by simp [coeff]
  have half : conj (uniform Bool) * uniform Bool = 1 / 2 :=
    coeff_half (c := 1) norm_one false
  apply Matrix.ext
  intro i j
  have h := gram_entry (z := fun _ ↦ 1) (p := 0) (s := s) (by decide)
    i j (decide (i ≠ 0)) (decide (j = 0))
  simp only [h₁, h₂, h₃, ha, half] at h
  refine h.trans ?_
  fin_cases i <;> fin_cases j <;> simp

/-- The same erased matrix unit can distinguish basis states after a rotation. -/
theorem rotated :
    Matrix.of (unitGram (mix (cat (m := 4) 0 (fun _ ↦ 1)) rotation) {0, 1}
      (fun _ ↦ false) (fun _ ↦ true)) = !![-12/25, -7/50; -7/50, 12/25] := by
  rw [gram_mix, original]
  change rotationᴴ * (!![0, 1/2; 1/2, 0] : Matrix (Fin 2) (Fin 2) ℂ) * rotation =
    !![-12/25, -7/50; -7/50, 12/25]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rotation, Matrix.mul_apply, Fin.sum_univ_two, Complex.star_def, map_ofNat]

/-- At odd length, opposite signs can cancel the two transitions across
a pair of adjacent occupied classes. -/
def odd (i : Bool) (w : Fin 5 → Bool) : ℂ :=
  if i then
    if w = cut 5 3 false ∨ w = cut 5 3 true then uniform Bool else 0
  else if w = cut 5 0 false ∨ w = cut 5 0 true ∨ w = cut 5 1 false then 1/2
  else if w = cut 5 1 true then -1/2 else 0

private def words : Fin 6 → Fin 5 → Bool :=
  ![cut 5 0 false, cut 5 0 true, cut 5 1 false, cut 5 1 true, cut 5 3 false, cut 5 3 true]

private theorem mem_words (i : Bool) (w : Fin 5 → Bool) (h : odd i w ≠ 0) :
    ∃ j, words j = w := by
  have h' : ∀ w : Fin 5 → Bool, (w = cut 5 3 false ∨ w = cut 5 3 true ∨ w = cut 5 0 false ∨
      w = cut 5 0 true ∨ w = cut 5 1 false ∨ w = cut 5 1 true) → ∃ j, words j = w := by decide
  apply h'
  by_contra! hn
  simp [odd, hn] at h

theorem odd_supported : Supported odd := by
  intro i w h
  obtain ⟨j, rfl⟩ := mem_words i w h
  exact (by decide : ∀ j, ∃ t, PatternSynthesis.row t = words j) j

private theorem cut_eq (a b : ℕ) (x y : Bool) (ha : a < 5) (hb : b < 5) :
    cut 5 a x = cut 5 b y ↔ a = b ∧ x = y :=
  (by decide : ∀ i j : Fin 5, ∀ u v : Bool,
    cut 5 i.val u = cut 5 j.val v ↔ i.val = j.val ∧ u = v) ⟨a, ha⟩ ⟨b, hb⟩ x y

private theorem weighted (i j : Bool) (f : (Fin 5 → Bool) → ℂ) :
    (∑ w, f w * (conj (odd i w) * odd j w)) =
    if i = j then
      if i then (f (cut 5 3 false) + f (cut 5 3 true)) / 2 else
        (f (cut 5 0 false) + f (cut 5 0 true) + f (cut 5 1 false) + f (cut 5 1 true)) / 4
    else 0 := by
  have hi : Function.Injective words := by
    unfold Function.Injective
    decide
  have half : conj (uniform Bool) * uniform Bool = 1 / 2 :=
    coeff_half (c := 1) norm_one false
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image words)),
    Finset.sum_image hi.injOn]
  · cases i <;> cases j <;>
      simp (disch := decide) [Fin.sum_univ_succ, words, odd, cut_eq, half, map_ofNat] <;> ring
  · intro w _ hw
    have hz : odd j w = 0 := by
      by_contra h
      obtain ⟨a, ha⟩ := mem_words j w h
      exact hw (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
    simp [hz]

theorem odd_isCode : IsCode odd := by
  intro i j
  have e := weighted i j (fun _ ↦ 1)
  cases i <;> cases j <;> norm_num [overlap] at e ⊢ <;> exact e

private theorem raising_zero (t : Fin 5) (i j : Bool) :
    unitGram odd {t} (fun _ ↦ false) (fun _ ↦ true) i j = 0 := by
  rw [odd_supported.raising (by decide)]
  fin_cases t <;> cases i <;> cases j <;>
    simp (disch := decide) [odd, cut_eq, PatternCapacity.cut_end, map_ofNat]
  norm_num

private theorem equal_diagonal (t : Fin 5) (b : Bool) :
    Scalar (unitGram odd {t} (fun _ ↦ b) (fun _ ↦ b)) := by
  change Scalar (unitGram odd {t}
    ((Distance.split {t} (fun _ ↦ b)).1) ((Distance.split {t} (fun _ ↦ b)).1))
  rw [← cylinder_eq]
  refine ⟨1 / 2, fun i j ↦ ?_⟩
  let f := fun w : Fin 5 → Bool ↦ if w t = b then (1 : ℂ) else 0
  have eq := weighted i j f
  have h (n : ℕ) : f (cut 5 n false) + f (cut 5 n true) = 1 := by
    cases b <;> by_cases ht : t.val < n <;> simp [f, cut, ht]
  rw [h, h, add_assoc (1 : ℂ), h] at eq
  cases i <;> cases j <;> norm_num [cylinder, f, ite_mul] at eq ⊢ <;> exact eq

theorem odd_recoverable (t : Fin 5) : Recoverable odd {t} := by
  apply odd_isCode.recoverable_iff.mpr
  apply detects_iff.mpr
  intro e f
  have const (g : ({t} : Finset (Fin 5)) → Bool) : ∃ a, g = fun _ ↦ a :=
    ⟨g ⟨t, by simp⟩, funext fun x ↦ congrArg g (Subtype.ext (Finset.mem_singleton.mp x.property))⟩
  obtain ⟨a, rfl⟩ := const e
  obtain ⟨b, rfl⟩ := const f
  cases a <;> cases b
  · exact equal_diagonal _ _
  · exact ⟨0, fun i j ↦ by simp [raising_zero]⟩
  · refine ⟨0, fun i j ↦ ?_⟩
    have h := congrArg (conj : ℂ → ℂ) (raising_zero t j i)
    simpa [unitGram, overlap, map_sum, mul_comm] using h
  · exact equal_diagonal _ _

/-- Three occupied classes, including neighbors, at the optimal dimension. -/
theorem odd_slack : IsCode odd ∧ Supported odd ∧ (∀ t, Recoverable odd {t}) ∧
    amplitudes odd 0 ≠ 0 ∧ amplitudes odd 1 ≠ 0 ∧ amplitudes odd 3 ≠ 0 := by
  have h : uniform Bool ≠ 0 := by
    intro e
    have hu := uniform_normalized Bool
    simp [e] at hu
  refine ⟨odd_isCode, odd_supported, odd_recoverable, ?_, ?_, ?_⟩
  · intro e
    have he := congrFun e false
    norm_num [amplitudes, odd] at he
  · intro e
    have he := congrFun e false
    norm_num [amplitudes, odd] at he
  · intro e
    have he := congrFun e true
    simp [amplitudes, odd, h] at he

#print axioms Supported.span_all
#print axioms parity
#print axioms normal_form
#print axioms gram_mix
#print axioms gram_entry
#print axioms coherence_iff
#print axioms populations_iff
#print axioms recoverable_iff
#print axioms installed_rigidity
#print axioms span_six
#print axioms six
#print axioms wrapped
#print axioms both
#print axioms unitary
#print axioms original
#print axioms rotated
#print axioms odd_slack

end TDCSG.Tiling.PatternRigidityCheck

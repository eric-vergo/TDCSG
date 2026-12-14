/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.CodePatch
public import TDCSG.Physics.RecordRadius
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The erasure channel of a finite occupation table

A row specifies actual occupation bits on a finite hardware set. The loss location
splits these bits into two strings. When the retained strings identify the rows,
one can work in the occupied retained basis, with one basis vector per row.
Grouping normalized row slices coherently aligns their erased-pattern labels.
-/

@[expose] public noncomputable section

open scoped ComplexConjugate

namespace TDCSG.Physics.ZoomDecoder

open Code

variable {S X I : Type*} [Fintype X]

/-- The bit string on the erased sites. -/
abbrev Lost (U : Finset S) := (s : {s // s ∈ U}) → Bool

/-- The bit string on the retained sites. -/
abbrev Kept (U : Finset S) := (s : {s // s ∉ U}) → Bool

/-- Restrict a full occupation word to the erased sites. -/
def lost (U : Finset S) (w : S → Bool) : Lost U := fun s ↦ w s

/-- Restrict a full occupation word to the retained sites. -/
def kept (U : Finset S) (w : S → Bool) : Kept U := fun s ↦ w s

/-- Splitting a word at its known erased set is a computational basis permutation. -/
def split [DecidableEq S] (U : Finset S) : (S → Bool) ≃ Lost U × Kept U where
  toFun w := (lost U w, kept U w)
  invFun p s := if h : s ∈ U then p.1 ⟨s, h⟩ else p.2 ⟨s, h⟩
  left_inv w := by
    funext s
    by_cases hs : s ∈ U <;> simp [hs, lost, kept]
  right_inv p := by
    apply Prod.ext <;> funext s
    · simp [lost, s.property]
    · simp [kept, s.property]

/-- A coherent encoding uses disjoint sets of rows for its letters, with one
normalized amplitude function on each set. -/
structure Preparation (X I : Type*) [Fintype X] [DecidableEq I] where
  letter : X → I
  amplitude : X → ℂ
  normalized : ∀ i, ∑ x, (if letter x = i then Complex.normSq (amplitude x) else 0) = 1

namespace Preparation

variable [DecidableEq I] (P : Preparation X I) (word : X → S → Bool) (U : Finset S)

/-- Encode into the full hardware, before choosing a loss location. -/
def encode (v : I → ℂ) (w : S → Bool) : ℂ := by
  classical
  exact ∑ x, if word x = w then P.amplitude x * v (P.letter x) else 0

/-- The erased computational-basis branch, written in occupied retained row coordinates. -/
def branch (e : Lost U) (v : I → ℂ) (x : X) : ℂ := by
  classical
  exact if lost U (word x) = e then P.amplitude x * v (P.letter x) else 0

/-- The split state evaluated at an occupied retained word. -/
theorem encode_split [DecidableEq S] (hinj : Function.Injective (kept U ∘ word))
    (e : Lost U) (v : I → ℂ) (x : X) :
    P.encode word v ((split U).symm (e, kept U (word x))) = P.branch word U e v x := by
  classical
  unfold encode branch
  rw [Finset.sum_eq_single x]
  · apply ite_congr _ (fun _ ↦ rfl) (fun _ ↦ rfl)
    apply propext
    refine (Equiv.eq_symm_apply (split U)).trans ?_
    change (lost U (word x), kept U (word x)) = (_, _) ↔ _
    simp
  · intro y _ hy
    refine ite_eq_right fun h ↦ hy (hinj ?_)
    exact congrArg Prod.snd ((Equiv.eq_symm_apply (split U)).mp h)
  · simp

/-- Nothing is supported on a retained string absent from the finite source. -/
theorem encode_split_off_support [DecidableEq S] (e : Lost U) (v : I → ℂ) {r : Kept U}
    (hr : r ∉ Set.range (kept U ∘ word)) :
    P.encode word v ((split U).symm (e, r)) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro x _
  refine ite_eq_right fun h ↦ hr ⟨x, ?_⟩
  have he : split U (word x) = (e, r) := (Equiv.eq_symm_apply _).mp h
  exact congrArg Prod.snd he

/-- The reduced matrix in occupied retained row coordinates, on arbitrary outer products. -/
theorem erasure_entries [DecidableEq S] (hinj : Function.Injective (kept U ∘ word))
    (v z : I → ℂ) (x y : X) :
    Patch.Correctable.erase
        (fun e r ↦ P.encode word v ((split U).symm (e, r)))
        (fun e r ↦ P.encode word z ((split U).symm (e, r)))
        (kept U (word x)) (kept U (word y)) =
      ∑ e : Lost U, P.branch word U e v x * conj (P.branch word U e z y) := by
  simp only [Patch.Correctable.erase, P.encode_split word U hinj]

/-- The slice of one encoded letter in an erased branch. -/
def slice (i : I) (e : Lost U) (x : X) : ℂ := by
  classical
  exact if P.letter x = i ∧ lost U (word x) = e then P.amplitude x else 0

/-- The probability of a particular lost word for a particular letter. -/
def histogram (i : I) (e : Lost U) : ℝ :=
  ∑ x, Complex.normSq (P.slice word U i e x)

/-- The normalized retained vector for a nonempty slice. Zero-weight slices are zero. -/
def group (i : I) (e : Lost U) (x : X) : ℂ :=
  P.slice word U i e x / ↑(Real.sqrt (P.histogram word U i e))

/-- Lost-word multipliers of the decoded logical matrix. -/
def gram [DecidableEq S] (i j : I) : ℝ :=
  ∑ e : Lost U, Real.sqrt (P.histogram word U i e) * Real.sqrt (P.histogram word U j e)

/-- Every erased probability is nonnegative. -/
theorem histogram_nonneg (i : I) (e : Lost U) : 0 ≤ P.histogram word U i e :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

/-- Erased probabilities sum to one, including when no site is lost. -/
theorem sum_histogram [DecidableEq S] (i : I) :
    ∑ e : Lost U, P.histogram word U i e = 1 := by
  classical
  unfold histogram
  rw [Finset.sum_comm, ← P.normalized i]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (lost U (word x))]
  · by_cases h : P.letter x = i <;> simp [slice, h]
  · intro e _ he
    simp [slice, Ne.symm he]
  · simp

/-- Distinct slice labels have disjoint retained support. -/
theorem overlap_slice (i j : I) (e d : Lost U) :
    overlap (P.slice word U i e) (P.slice word U j d) =
      if i = j ∧ e = d then ↑(P.histogram word U i e) else 0 := by
  classical
  by_cases h : i = j ∧ e = d
  · rcases h with ⟨rfl, rfl⟩
    simp only [true_and, ↓reduceIte, overlap, histogram, Complex.ofReal_sum,
      Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : P.letter x = i ∧ lost U (word x) = e
    · have hy : ¬(P.letter x = j ∧ lost U (word x) = d) :=
        fun hy ↦ h ⟨hx.1.symm.trans hy.1, hx.2.symm.trans hy.2⟩
      simp [slice, hy]
    · simp [slice, hx]

/-- Project an erased branch onto a grouped output. The decoder never measures
the retained row or the logical letter. -/
theorem group_branch (v : I → ℂ) (i : I) (e d : Lost U) :
    overlap (P.group word U i d) (P.branch word U e v) =
      if d = e then ↑(Real.sqrt (P.histogram word U i e)) * v i else 0 := by
  classical
  have h (x : X) :
      conj (P.slice word U i d x) * P.branch word U e v x =
        conj (P.slice word U i d x) * P.slice word U i e x * v i := by
    by_cases hx : P.letter x = i <;>
      by_cases he : lost U (word x) = e <;> simp [slice, branch, hx, he, mul_assoc]
  unfold overlap group
  simp only [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, h, ← Finset.sum_div,
    ← Finset.sum_mul]
  rw [← overlap, overlap_slice]
  simp only [true_and]
  split_ifs with hd
  · subst d
    let p := P.histogram word U i e
    change (p : ℂ) * v i / ↑(Real.sqrt p) = ↑(Real.sqrt p) * v i
    have hp := P.histogram_nonneg word U i e
    by_cases hz : Real.sqrt p = 0
    · simp [hz]
    · have hc : (↑(Real.sqrt p) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
      have hs : (↑(Real.sqrt p) : ℂ) ^ 2 = p := by exact_mod_cast Real.sq_sqrt hp
      rw [← hs]
      field_simp
  · simp

/-- The decoded outer-product entry is exactly the Gram multiplier of the
two square-root histograms. -/
theorem decoded_entries [DecidableEq S] (v z : I → ℂ) (i j : I) :
    (∑ e : Lost U, ∑ d : Lost U,
      overlap (P.group word U i d) (P.branch word U e v) *
        conj (overlap (P.group word U j d) (P.branch word U e z))) =
      (P.gram word U i j : ℂ) * v i * conj (z j) := by
  classical
  unfold gram
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_eq_single e]
  · simp only [group_branch, ↓reduceIte, map_mul, Complex.conj_ofReal]
    ring
  · intro d _ hd
    simp [group_branch, hd]
  · simp

/-- Grouping uses an orthonormal family indexed by the positive-probability slices. -/
theorem overlap_group (i j : I) (e d : Lost U)
    (hi : 0 < P.histogram word U i e) (hj : 0 < P.histogram word U j d) :
    overlap (P.group word U i e) (P.group word U j d) =
      if i = j ∧ e = d then 1 else 0 := by
  classical
  unfold overlap group
  simp only [map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← Finset.sum_div]
  rw [← overlap, overlap_slice]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt hi.le]
    exact div_self (Complex.ofReal_ne_zero.mpr hi.ne')
  · exact zero_div _

end Preparation

end TDCSG.Physics.ZoomDecoder

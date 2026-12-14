/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MatchingCodeOrdinary

/-!
# Partial overlaps of collective alphabets

Complete every common output color to a permutation between the two input triples.
The only color possibly invisible to the comparison occurs at both erased positions.
-/

@[expose] public section

noncomputable section

namespace TDCSG.MatchingCode

variable {α : Type*}

private theorem align (e f : Color ↪ α) :
    ∃ s : Row, ∀ i j, e i = f j → read s i = j := by
  let S := {u : Color × Color // e u.1 = f u.2}
  have hi : Function.Injective (fun u : S ↦ u.1.1) := by
    intro x y h
    exact Subtype.ext (Prod.ext h (f.injective
      (x.2.symm.trans ((congrArg e h).trans y.2))))
  have hj : Function.Injective (fun u : S ↦ u.1.2) := by
    intro x y h
    exact Subtype.ext (Prod.ext (e.injective
      (x.2.trans ((congrArg f h).trans y.2.symm))) h)
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair _ _ hi hj
  obtain ⟨s, hs⟩ := exists_row π
  exact ⟨s, fun i j h ↦ (hs i).trans (hπ ⟨(i, j), h⟩)⟩

private def renameRow (s r : Row) : Row := (s.1 != r.1, read s r.2)

private def rename (s : Row) (x : Sheet) : Sheet := (renameRow s x.1, renameRow s x.2)

private theorem rename_word (s : Row) (x : Sheet) (p : Slot) :
    word (rename s x) p = read s (word x p) := by
  have h : ∀ s r i, read (renameRow s r) i = read s (read r i) := by decide +kernel
  unfold word
  split <;> exact h _ _ _

private theorem rename_amp (s : Row) (b : Bool) (x : Sheet) :
    amp b (rename s x) = amp b x := by
  have he : ∀ s x, odd (rename s x) = odd x ∧ index (rename s x) = index x := by
    decide +kernel
  rw [amp, amp, (he s x).1, (he s x).2]

private theorem rename_bijective (s : Row) : Function.Bijective (rename s) := by
  apply Finite.injective_iff_bijective.mp
  intro x y h
  apply word_injective
  funext p
  apply (read_bijective s).1
  rw [← rename_word, ← rename_word, h]

private theorem visible (p q : Slot) (h : p ≠ q) (x : Sheet) (a : Color) :
    (∃ r, r ≠ p ∧ r ≠ q ∧ word x r = a) ↔ a ≠ word x p ∨ a ≠ word x q := by
  obtain ⟨i, hi⟩ := (read_bijective x.1).2 a
  obtain ⟨j, hj⟩ := (read_bijective x.2).2 a
  have pair : ∀ r : Slot, word x r = a ↔ r = (false, i) ∨ r = (true, j) := by
    rintro ⟨d, k⟩
    cases d
    · simp [word, ← hi, (read_bijective x.1).1.eq_iff]
    · simp [word, ← hj, (read_bijective x.2).1.eq_iff]
  simp only [ne_eq, eq_comm (a := a), pair]
  constructor
  · rintro ⟨r, hp, hq, hr⟩
    by_contra! h'
    rcases h' with ⟨hp', hq'⟩
    rcases hr with rfl | rfl <;> rcases hp' with h₁ | h₁ <;>
      rcases hq' with h₂ | h₂ <;> grind
  · intro hh
    by_cases hp : (false, i) ≠ p ∧ (false, i) ≠ q
    · exact ⟨_, hp.1, hp.2, Or.inl rfl⟩
    exact ⟨(true, j), by grind, by grind, Or.inr rfl⟩

/-- Two lost positions, arbitrary joint matrix on them, and arbitrary common
renamings on each side of the survivor overlap. -/
theorem twoSiteKL (α : Type*) : TwoSiteKL α := by
  classical
  intro p q h e f W
  obtain ⟨s, hs⟩ := align e f
  let good (a b : Color) := ∀ c, c ≠ a ∨ c ≠ b → e c = f (read s c)
  let W' (a b c d : Color) := if good a b then W a b (read s c) (read s d) else 0
  have hk (x y : Sheet) : kernel p q e f W x (rename s y) =
      kernel p q (.refl Color) (.refl _) W' x y := by
    have he : (∀ r, r ≠ p → r ≠ q → e (word x r) = f (read s (word y r))) ↔
        (∀ r, r ≠ p → r ≠ q → word x r = word y r) ∧ good (word x p) (word x q) := by
      constructor
      · intro hm
        have he' (r) (hp : r ≠ p) (hq : r ≠ q) :=
          (read_bijective s).1 (hs _ _ (hm r hp hq))
        refine ⟨he', fun c hc ↦ ?_⟩
        obtain ⟨r, hp, hq, rfl⟩ := (visible p q h x c).mpr hc
        rw [hm r hp hq, he' r hp hq]
      · rintro ⟨h₁, h₂⟩ r hp hq
        rw [← h₁ r hp hq]
        exact h₂ _ ((visible p q h x _).mp ⟨r, hp, hq, rfl⟩)
    simp only [kernel, rename_word, he, Function.Embedding.refl_apply, ite_and, W']
  obtain ⟨a, ha⟩ := ordinary p q W'
  refine ⟨a, fun b c ↦ ?_⟩
  rw [← ha b c]
  unfold entry
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  symm
  refine Fintype.sum_equiv (Equiv.ofBijective _ (rename_bijective s)) _ _ fun y ↦ ?_
  simp only [Equiv.ofBijective_apply, rename_amp, hk]

end TDCSG.MatchingCode

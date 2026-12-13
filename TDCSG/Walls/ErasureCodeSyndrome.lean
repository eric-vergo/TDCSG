/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.ErasureCode

/-!
# Syndrome factorization for the binary erasure code

If a survivor string contains both symbols, it identifies the unordered image of
the symbol pair. The parity of the normalized string then determines the order.
With known pair translates that are equal or disjoint, a single surviving symbol
suffices to identify the unordered pair.
-/

@[expose] public section

open Set

namespace TDCSG.Five

private theorem erasureRead_mem {m : ℕ} (s : ℂ × ℂ) (x : Fin m → Bool) (j : Fin m) :
    erasureRead s x j ∈ ({s.1, s.2} : Set ℂ) := by
  cases h : x j <;> simp [erasureRead, h]

private theorem erasureRead_injective {m : ℕ} {s : ℂ × ℂ} (hs : s.1 ≠ s.2) :
    Function.Injective (@erasureRead m s) := by
  intro x y h
  funext j
  have hj := congrFun h j
  cases hx : x j <;> cases hy : y j <;> simp_all [erasureRead]

private theorem erasureRead_swap {m : ℕ} (s : ℂ × ℂ) (x : Fin m → Bool) :
    erasureRead (s.2, s.1) x = erasureRead s (binaryComplement x) := by
  funext j
  cases h : x j <;> simp [erasureRead, binaryComplement, h]

private theorem erasurePair_eq_or_swap {s t : ℂ × ℂ} (hs : s.1 ≠ s.2)
    (hsub : ({s.1, s.2} : Set ℂ) ⊆ {t.1, t.2}) : s = t ∨ s = (t.2, t.1) := by
  have h₁ : s.1 = t.1 ∨ s.1 = t.2 := by simpa using hsub (by simp)
  have h₂ : s.2 = t.1 ∨ s.2 = t.2 := by simpa using hsub (by simp)
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact (hs (h₁.trans h₂.symm)).elim
  · exact Or.inl (Prod.ext h₁ h₂)
  · exact Or.inr (Prod.ext h₁ h₂)
  · exact (hs (h₁.trans h₂.symm)).elim

/-- Two normalized survivor strings with a common two-symbol set determine the orientation
of that set and the logical tail by parity. -/
theorem erasureRead_normalized_eq_iff_of_subset {n : ℕ} (hn : Even (n + 2))
    (i : Fin (n + 2)) {s t : ℂ × ℂ} (hs : s.1 ≠ s.2) (ht : t.1 ≠ t.2)
    (hsub : ({s.1, s.2} : Set ℂ) ⊆ {t.1, t.2}) (x y : Fin n → Bool) :
    erasureRead s (erasureNormalizedWord i x) = erasureRead t (erasureNormalizedWord i y) ↔
      x = y ∧ s = t := by
  refine ⟨fun he ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  rcases erasurePair_eq_or_swap hs hsub with rfl | hswap
  · exact ⟨erasureNormalizedWord_injective hn i (erasureRead_injective ht he), rfl⟩
  · rw [hswap, erasureRead_swap] at he
    have hc := binaryWeight_add_complement (erasureNormalizedWord i x)
    rw [erasureRead_injective ht he] at hc
    obtain ⟨a, ha⟩ := binaryWeight_erasureNormalizedWord_even hn i x
    obtain ⟨b, hb⟩ := binaryWeight_erasureNormalizedWord_even hn i y
    obtain ⟨c, hc'⟩ := hn
    omega

/-- On a nonconstant complement pair, surviving tuples agree exactly when their
logical tails and ordered syndromes agree. -/
theorem erasureRead_normalized_eq_iff {n : ℕ} (hn : Even (n + 2)) (i : Fin (n + 2))
    {s t : ℂ × ℂ} (hs : s.1 ≠ s.2) (ht : t.1 ≠ t.2) (x y : ErasureLogical n) :
    erasureRead s (erasureNormalizedWord i x.1) = erasureRead t (erasureNormalizedWord i y.1) ↔
      x = y ∧ s = t := by
  refine ⟨fun he ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h₁ : s.1 ∈ ({t.1, t.2} : Set ℂ) := by
    obtain ⟨j, hj⟩ := erasureNormalizedWord_has_both hn i x false
    have he' := congrFun he j
    rw [show erasureRead s (erasureNormalizedWord i x.1) j = s.1 by simp [erasureRead, hj]] at he'
    rw [he']
    exact erasureRead_mem t _ j
  have h₂ : s.2 ∈ ({t.1, t.2} : Set ℂ) := by
    obtain ⟨j, hj⟩ := erasureNormalizedWord_has_both hn i x true
    have he' := congrFun he j
    rw [show erasureRead s (erasureNormalizedWord i x.1) j = s.2 by simp [erasureRead, hj]] at he'
    rw [he']
    exact erasureRead_mem t _ j
  have hsub : ({s.1, s.2} : Set ℂ) ⊆ {t.1, t.2} := by
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact h₁
    · exact h₂
  obtain ⟨hxy, hst⟩ := (erasureRead_normalized_eq_iff_of_subset hn i hs ht hsub x.1 y.1).mp he
  exact ⟨Subtype.ext hxy, hst⟩

/-- A block of two physical symbols supports the normalized survivor decoding even for the
constant word, because a surviving symbol identifies the unordered block. -/
theorem erasureRead_normalized_eq_iff_of_block {n : ℕ} (hn : Even (n + 2))
    (i : Fin (n + 2)) {s t : ℂ × ℂ} (hs : s.1 ≠ s.2) (ht : t.1 ≠ t.2)
    (hblock : ({s.1, s.2} : Set ℂ) = {t.1, t.2} ∨ Disjoint ({s.1, s.2} : Set ℂ) {t.1, t.2})
    (x y : Fin n → Bool) :
    erasureRead s (erasureNormalizedWord i x) = erasureRead t (erasureNormalizedWord i y) ↔
      x = y ∧ s = t := by
  refine ⟨fun he ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  rcases hblock with h | h
  · exact (erasureRead_normalized_eq_iff_of_subset hn i hs ht h.le x y).mp he
  · have hm := erasureRead_mem s (erasureNormalizedWord i x) 0
    rw [he] at hm
    exact (disjoint_left.mp h hm (erasureRead_mem t (erasureNormalizedWord i y) 0)).elim

/-- Arbitrary collective permutations are correctable for any injective list of nonconstant
complement pairs. -/
theorem erasureComplementAmplitude_conditionalKL {n K : ℕ} (hn : Even (n + 2))
    {A B : ℂ} (hAB : A ≠ B) {index : Fin K → ErasureLogical n}
    (hi : Function.Injective index) :
    ErasureConditionalKL A B (erasureComplementAmplitude fun k ↦ (index k).1) := by
  classical
  intro i b b' g h
  let s := erasureSyndrome A B g b
  let t := erasureSyndrome A B h b'
  refine ⟨if s = t then (2 : ℂ)⁻¹ else 0, fun k l ↦ ?_⟩
  rw [erasureOverlap_complementAmplitude]
  simp only [erasureRead_normalized_eq_iff hn i (erasureSyndrome_distinct hAB g b)
      (erasureSyndrome_distinct hAB h b') (index k) (index l)]
  by_cases hkl : k = l
  · subst l
    simp [s, t]
  · simp [hi.ne hkl, hkl]

/-- Encode all nonconstant complement pairs, indexed by a finite type of size `2 ^ n - 1`. -/
noncomputable def erasureComplementCode (n : ℕ) : Fin (2 ^ n - 1) → (Fin (n + 2) → Bool) → ℂ :=
  erasureComplementAmplitude fun k ↦ ((Fintype.equivFinOfCardEq (card_erasureLogical n)).symm k).1

theorem erasureComplementCode_correct {n : ℕ} (hn : Even (n + 2)) {A B : ℂ} (hAB : A ≠ B) :
    ErasureIsometry (erasureComplementCode n) ∧
      ErasureConditionalKL A B (erasureComplementCode n) := by
  let e := (Fintype.equivFinOfCardEq (card_erasureLogical n)).symm
  exact ⟨erasureComplementAmplitude_isometry (Subtype.val_injective.comp e.injective),
    erasureComplementAmplitude_conditionalKL hn hAB e.injective⟩

theorem erasureSyndrome_pair (A B : ℂ) (g : Equiv.Perm ℂ) (b : Bool) :
    ({(erasureSyndrome A B g b).1, (erasureSyndrome A B g b).2} : Set ℂ) =
      g '' ({A, B} : Set ℂ) := by
  cases b <;> simp [erasureSyndrome, image_insert_eq, pair_comm]

/-- When the physical pair is a block for the disk action, the constant complement pair can
be used along with the nonconstant pairs. -/
theorem erasureComplementAmplitude_kl_of_not_erasureSingleton {n K : ℕ} (hn : Even (n + 2))
    {r : ℝ} {A B : ℂ} (hAB : A ≠ B) (hblock : ¬ ErasureSingleton r A B)
    {tail : Fin K → Fin n → Bool} (hi : Function.Injective tail) :
    ErasureKL r A B (erasureComplementAmplitude tail) := by
  classical
  intro i b b' g h
  let s := erasureSyndrome A B g.val b
  let t := erasureSyndrome A B h.val b'
  have hb : ({s.1, s.2} : Set ℂ) = {t.1, t.2} ∨ Disjoint ({s.1, s.2} : Set ℂ) {t.1, t.2} := by
    simpa only [s, t, erasureSyndrome_pair] using (not_erasureSingleton_iff hAB).mp hblock g h
  refine ⟨if s = t then (2 : ℂ)⁻¹ else 0, fun k l ↦ ?_⟩
  rw [erasureOverlap_complementAmplitude]
  simp only [erasureRead_normalized_eq_iff_of_block hn i (erasureSyndrome_distinct hAB g.val b)
      (erasureSyndrome_distinct hAB h.val b') hb (tail k) (tail l)]
  by_cases hkl : k = l
  · subst l
    simp [s, t]
  · simp [hi.ne hkl, hkl]

/-- Index all free tails, including the one for the constant complement pair. -/
noncomputable def erasureFullIndex (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- Encode all even complement pairs, indexed by a finite type of size `2 ^ n`. -/
noncomputable def erasureFullCode (n : ℕ) : Fin (2 ^ n) → (Fin (n + 2) → Bool) → ℂ :=
  erasureComplementAmplitude (erasureFullIndex n)

theorem erasureFullCode_correct {n : ℕ} (hn : Even (n + 2)) {r : ℝ} {A B : ℂ} (hAB : A ≠ B)
    (hblock : ¬ ErasureSingleton r A B) :
    ErasureIsometry (erasureFullCode n) ∧ ErasureKL r A B (erasureFullCode n) :=
  ⟨erasureComplementAmplitude_isometry (erasureFullIndex n).injective,
    erasureComplementAmplitude_kl_of_not_erasureSingleton hn hAB hblock
      (erasureFullIndex n).injective⟩

end TDCSG.Five

end

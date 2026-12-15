/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.RouteSpectrumMasks

/-! # Exact route counts from a majority of equal signs -/

@[expose] public section

namespace TDCSG.Physics.RouteSpectrum

open HingeSpin LiftSpan SpinMask Finset

variable {ι : Type*} [DecidableEq ι] {D S T : Finset ι} {m : ℕ}

/-- All signs on the monitored sites outside a set of exceptions agree. -/
def Uniform (D T S : Finset ι) : Prop := D \ T ⊆ S ∨ Disjoint (D \ T) S

/-- Among an odd number of bits, at most half rounded down are in the minority. -/
theorem majority (hD : D.card = 2 * m + 1) (S : Finset ι) :
    ∃ T ∈ D.powersetCard m, Uniform D T S := by
  have hc := card_sdiff_add_card_inter D S
  by_cases hn : (D \ S).card ≤ m
  · obtain ⟨T, ht, hT, he⟩ := exists_subsuperset_card_eq sdiff_subset hn (by omega)
    refine ⟨T, mem_powersetCard.mpr ⟨hT, he⟩, .inl ?_⟩
    intro i hi
    obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
    exact by_contra fun hs ↦ hn (ht (mem_sdiff.mpr ⟨hi, hs⟩))
  obtain ⟨T, ht, hT, he⟩ := exists_subsuperset_card_eq inter_subset_left
    (show (D ∩ S).card ≤ m by omega) (by omega)
  refine ⟨T, mem_powersetCard.mpr ⟨hT, he⟩, .inr (disjoint_left.mpr ?_)⟩
  intro i hi hs
  obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
  exact hn (ht (mem_inter.mpr ⟨hi, hs⟩))

/-- Every possible minority of maximum size forces a distinct route. -/
theorem uniform_unique (hD : D.card = 2 * m + 1)
    (hS : S ∈ D.powersetCard m) (hT : T ∈ D.powersetCard m) (h : Uniform D T S) :
    S = T := by
  obtain ⟨hS, hs⟩ := mem_powersetCard.mp hS
  obtain ⟨hT, ht⟩ := mem_powersetCard.mp hT
  rcases h with h | h
  · have hc := card_le_card h
    rw [card_sdiff_of_subset hT] at hc
    omega
  refine eq_of_subset_of_card_le ?_ (ht.trans hs.symm).le
  intro i hi
  exact by_contra fun hn ↦ disjoint_left.mp h (mem_sdiff.mpr ⟨hS hi, hn⟩) hi

variable [Fintype ι] {N M d : ℕ} {R : ℝ}

/-- A sufficient pair of local tests for a sharp binomial route count. The lower test
applies to every shortest word. The upper test requires one word per possible minority. -/
theorem binomial_minimum (P : Register ι N M R) (w : Word)
    (hD : D.card = 2 * m + 1) (hm : Even m)
    (same : Word → Prop)
    (hsame : ∀ u, same u ↔ ∀ i, (eval N M R u).1 (P.site i) = (eval N M R w).1 (P.site i))
    (hmin : ∀ u, same u → d ≤ u.length)
    (hl : ∀ u, same u → u.length = d → ∃ T ∈ D.powersetCard m, ∀ v S,
      Edited N M v u → P.relativeSign v w S → Uniform D T S)
    (hu : ∀ T ∈ D.powersetCard m, ∃ u, same u ∧ u.length = d ∧ ∀ S : Finset ι,
      (Odd N ∨ Odd M ∨ Even S.card) → Uniform D T S →
        ∃ v, Edited N M v u ∧ P.relativeSign v w S) :
    Minimum P w d ((2 * m + 1).choose m) := by
  classical
  have hc : Fintype.card ↥(D.powersetCard m) = (2 * m + 1).choose m := by
    rw [Fintype.card_coe, card_powersetCard, hD]
  refine ⟨fun u h ↦ hmin u ((hsame u).mpr h), ?_, ?_⟩
  · choose r hr hd h using fun t : D.powersetCard m ↦ hu t t.property
    let e := Fintype.equivFinOfCardEq hc
    refine ⟨r ∘ e.symm, fun j ↦ ⟨(hsame _).mp (hr _), hd _⟩, fun S hs ↦ ?_⟩
    obtain ⟨T, ht, hu⟩ := majority hD S
    let t : D.powersetCard m := ⟨T, ht⟩
    refine ⟨e t, mem_univ _, ?_⟩
    simpa only [Function.comp_apply, e.symm_apply_apply] using h t S hs hu
  rintro n ⟨r, hr, h⟩
  choose t ht ha using fun i ↦ hl (r i) ((hsame _).mpr (hr i).1) (hr i).2
  let f := fun i ↦ (⟨t i, ht i⟩ : D.powersetCard m)
  have hf : Function.Surjective f := by
    rintro ⟨T, hT⟩
    have he : Even T.card := (mem_powersetCard.mp hT).2.symm ▸ hm
    obtain ⟨i, -, v, hv, hs⟩ := h T (.inr (.inr he))
    exact ⟨i, Subtype.ext (uniform_unique hD hT (ht i) (ha i v T hv hs)).symm⟩
  simpa only [hc, Fintype.card_fin] using Fintype.card_le_of_surjective f hf

theorem majority_unbounded (n : ℕ) :
    ∃ m : ℕ, Even m ∧ n < (2 * m + 1).choose m := by
  let m := 2 * (n + 1)
  refine ⟨m, even_two_mul _, ?_⟩
  have h := Nat.choose_le_middle 1 (2 * m + 1)
  rw [Nat.choose_one_right, show (2 * m + 1) / 2 = m by omega] at h
  omega

end TDCSG.Physics.RouteSpectrum
end

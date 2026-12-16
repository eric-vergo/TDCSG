/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.StripLabelsRank

/-! # Cost of distinguishing every observable class on the strip -/

@[expose] public noncomputable section

open TDCSG.Tiling

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.StripLabels

open RankGaps SeparatedMasks

variable {m k q : ℕ} {s : Word k} {z : Fin m × Site → ℂ}

/-- A fixed list of physical ranks suffices to predict every admissible rank,
even if the binary term itself cannot be identified. -/
def Extracts (z : Fin m × Site → ℂ) (q : ℕ) : Prop :=
  ∃ p : Fin q → Admissible z, ∀ u v, (∀ i, profile z u (p i) = profile z v (p i)) →
    profile z u = profile z v

private theorem extract_words :
    Extracts z q ↔ ∃ T : Fin q → Word m, (∀ i, Realizable z (T i)) ∧
      ∀ u v, (∀ i, mismatches u (T i) = mismatches v (T i)) → profile z u = profile z v := by
  constructor
  · rintro ⟨p, hp⟩
    choose T b h using fun i ↦ (p i).property
    refine ⟨T, fun i ↦ ⟨_, _, _, h i⟩, fun u v he ↦ hp u v (fun i ↦ ?_)⟩
    rw [profile, profile, physical, h i, (ranks _ _).2, (ranks _ _).2, he i]
  · rintro ⟨T, ht, hp⟩
    choose θ t b h using ht
    refine ⟨fun i ↦ ⟨(θ i, t i), _, _, h i⟩, fun u v he ↦ hp u v (fun i ↦ ?_)⟩
    specialize he i
    simp only [profile, physical, h i, (ranks _ _).2] at he
    exact pow_right_injective₀ (by decide : 0 < (4 : ℕ)) (by decide) he

open scoped Classical in
/-- Boundaries having at least one representative, with a prefix as that representative. -/
def available (s : Word k) : Finset (Fin (2 * k)) :=
  Finset.univ.filter fun j ↦ Realizable (relabel s) (prefixWord j.castSucc)

theorem mem_available {j : Fin (2 * k)} :
    j ∈ available s ↔ Realizable (relabel s) (prefixWord j.castSucc) := by
  simp [available]

theorem available_card (hk : 2 ≤ k) (s : Word k) :
    (available s).card + (Finset.univ.filter fun i ↦ s i = true).card = 2 * k := by
  have he : (Finset.univ.filter fun i ↦ s i = true).card = (available s)ᶜ.card := by
    refine Finset.card_bij (fun i _ ↦ right i) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_compl, mem_available]
      intro h
      have hp := ((relabel_menu (by omega) s _).mp h).2 (left i)
      rw [partner_left (Finset.mem_filter.mp hi).2] at hp
      simp [prefixWord, right, left] at hp
    · intro i _ j _ he
      have h : 2 * i.val + 1 = 2 * j.val + 1 := congrArg Fin.val he
      omega
    · intro j hj
      rw [Finset.mem_compl, mem_available] at hj
      have hn := mt (prefix_realized hk s j.castSucc) hj
      push Not at hn
      obtain ⟨i, hi, he⟩ := hn
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, Fin.ext he.symm⟩
  rw [he, Finset.card_add_card_compl, Fintype.card_fin]

private theorem profile_available (hk : 2 ≤ k) {u v : Word (2 * k)}
    (he : ∀ j ∈ available s, mismatches u (prefixWord j.castSucc) =
      mismatches v (prefixWord j.castSucc)) : profile (relabel s) u = profile (relabel s) v := by
  apply profile_iff.mpr
  intro w hw
  obtain ⟨ho, hp⟩ := (relabel_menu (by omega) s _).mp hw
  obtain ⟨r, _, rfl⟩ := (strip_menu (by omega) _).mp ho
  obtain ⟨j, b, hj⟩ := PatternCapacity.row_cut r
  have hu : Realizable (OffLine.placement (2 * k)) (prefixWord j.castSucc) := by
    have hrow : prefixWord j.castSucc = PatternSynthesis.row (m := 2 * k) ⟨j.val, by omega⟩ := by
      funext i
      simp [prefixWord, PatternSynthesis.row, show j.val ≤ i.val + 2 * k by omega]
    rw [hrow]
    exact OffLine.strip_row _ (by simp; omega)
  have ha : j ∈ available s := by
    refine mem_available.mpr ((relabel_menu (by omega) _ _).mpr ⟨hu, fun i ↦ ?_⟩)
    specialize hp i
    rw [hj] at hp
    simp only [PatternCapacity.cut] at hp
    simp only [prefixWord, Fin.val_castSucc, decide_eq_decide]
    split_ifs at hp <;> first | omega | simp at hp
  specialize he j ha
  rw [hj]
  cases b
  · have hf : PatternCapacity.cut (2 * k) j.val false = prefixWord j.castSucc := by
      funext i
      simp [PatternCapacity.cut, prefixWord]
    rw [hf, he]
  · have hf : PatternCapacity.cut (2 * k) j.val true = fun i ↦ !prefixWord j.castSucc i := by
      funext i
      simp [PatternCapacity.cut, prefixWord]
    have h₁ := mismatches_flip u (prefixWord j.castSucc)
    have h₂ := mismatches_flip v (prefixWord j.castSucc)
    rw [hf]
    omega

private theorem extract_upper (hk : 2 ≤ k) (hq : (available s).card ≤ q) :
    Extracts (relabel s) q := by
  have hp : 0 < (available s).card := by
    have := available_card hk s
    have h := Finset.card_filter_le Finset.univ (fun i ↦ s i = true)
    rw [Finset.card_univ, Fintype.card_fin] at h
    omega
  let f (i : Fin q) : Fin (available s).card :=
    if h : i.val < (available s).card then ⟨i.val, h⟩ else ⟨0, hp⟩
  have hf : Function.Surjective f :=
    fun i ↦ ⟨i.castLE hq, by simp [f, i.isLt]⟩
  let g := (available s).equivFin.symm ∘ f
  refine extract_words.mpr ⟨fun i ↦ prefixWord (g i).val.castSucc,
    fun i ↦ mem_available.mp (g i).property, fun _ _ he ↦ profile_available hk ?_⟩
  intro j hj
  obtain ⟨i, hi⟩ := ((available s).equivFin.symm.surjective.comp hf) ⟨j, hj⟩
  change g i = _ at hi
  specialize he i
  dsimp only at he
  rw [hi] at he
  exact he

/-- Adjoining just the missing prefixes restores full resolution on the ordinary strip. -/
private theorem extract_lower (hk : 2 ≤ k) (h : Extracts (relabel s) q) :
    (available s).card ≤ q := by
  obtain ⟨T, ht, hq⟩ := extract_words.mp h
  let I := Fin q ⊕ ↥(available s)ᶜ
  let W : I → Word (2 * k) := Sum.elim T (fun j ↦ prefixWord j.val.castSucc)
  have hw (i : I) : Realizable (OffLine.placement (2 * k)) (W i) := by
    cases i with
    | inl i => exact ((relabel_menu (by omega) s _).mp (ht i)).1
    | inr j =>
      change Realizable _ (prefixWord j.val.castSucc)
      have he : prefixWord j.val.castSucc =
          PatternSynthesis.row (m := 2 * k) ⟨j.val.val, by omega⟩ := by
        funext i
        simp [prefixWord, PatternSynthesis.row, show j.val.val ≤ i.val + 2 * k by omega]
      rw [he]
      exact OffLine.strip_row _ (by simp; omega)
  have hs : Separates W := by
    intro u v he
    have hu := hq u v (fun i ↦ congrFun he (Sum.inl i))
    have hpre (j : Fin (2 * k)) :
        mismatches u (prefixWord j.castSucc) = mismatches v (prefixWord j.castSucc) := by
      by_cases hj : j ∈ available s
      · exact profile_iff.mp hu _ (mem_available.mp hj)
      · exact congrFun he (Sum.inr ⟨j, Finset.mem_compl.mpr hj⟩)
    apply prefix_rank_profile_injective
    funext i
    dsimp only
    rw [term_rank, term_rank]
    congr 1
    refine Fin.lastCases ?_ hpre i
    let j : Fin (2 * k) := ⟨0, by omega⟩
    have hf : prefixWord (Fin.last (2 * k)) = fun t ↦ !prefixWord j.castSucc t := by
      funext t
      simp [prefixWord, t.isLt, j]
    rw [hf]
    have := hpre j
    have h₁ := mismatches_flip u (prefixWord j.castSucc)
    have h₂ := mismatches_flip v (prefixWord j.castSucc)
    omega
  let e := Fintype.equivFin I
  have hr : Resolves (OffLine.placement (2 * k)) (Fintype.card I) :=
    resolves_iff.mpr ⟨W ∘ e.symm, fun _ ↦ hw _, fun _ _ he ↦ hs
      (funext fun i ↦ by simpa using congrFun he (e i))⟩
  have ht := (strip_read_iff hk).mp hr
  simp only [I, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Finset.card_compl] at ht
  have := Finset.card_le_univ (available s)
  rw [Fintype.card_fin] at this
  omega

/-- Each selected pair saves exactly one query for predicting the entire profile. -/
theorem extract_iff (hk : 2 ≤ k) (s : Word k) (q : ℕ) :
    Extracts (relabel s) q ↔ 2 * k ≤ q + (Finset.univ.filter fun i ↦ s i = true).card := by
  conv_rhs => rw [← available_card hk s, Nat.add_le_add_iff_right]
  exact ⟨extract_lower hk, extract_upper hk⟩

theorem paired_extract_iff (hk : 2 ≤ k) (q : ℕ) : Extracts (paired k) q ↔ k ≤ q := by
  simp [paired, extract_iff hk]
  omega

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.StripLabels

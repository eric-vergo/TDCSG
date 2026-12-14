/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarPowerSlots

/-!
# Elimination by the ranks of the assigned flattenings

Each rank contributes one possible left factor. Expanding each charged
slot, one cut has enough occurrences to supply a stabilizer, whatever
happens at the remaining slots.
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar.Power

open Finset

noncomputable section

variable {I J C F R : Type*} {D : F → Type*} {S : C → Set F}

/-- One factor on each side, with the other coordinates suppressed. -/
def pair (U : Set F) (L : Side D U → ℂ) (B : Side D Uᶜ → ℂ)
    (x : ∀ i, D i) : ℂ := L (fun i ↦ x i) * B (fun i ↦ x i)

variable [Fintype I] [DecidableEq I] [Fintype C] [Nonempty C] [Fintype R]

open Classical in
/-- A flat list of rank-one terms paying at a prescribed cut each. -/
def Decomposed (S : C → Set F) (r : C → ℕ) (a : R → C) (Z : (∀ i, D i) → ℂ) : Prop :=
  (∀ c, #{i | a i = c} ≤ r c) ∧
    ∃ (L : ∀ i, Side D (S (a i)) → ℂ) (B : ∀ i, Side D (S (a i))ᶜ → ℂ),
      Z = ∑ i, pair (S (a i)) (L i) (B i)

open Classical in
private theorem expand {X : Type*} (W : I → X → ℂ) (s : Finset I) (A : R → X → ℂ)
    (h : ∀ i ∈ s, W i = ∑ j, A j) :
    product W = ∑ u : s → R, product (fun i ↦ if hi : i ∈ s then A (u ⟨i, hi⟩) else W i) := by
  funext x
  rw [product, ← prod_mul_prod_compl s, Finset.sum_apply]
  have hs : (∏ i ∈ s, W i (x i)) = ∑ u : s → R, ∏ i : s, A (u i) (x i) := by
    rw [prod_subtype s (p := fun i ↦ i ∈ s) (fun _ ↦ Iff.rfl),
      ← Fintype.prod_sum (κ := fun _ : s ↦ R) (fun i j ↦ A j (x i))]
    exact prod_congr rfl fun i _ ↦ by rw [h i i.property, Finset.sum_apply]
  rw [hs, sum_mul]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [product, ← prod_mul_prod_compl s,
    prod_subtype s (p := fun i ↦ i ∈ s) (fun _ ↦ Iff.rfl)]
  exact congrArg₂ (· * ·)
    (prod_congr rfl fun i _ ↦ by rw [dite_eq_left i.property])
    (prod_congr rfl fun i hi ↦ by rw [dite_eq_right (mem_compl.mp hi)])

open Classical in
omit [Fintype I] [DecidableEq I] [Fintype R] in
private theorem repeated {s : Finset I} {l : ℕ} (a : R → C) (u : s → R)
    (hs : Fintype.card C * l ≤ s.card) :
    ∃ (t : Finset I) (c : C), l ≤ t.card ∧ t ⊆ s ∧ ∀ i (hi : i ∈ s), i ∈ t → a (u ⟨i, hi⟩) = c := by
  let c₀ : C := Classical.arbitrary C
  let f : I → C := fun i ↦ if hi : i ∈ s then a (u ⟨i, hi⟩) else c₀
  have he : ∃ c, l ≤ #{i ∈ s | f i = c} := by
    by_contra! hn
    have h := sum_lt_sum_of_nonempty univ_nonempty fun c _ ↦ hn c
    rw [← card_eq_sum_card_fiberwise (show Set.MapsTo f ↑s ↑(univ : Finset C)
      from fun _ _ ↦ mem_univ _), sum_const, card_univ, smul_eq_mul] at h
    exact h.not_ge hs
  obtain ⟨c, hc⟩ := he
  refine ⟨_, c, hc, filter_subset _ _, fun i hi ht ↦ ?_⟩
  simpa [f, hi] using (mem_filter.mp ht).2

open Classical in
omit [Fintype C] [Nonempty C] in
private theorem fixed_of_colors (s t : Finset I) (ht : t ⊆ s) (a : R → C) (u : s → R)
    (c : C) (hu : ∀ i (hi : i ∈ s), i ∈ t → a (u ⟨i, hi⟩) = c)
    (L : ∀ i, Side D (S (a i)) → ℂ) (B : ∀ i, Side D (S (a i))ᶜ → ℂ)
    (W : I → (∀ i, D i) → ℂ) :
    ∃ w : I → ℕ, (t.image w).card ≤ #{i | a i = c} ∧
      ∀ g ∈ stabilizer t w, slots D (S c) g (product fun i ↦ if hi : i ∈ s then
        pair (S (a (u ⟨i, hi⟩))) (L (u ⟨i, hi⟩)) (B (u ⟨i, hi⟩)) else W i) =
        product fun i ↦ if hi : i ∈ s then
          pair (S (a (u ⟨i, hi⟩))) (L (u ⟨i, hi⟩)) (B (u ⟨i, hi⟩)) else W i := by
  let code := fun j : R ↦ (Fintype.equivFin R j).val
  let w : I → ℕ := fun i ↦ if hi : i ∈ s then code (u ⟨i, hi⟩) else 0
  refine ⟨w, ?_, fun g hg ↦ ?_⟩
  · refine le_trans (card_le_card ?_) (card_image_le (f := code) (s := {i | a i = c}))
    rintro _ hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, hu i (ht hi) hi⟩,
      by simp [w, ht hi]⟩
  funext x
  let A (i : I) (y : ∀ j, D j) := if hi : i ∈ s then L (u ⟨i, hi⟩) (fun j ↦ y j) else W i y
  let B' (i : I) (y : ∀ j, D j) := if hi : i ∈ s then B (u ⟨i, hi⟩) (fun j ↦ y j) else 1
  have he (y : I → ∀ i, D i) :
      (product (fun i ↦ if hi : i ∈ s then pair (S (a (u ⟨i, hi⟩))) (L (u ⟨i, hi⟩))
        (B (u ⟨i, hi⟩)) else W i) y) = (∏ i, A i (y i)) * ∏ i, B' i (y i) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ by by_cases hi : i ∈ s <;> simp [A, B', hi, pair]
  change product _ (shuffle (S c) g x) = product _ x
  rw [he, he]
  have hm (i) (hi : i ∈ t) : g i ∈ t := by
    by_contra hn
    exact hn ((g.injective (hg.2 _ hn)).symm ▸ hi)
  have hf (i) (hi : i ∉ t) : shuffle (S c) g x i = x i := by
    funext j
    simp [shuffle, hg.2 i hi]
  refine congrArg₂ (· * ·) (Fintype.prod_equiv g _ _ fun i ↦ ?_)
    (prod_congr rfl fun i _ ↦ ?_)
  · by_cases hi : i ∈ t
    · have hgi := ht (hm i hi)
      have heq : u ⟨g i, hgi⟩ = u ⟨i, ht hi⟩ :=
        (Fintype.equivFin R).injective (Fin.ext (by
          simpa [w, hgi, ht hi, code] using hg.1 i))
      simp only [A, dite_eq_left (ht hi), dite_eq_left hgi]
      rw [heq]
      congr 1
      funext j
      simp [shuffle, show j.val ∈ S c from (hu i (ht hi) hi) ▸ j.property]
    · rw [hf i hi, hg.2 i hi]
  · by_cases hi : i ∈ t
    · simp only [B', dite_eq_left (ht hi)]
      congr 1
      funext j
      have hj : j.val ∉ S c := (hu i (ht hi) hi) ▸ j.property
      simp [shuffle, hj]
    · rw [hf i hi]

variable [Fintype F] [∀ i, Fintype (D i)]

open Classical in
omit [Fintype F] [∀ i, Fintype (D i)] in
theorem Decomposed.reject [Finite F] [∀ i, Finite (D i)]
    {r : C → ℕ} {a : R → C} {Z : (∀ i, D i) → ℂ}
    (h : Decomposed S r a Z) (hs : Compatible S) (l : ℕ) :
    Reject (joint (I := I) D hs l r univ) Z (Fintype.card C * l) := by
  obtain ⟨hr, L, B, rfl⟩ := h
  intro W s hcard hw
  rw [expand W s _ hw, map_sum]
  refine sum_eq_zero fun u _ ↦ ?_
  obtain ⟨t, c, ht, hts, hu⟩ := repeated a u hcard
  obtain ⟨w, hcount, hfix⟩ := fixed_of_colors s t hts a u c hu L B W
  exact joint_kill hs l r (mem_univ c) (Submodule.subset_span
    ⟨stabilizer t w, ⟨t, w, ht, hcount.trans (hr c), rfl⟩, hfix⟩)

open Classical in
omit [Fintype I] [DecidableEq I] [Fintype R] [Fintype C] [Nonempty C] in
private theorem factor (U : Set F) (T : (∀ i, D i) → ℂ) :
    ∃ (L : Fin (flatten T U).rank → Side D U → ℂ)
      (B : Fin (flatten T U).rank → Side D Uᶜ → ℂ), T = ∑ i, pair U (L i) (B i) := by
  let M := flatten T U
  let b := Module.finBasis ℂ (LinearMap.range M.mulVecLin)
  let col (y : Side D Uᶜ) : LinearMap.range M.mulVecLin :=
    ⟨M.col y, Pi.single y 1, M.mulVec_single_one y⟩
  refine ⟨fun i ↦ (b i).val, fun i y ↦ b.repr (col y) i, ?_⟩
  funext x
  let y : Side D Uᶜ := fun i ↦ x i
  let z : Side D U := fun i ↦ x i
  have h := congrArg (fun v : LinearMap.range M.mulVecLin ↦ v.val z) (b.sum_repr (col y))
  have hm : merge U z y = x := by
    funext i
    by_cases hi : i ∈ U <;> simp [z, y, merge, hi]
  rw [Finset.sum_apply]
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul] at h
  change (∑ i, b.repr (col y) i * (b i).val z) = T (merge U z y) at h
  rw [hm] at h
  rw [← h]
  exact sum_congr rfl fun i _ ↦ mul_comm _ _

variable [Fintype J]

open Classical in
omit [Fintype R] in
/-- Every term is charged on just one cut. -/
theorem joint_reject (hs : Compatible S) (l : ℕ) (r : C → ℕ)
    (T : J → (∀ i, D i) → ℂ) (c : J → C)
    (hr : ∀ k, ∑ j ∈ univ.filter (fun j ↦ c j = k), (flatten (T j) (S (c j))).rank ≤ r k) :
    Reject (joint (I := I) D hs l r univ) (∑ j, T j) (Fintype.card C * l) := by
  let K := fun j ↦ Fin (flatten (T j) (S (c j))).rank
  let a := fun i : Σ j, K j ↦ c i.1
  refine Decomposed.reject (a := a) ?_ hs l
  constructor
  · intro k
    rw [card_filter, Fintype.sum_sigma]
    apply le_trans _ (hr k)
    rw [sum_filter]
    apply sum_le_sum
    intro j _
    by_cases hj : c j = k
    · simp only [a, hj, ite_true, sum_const, card_univ, K, Fintype.card_fin,
        smul_eq_mul, mul_one, le_refl]
    · simp [a, hj]
  · choose L B he using fun j ↦ factor (S (c j)) (T j)
    refine ⟨fun i ↦ L i.1 i.2, fun i ↦ B i.1 i.2, ?_⟩
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun j _ ↦ he j

end

end TDCSG.Tensor.Laminar.Power

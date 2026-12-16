/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tiling.ArcGridBasic
import Mathlib.Data.Nat.ModEq

/-! # Equal integral column masses from maximal rational phase tables -/

@[expose] public section

open TDCSG.Tensor.CrossingPower TDCSG.Tiling.ArcTest

namespace TDCSG.Tiling.ArcGrid

variable {m p q : ℕ} {T : Fin (2 * m) → Word m} {tap : Fin m → ℕ}

private noncomputable def addResidue (hq : 0 < q) (s : ℕ) : Fin q ≃ Fin q :=
  Equiv.ofBijective (fun k ↦ ⟨(k.val + s) % q, Nat.mod_lt _ hq⟩) <| by
    let f : Fin q → Fin q := fun k ↦ ⟨(k.val + s) % q, Nat.mod_lt _ hq⟩
    have hf : Function.Injective f := by
      intro k l hk
      apply Fin.ext
      have he : k.val + s ≡ l.val + s [MOD q] := congrArg Fin.val hk
      have h := he.add_right_cancel' s
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt l.isLt] using h
    exact ⟨hf, Finite.surjective_of_injective hf⟩

private theorem column_sum (hp : 0 < p) (hpq : p < q) (n : ℕ) :
    ∑ k : Fin q, (if gridBit p q k.val n then 1 else 0) = p := by
  have hq : 0 < q := by omega
  let l : Fin q := ⟨q - p, by omega⟩
  let e := addResidue hq (n * p)
  have he (k : Fin q) :
      (if gridBit p q k.val n then (1 : ℕ) else 0) = if l ≤ e k then 1 else 0 := by
    rw [gridBit]
    simp only [decide_eq_true_eq]
    change (if q ≤ (k.val + n * p) % q + p then 1 else 0) =
      if q - p ≤ (k.val + n * p) % q then 1 else 0
    exact if_congr (by omega) rfl rfl
  simp_rw [he]
  rw [Equiv.sum_comp e (fun k ↦ if l ≤ k then (1 : ℕ) else 0), ← Finset.card_filter]
  have hf : Finset.univ.filter (fun k ↦ l ≤ k) = Finset.Ici l := by ext k; simp
  rw [hf, Fin.card_Ici]
  change q - (q - p) = p
  omega

private theorem exhaust (hpq : p < q) (hm : 0 < m) (hi : Function.Injective T)
    (h : GridReads T p q tap) (k : Fin q) :
    ∃ i, ∀ j, gridBit p q k.val (tap j) = T i j := by
  classical
  let a : ℝ := (p : ℝ) / q
  have hr := (readsAt_iff_gridReads hpq).mpr h
  have he : Finset.univ.image T = PatternSynthesis.language a tap := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr i⟩
    · rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
      exact PatternSynthesis.card_language_le hm _ _
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hf : ⌊(q : ℝ) * ((k.val : ℝ) / q)⌋ = (k.val : ℤ) := by
    rw [mul_comm, div_mul_cancel₀ _ hq, Int.floor_natCast]
  have hk : (fun j ↦ gridBit p q k.val (tap j)) ∈ Finset.univ.image T := by
    rw [he]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, fun j ↦ bit_eq_gridBit hpq hf (tap j)⟩
  obtain ⟨i, -, e⟩ := Finset.mem_image.mp hk
  exact ⟨i, fun j ↦ congrFun e.symm j⟩

/-- On a maximal table, every grid cell contributes to exactly one row mass. -/
theorem GridReads.atMass (h : GridReads T p q tap) (hm : 0 < m) (hp : 0 < p)
    (hpq : p < q) (hi : Function.Injective T) : AtMass T p q := by
  classical
  choose f hf using exhaust hpq hm hi h
  let w (i : Fin (2 * m)) := (Finset.univ.filter fun k ↦ f k = i).card
  have hs (b : Word m → Bool) :
      (∑ i, if b (T i) then w i else 0) =
        ∑ k, if b (T (f k)) then 1 else 0 := by
    have hsum (i : Fin (2 * m)) :
        (if b (T i) then w i else 0) =
          ∑ k : Fin q, if b (T i) then (if f k = i then 1 else 0) else 0 := by
      by_cases hb : b (T i) = true
      · simp only [ite_eq_left hb]
        exact Finset.card_filter _ _
      · simp only [ite_eq_right hb, Finset.sum_const_zero]
    simp_rw [hsum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single (f k)]
    · simp
    · intro i _ hne
      simp [Ne.symm hne]
    · simp
  refine ⟨w, fun i ↦ ?_, by simpa using hs (fun _ ↦ true), fun j ↦ ?_⟩
  · obtain ⟨k, hk⟩ := h i
    have he : f k = i := hi (funext fun j ↦ (hf k j).symm.trans (hk j))
    exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
  · rw [hs (fun v ↦ v j)]
    simp_rw [← hf]
    exact column_sum hp hpq _

theorem AtMass.perm (h : AtMass T p q) (σ : Equiv.Perm (Fin (2 * m))) :
    AtMass (T ∘ σ) p q := by
  obtain ⟨w, hw, hs, hb⟩ := h
  exact ⟨w ∘ σ, fun i ↦ hw _, (Equiv.sum_comp σ w).trans hs,
    fun j ↦ (Equiv.sum_comp σ (fun i ↦ if T i j then w i else 0)).trans (hb j)⟩

end TDCSG.Tiling.ArcGrid

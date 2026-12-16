/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.RankGaps

/-! # Two exact costs on a prescribed necklace orbit -/

@[expose] public noncomputable section

open TDCSG.Five TDCSG.Supercritical
open TDCSG.Tiling.PatternSynthesis (row)

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.RankGaps

open Laminar.CrossingExample (reading)

variable {m q : ℕ} {z : Fin m × Site → ℂ}

/-- Distinct partition words on a stable placement in the prescribed full orbit. -/
def Menu (s : ℂ) (z : Fin m × Site → ℂ) : Prop :=
  (∀ p, z p ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) s) ∧
    ∃ T, Function.Injective T ∧ StableTable z T

/-- Every selected sublist can be read on genuine lines of this placement. -/
theorem design {s : ℂ} (hs : s ∈ closedUnion (necklaceRadius 5)) (hm : 0 < m)
    (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m) (f : Fin q → Fin (2 * m))
    (hi : Function.Injective fun i : Fin (2 * m) ↦ walk e v i.val)
    (hr : Separates fun i ↦ walk e v (f i).val) :
    ∃ z : Fin m × Site → ℂ, Menu s z ∧ Resolves z q := by
  obtain ⟨z, ho, hz⟩ := exists_orbit_walk hm s hs e v
  exact ⟨z, ⟨ho, _, hi, hz⟩, resolves_iff.mpr
    ⟨_, fun i ↦ (hz.at_center.2 _).mpr ⟨f i, rfl⟩, hr⟩⟩

theorem Resolves.mono (h : Resolves z q) {r : ℕ} (hq : q ≤ r) (hm : 0 < m) :
    Resolves z r := by
  rcases resolves_iff.mp h with ⟨T, hT, ht⟩
  cases q with
  | zero =>
    have he := ht (a₁ := fun _ ↦ false) (a₂ := fun _ ↦ true) (funext fun i ↦ Fin.elim0 i)
    exact Bool.false_ne_true (congrFun he ⟨0, hm⟩) |>.elim
  | succ q =>
    let g (i : Fin r) : Fin (q + 1) := if h : i.val < q + 1 then ⟨i.val, h⟩ else 0
    apply resolves_iff.mpr
    refine ⟨T ∘ g, fun i ↦ hT _, fun u v he ↦ ht (funext fun i ↦ ?_)⟩
    simpa [g, Nat.le_of_lt_succ i.isLt] using congrFun he (i.castLE hq)

/-- A prefix read or its complementary suffix must be present for each boundary. -/
theorem exact_iff (hz : ExactMenu z) (hm : 0 < m) : Resolves z q ↔ m ≤ q := by
  constructor
  · intro h
    by_cases hq : q = 0
    · subst q
      obtain ⟨T, -, ht⟩ := resolves_iff.mp h
      have he : (fun _ : Fin m ↦ false) = fun _ ↦ true := ht (funext fun i ↦ Fin.elim0 i)
      exact (Bool.false_ne_true (congrFun he ⟨0, hm⟩)).elim
    obtain ⟨T, hT, ht⟩ := resolves_iff.mp h
    choose r hr using fun i ↦ (hz _).mp (hT i)
    let f (i : Fin q) : Fin m :=
      ⟨if (r i).val < m then (r i).val else (r i).val - m, by split <;> omega⟩
    suffices Function.Surjective f by
      simpa using Fintype.card_le_of_surjective _ this
    intro k
    by_cases he : m = 1
    · exact ⟨⟨0, by omega⟩, Fin.ext (by have := (f ⟨0, by omega⟩).isLt; omega)⟩
    let a : Fin m := ⟨if k.val = 0 then m - 1 else k.val - 1, by split <;> omega⟩
    by_contra hn
    have hn' (i) : (r i).val ≠ k.val ∧ (r i).val ≠ k.val + m := by
      have hi : f i ≠ k := fun h ↦ hn ⟨i, h⟩
      simp only [Ne, Fin.ext_iff, f] at hi
      split at hi <;> omega
    apply (show a ≠ k by simp only [a, Ne, Fin.ext_iff]; split <;> omega)
    apply ht.columns ⟨0, by omega⟩
    intro i
    have change (j : Fin q) : T j a = (T j k ^^ decide (k.val = 0)) := by
      rw [hr]
      have := hn' j
      apply Bool.eq_iff_iff.mpr
      by_cases hk : k.val = 0 <;> simp only [a, hk, row, ↓reduceIte, decide_true, decide_false,
        Bool.xor_true, Bool.xor_false, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not]
      all_goals omega
    rw [change, change]
    simp
  · intro hq
    suffices Resolves z m from this.mono hq hm
    let T (i : Fin m) := row (m := m) ⟨i.val, by omega⟩
    apply resolves_iff.mpr
    refine ⟨T, fun i ↦ (hz _).mpr ⟨_, rfl⟩, fun u v he ↦ ?_⟩
    apply SeparatedMasks.prefix_rank_profile_injective
    funext i
    have he' (j : Fin m) : mismatches u (T j) = mismatches v (T j) := congrFun he j
    simp only [term_rank]
    by_cases hi : i.val < m
    · have hw : SeparatedMasks.prefixWord i = T ⟨i.val, hi⟩ := by
        funext j
        simp [SeparatedMasks.prefixWord, T, row, show i.val ≤ j.val + m by omega]
      rw [hw, he']
    · let j : Fin m := ⟨0, hm⟩
      have hw : SeparatedMasks.prefixWord i = fun b ↦ !T j b := by
        funext b
        simp [SeparatedMasks.prefixWord, T, row, j, show b.val < i.val by omega]
      rw [hw]
      congr 1
      have hu := mismatches_flip u (T j)
      have hv := mismatches_flip v (T j)
      rw [he'] at hu
      omega

/-- The double occurrence order 0, 4, 3, 4, 1, 0, 2, 1, 3, 2. -/
def five : Fin 5 × Bool ≃ Fin (2 * 5) :=
  Equiv.ofBijective (fun p ↦ if p.2 then ![5, 7, 9, 8, 3] p.1 else ![0, 4, 6, 2, 1] p.1)
    (by simp only [Function.Bijective, Function.Injective, Function.Surjective]; decide)

theorem five_distinct :
    Function.Injective fun i : Fin (2 * 5) ↦ walk five (fun _ ↦ false) i.val := by
  unfold Function.Injective
  decide

theorem five_separates :
    Separates fun i : Fin 4 ↦ walk five (fun _ ↦ false) ((![0, 4, 6, 8] i : Fin 10).val) := by
  rw [separates_iff _ 0]
  intro y hy ht he
  have ha : y 0 + y 3 = 0 := by
    simpa [mass, Fin.sum_univ_succ, walk, five] using he 1
  have hb : y 1 + y 3 = 0 := by
    simpa [mass, Fin.sum_univ_succ, walk, five] using he 2
  have hc : y 2 + y 3 = 0 := by
    simpa [mass, Fin.sum_univ_succ, walk, five] using he 3
  have hl := Set.mem_Icc.mp (hy 4)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at ht
  funext i
  fin_cases i <;> norm_num at * <;> omega

/-- No three admissible lines suffice at width five on any placement. -/
theorem five_lower (z : Fin 5 × Site → ℂ) (h : Resolves z q) : 4 ≤ q := by
  by_contra hn
  obtain ⟨_, -, ht⟩ := resolves_iff.mp (h.mono (r := 3) (by omega) (by decide))
  exact (show ¬5 ≤ 2^2 by decide) (width_le ht)

theorem matched {s : ℂ} (hs : s ∈ closedUnion (necklaceRadius 5)) :
    ∃ z w : Fin 5 × Site → ℂ, Menu s z ∧ Menu s w ∧
      (∀ q, Resolves z q ↔ 4 ≤ q) ∧ (∀ q, Resolves w q ↔ 5 ≤ q) := by
  obtain ⟨z, hz, hr⟩ := design hs (by decide : 0 < 5) five (fun _ ↦ false)
    ![0, 4, 6, 8] five_distinct five_separates
  let e : Fin 5 × Bool ≃ Fin (2 * 5) :=
    Equiv.ofBijective (fun p ↦ ⟨if p.2 then p.1.val + 5 else p.1.val, by split <;> omega⟩)
      (by simp only [Function.Bijective, Function.Injective, Function.Surjective]; decide)
  obtain ⟨w, hw, ht⟩ := exists_orbit_walk (by decide : 0 < 5) s hs e (fun _ ↦ false)
  have he : (fun i : Fin (2 * 5) ↦ walk e (fun _ ↦ false) i.val) = row (m := 5) := by
    funext i j
    apply Bool.eq_iff_iff.mpr
    simp [walk, e, row, Bool.xor]
    omega
  rw [he] at ht
  exact ⟨z, w, hz, ⟨hw, _, Tiling.PatternSynthesis.row_injective _, ht⟩,
    fun _ ↦ ⟨five_lower _, fun h ↦ hr.mono h (by decide)⟩,
    fun _ ↦ exact_iff ht.at_center.2 (by decide)⟩

end TDCSG.Tensor.CrossingPower.CutSynthesis.RankGaps

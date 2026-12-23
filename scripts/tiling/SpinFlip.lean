/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Tiling
import TDCSG.Tensor.SwitchSynthesis

/-! # The optimal Bell test on a stable necklace-orbit switch table -/

open TDCSG TDCSG.Five TDCSG.Supercritical TDCSG.Walls.SwitchTable
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Tiling.Distance TDCSG.Tiling.SpinFlip TDCSG.Tiling.SwitchCode

namespace TDCSG.Tiling.SpinFlipCheck

/-- A code with disjoint columns can still leak a logical matrix unit in full. -/
theorem cross_probe : ∃ V : Fin 2 → Word 3 → ℂ,
    IsCode V ∧ gram V 0 0 1 false true = 1 := by
  let V := fun (i : Fin 2) (x : Word 3) ↦
    if x = ![decide (i = 1), false, false] then (1 : ℂ) else 0
  refine ⟨V, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [V, Physics.Code.overlap, mul_ite]
  · unfold gram unitGram Physics.Code.overlap
    rw [Finset.sum_eq_single (fun _ ↦ false)]
    · simp [branch, V, split, funext_iff, Fin.forall_fin_succ]
    · intro r _ h
      have he : (split ({0} : Finset (Fin 3))).symm (fun _ ↦ false, r) ≠
          ![false, false, false] := by
        intro he
        apply h
        have := congrArg (fun x ↦ (split ({0} : Finset (Fin 3)) x).2) he
        rw [Equiv.apply_symm_apply] at this
        exact this.trans (by funext j; fin_cases j <;> rfl)
      simp [branch, V, he]
    · simp

theorem short_register {n : ℕ} (hn : n ≤ 3) {V : Fin 2 → Word n → ℂ} (hc : IsCode V) :
    ¬ ∀ t, Recoverable V {t} := fun hr ↦ (by have := four_le hc hr; omega)

theorem walk_bound {m k : ℕ} (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m)
    {V : Fin k → Word m → ℂ} (hs : Supported (fun i ↦ walk e v i.val) V)
    (hc : IsCode V) (hr : ∀ t, Recoverable V {t}) (hk : 2 ≤ k) : 2 * k ≤ m := by
  obtain ⟨_, h⟩ := walk_directed e v
  exact dimension_le_of_two_le h hs hc hr hk

def order : Fin 3 × Bool ≃ Fin (2 * 3) :=
  ((Equiv.prodComm _ _).trans (Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _))).trans
    finProdFinEquiv

theorem table_walk : sixWordTable = fun i ↦ walk order ![false, true, false] i.val := by
  exact funext fun i ↦ funext fun j ↦
    (by decide : ∀ (i : Fin 6) (j : Fin 3),
      sixWordTable i j = walk order ![false, true, false] i.val j) i j

theorem supported : Supported sixWordTable sixWordCode :=
  fun i w h ↦ (sixWordCode_support w).mp ⟨i, h⟩

theorem directed : ∃ d, Walls.SwitchTable.Directed (m := 3) sixWordTable d := by
  rw [table_walk]
  exact walk_directed _ _

theorem sharp_on_table : IsGreatest
    {q | ∃ V, IsCode V ∧ Supported sixWordTable V ∧ Guarantees V q}
    ((2 + Real.sqrt 3) / 4) := by
  refine ⟨⟨sixWordCode, sixWordCode_isCode, supported, fun t ↦ ?_⟩, ?_⟩
  · obtain ⟨D, hD⟩ := sixWordCode_bell t
    exact ⟨Bool, inferInstance, D, hD.ge⟩
  rintro q ⟨V, hc, -, h⟩
  exact optimal.2 ⟨V, hc, h⟩

/-- All six words are used, and exactly these six occur as affine partitions.
The sensor table is installed outside the given unavailable region. -/
theorem optimal_orbit (s : ℂ) (hs : s ∈ closedUnion (necklaceRadius 5))
    {r : ℝ} (hr : necklaceRadius 5 ≤ r) {E : Set ℂ} (hE : ¬ RelativelyDense E) :
    ∃ (z : Fin 3 × Site → ℂ) (u : Fin 3 → ℂ),
      (∀ p, z p ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) s) ∧
      StableTable z sixWordTable ∧ Function.Injective u ∧
      Installed r E u ![false, true, false] sixWordTable ∧
      (∀ w, Realizable z w ↔ ∃ i, sixWordCode i w ≠ 0) ∧
      Supported sixWordTable sixWordCode ∧ IsCode sixWordCode ∧
      Guarantees sixWordCode ((2 + Real.sqrt 3) / 4) := by
  obtain ⟨z, a, ho, ht, -, hi, hu⟩ := common_walk hr (by decide) hE s hs order ![false, true, false]
  rw [← table_walk] at ht hu
  refine ⟨z, _, ho, ht, hi, hu, fun w ↦ ?_, supported, sixWordCode_isCode, fun t ↦ ?_⟩
  · rw [ht.at_center.2, sixWordCode_support, Set.mem_range]
    exact exists_congr fun _ ↦ eq_comm
  obtain ⟨D, hD⟩ := sixWordCode_bell t
  exact ⟨Bool, inferInstance, D, hD.ge⟩

theorem sharp_leak : (∑ t, leak sixWordCode t) = 1 / 2 := by
  norm_num [sixWordCode_leak]

#print axioms shadow
#print axioms four_le
#print axioms dimension_le_of_two_le
#print axioms spectral_bound
#print axioms decoder_bound
#print axioms worst_site
#print axioms optimal
#print axioms optimal_leak
#print axioms sharp_on_table
#print axioms optimal_orbit
#print axioms cross_probe
#print axioms directed
#print axioms walk_bound

end TDCSG.Tiling.SpinFlipCheck

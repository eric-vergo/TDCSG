/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.HiddenSpinBasic

/-! # One receiver for the three cyclic deletions -/

@[expose] public noncomputable section

open scoped ComplexConjugate InnerProductSpace
open TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower TDCSG.Tiling.SpinFlip
open TDCSG.Tiling.SpinReference

namespace TDCSG.Walls.HiddenSpin

variable {B : Type} [Fintype B]

theorem χ_norm (t : Fin 3) : ‖χ t‖ = 1 := by
  have h := congrArg norm (χ_unit t)
  rw [norm_mul, Complex.norm_conj, norm_one] at h
  nlinarith [norm_nonneg (χ t)]

/-- Undo the phases on the two received slots, irrespective of the original labels. -/
def undo : Vec (Kept 0) →ₗᵢ[ℂ] Vec (Kept 0) where
  toFun x := WithLp.toLp 2 fun w ↦
    conj (mask (w ⟨1, by decide⟩) (w ⟨2, by decide⟩)) * x w
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro w _
    have h := congrArg norm (mask_unit (w ⟨1, by decide⟩) (w ⟨2, by decide⟩))
    rw [norm_mul, Complex.norm_conj, norm_one] at h
    change ‖conj (mask (w ⟨1, by decide⟩) (w ⟨2, by decide⟩)) * x w‖ ^ 2 = _
    rw [norm_mul, Complex.norm_conj, mul_pow, pow_two, h, one_mul]

theorem undo_branch (t : Fin 3) (i : Fin 2) (e : ({0} : Finset (Fin 3)) → Bool) :
    undo (WithLp.toLp 2 (branch (cyclic encoder t) {0} i e)) =
      conj (χ t) • WithLp.toLp 2 (branch sixWordCode {0} i e) := by
  ext w
  let z := (split ({0} : Finset (Fin 3))).symm (e, w)
  change conj (mask (z 1) (z 2)) * cyclic encoder t i z = conj (χ t) * sixWordCode i z
  rw [cyclic_encoder, encoder, mul_left_comm, ← mul_assoc _ (mask _ _), mask_unit, one_mul]

/-- Equality on arbitrary joint matrices, including the complete failure sector. -/
theorem recovered_eq (D : Receiver B) (t : Fin 3) {R : Type} (X : Op (Fin 2 × R)) :
    recovered (cyclic encoder t) 0 (D.comp undo) X = recovered sixWordCode 0 D X := by
  have he (i k : Fin 2) : env (D.comp undo) (branch (cyclic encoder t) {0}) i k =
      conj (χ t) • env D (branch sixWordCode {0}) i k := by
    ext ⟨e, b⟩
    simp [env, undo_branch]
  have hu : conj (χ t) * χ t = 1 := (mul_comm _ _).trans (χ_unit t)
  apply Prod.ext
  · simp only [recovered, he, inner_smul_left, inner_smul_right, starRingEnd_self_apply,
      ← mul_assoc (conj (χ t)) (χ t), hu, one_mul]
  ext a b
  simp [recovered, undo_branch, mul_mul_mul_comm (conj (χ t)) _ (χ t), hu]

/-- Simultaneous attainment with a binary environment fixed before the loss. -/
theorem attain : ∃ D : Receiver Bool, ∀ t,
    Fidelity (cyclic encoder t) 0 D ((2 + Real.sqrt 3) / 4) ∧
    Gap (cyclic encoder t) 0 D ((2 - Real.sqrt 3) / 4) ∧
    Diamond (cyclic encoder t) 0 D ((2 - Real.sqrt 3) / 2) := by
  obtain ⟨D, hf, hg, hd⟩ := TDCSG.Tiling.SpinReference.attain 0
  refine ⟨D.comp undo, fun t ↦ ⟨?_, ?_, ?_⟩⟩
  · intro R _ x hx
    rw [recovered_eq]
    exact hf _ x hx
  · intro R _ X hX
    rw [recovered_eq]
    exact hg _ X hX
  intro R _ X hX
  rw [recovered_eq]
  exact hd _ X hX

theorem optimal_fidelity :
    IsGreatest {d | Possible @Fidelity d} ((2 + Real.sqrt 3) / 4) := by
  obtain ⟨D, h⟩ := attain
  refine ⟨⟨encoder, isCode, Bool, inferInstance, D, fun t ↦ (h t).1⟩, ?_⟩
  rintro d ⟨V, hc, B, _, E, hE⟩
  obtain ⟨t, ht⟩ := obstruction hc
  exact (hE t).bell_bound.trans (ht B E)

theorem optimal_gap : IsLeast {d | Possible @Gap d} ((2 - Real.sqrt 3) / 4) := by
  obtain ⟨D, h⟩ := attain
  refine ⟨⟨encoder, isCode, Bool, inferInstance, D, fun t ↦ (h t).2.1⟩, ?_⟩
  rintro d ⟨V, hc, B, _, E, hE⟩
  obtain ⟨t, ht⟩ := obstruction hc
  linarith [(hE t).bell_bound, ht B E]

theorem optimal_diamond : IsLeast {d | Possible @Diamond d} ((2 - Real.sqrt 3) / 2) := by
  obtain ⟨D, h⟩ := attain
  refine ⟨⟨encoder, isCode, Bool, inferInstance, D, fun t ↦ (h t).2.2⟩, ?_⟩
  rintro d ⟨V, hc, B, _, E, hE⟩
  obtain ⟨t, ht⟩ := obstruction hc
  linarith [(hE t).bell_bound (cyclic_isCode hc t), ht B E]

end TDCSG.Walls.HiddenSpin

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.SpinFlipDecoder
public import TDCSG.Tiling.SpinFlipScalar
public import TDCSG.Tiling.SpinFlipExample

/-! # Optimal Bell overlap under one known loss among three qubits -/

@[expose] public noncomputable section

open scoped ComplexConjugate InnerProductSpace
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower

namespace TDCSG.Tiling.SpinFlip

variable {V : Fin 2 → Word 3 → ℂ} {B : Type} [Fintype B] {t : Fin 3}

private theorem threshold (d q : ℝ) (hd : 0 ≤ d)
    (hf : (2 + Real.sqrt 3) / 4 ≤ d ^ 2 / 4)
    (hb : 2 * (4 * (d ^ 2 / 4)) ≤ Real.sqrt 2 * q * d) :
    Real.sqrt 2 * (1 + Real.sqrt 3) ≤ 2 * d ∧ 2 * d ≤ Real.sqrt 2 * q := by
  have hd' : 0 < d := by nlinarith [Real.sqrt_nonneg 3]
  constructor
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  exact (mul_le_mul_iff_left₀ hd').mp (by linarith)

/-- Above the leakage threshold the proposed overlap is only possible with equality
in both constraints. -/
theorem at_threshold (hc : IsCode V) (ht : 1 / 6 ≤ leak V t)
    (D : Decoder (Fin 2) ({j : Fin 3 // j ∉ ({t} : Finset _)} → Bool) B)
    (hf : (2 + Real.sqrt 3) / 4 ≤ bell V t D) :
    leak V t = 1 / 6 ∧ bell V t D = (2 + Real.sqrt 3) / 4 := by
  obtain ⟨x, hx, hs, hm, hb⟩ := decoder_bound V t D hc
  obtain ⟨h₁, h₂⟩ := threshold _ (∑ i, Real.sqrt (x i)) (norm_nonneg _) hf hb
  have he := moment_le (by simp [Index]) x hx hs
    ((mul_le_mul_iff_right₀ (by positivity : 0 < Real.sqrt 2)).mp (h₁.trans h₂)) (by linarith)
  rw [he.2] at h₂
  have h := congrArg (fun r : ℝ ↦ r ^ 2) (le_antisymm h₁ h₂)
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at h
  unfold bell
  exact ⟨by linarith [he.1], by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]⟩

/-- Choose the lost site after the encoder, before choosing any recovery operation. -/
theorem worst_site (hc : IsCode V) :
    ∃ t, ∀ (B : Type) [Fintype B]
      (D : Decoder (Fin 2) ({j : Fin 3 // j ∉ ({t} : Finset _)} → Bool) B),
      bell V t D ≤ (2 + Real.sqrt 3) / 4 := by
  obtain ⟨t, ht⟩ := exists_leak hc
  refine ⟨t, fun B _ D ↦ le_of_not_gt fun h ↦ ?_⟩
  exact h.ne (at_threshold hc ht D h.le).2.symm

/-- Every known loss admits its own isometry and finite environment. -/
def Guarantees (V : Fin 2 → Word 3 → ℂ) (q : ℝ) : Prop :=
  ∀ t, ∃ (B : Type) (_ : Fintype B)
    (D : Decoder (Fin 2) ({j : Fin 3 // j ∉ ({t} : Finset _)} → Bool) B), q ≤ bell V t D

/-- Every code attaining the optimum has the same leakage at all three sites. -/
theorem optimal_leak (hc : IsCode V) (h : Guarantees V ((2 + Real.sqrt 3) / 4)) (t : Fin 3) :
    leak V t = 1 / 6 := by
  have hu (i : Fin 3) : leak V i ≤ 1 / 6 := by
    obtain ⟨B, _, D, hd⟩ := h i
    exact le_of_not_gt fun hi ↦ hi.ne (at_threshold hc hi.le D hd).1.symm
  have hs := shadow hc
  rw [Fin.sum_univ_three] at hs
  fin_cases t <;> simp <;> linarith [hu 0, hu 1, hu 2]

/-- The worst-site guarantee has an actual maximum. The six masked switch words
suffice even when competing against the full three-qubit register. -/
theorem optimal : IsGreatest {q | ∃ V, IsCode V ∧ Guarantees V q}
    ((2 + Real.sqrt 3) / 4) := by
  refine ⟨⟨sixWordCode, sixWordCode_isCode, fun t ↦ ?_⟩, ?_⟩
  · obtain ⟨D, hD⟩ := sixWordCode_bell t
    exact ⟨Bool, inferInstance, D, hD.ge⟩
  rintro q ⟨W, hc, h⟩
  obtain ⟨t, ht⟩ := worst_site hc
  obtain ⟨B, _, D, hD⟩ := h t
  exact hD.trans (ht B D)

end TDCSG.Tiling.SpinFlip

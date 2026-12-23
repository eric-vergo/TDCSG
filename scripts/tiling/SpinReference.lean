/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Reference tests through the public library -/

noncomputable section

open scoped ComplexOrder
open TDCSG.Tiling.Distance TDCSG.Tiling.SpinFlip TDCSG.Tiling.SpinReference

namespace TDCSG.Tiling.SpinReferenceCheck

variable {R B : Type} [Fintype R] [Fintype B] {t : Fin 3}

theorem scores :
    IsGreatest {q | Achievable @Fidelity q} ((2 + Real.sqrt 3) / 4) ∧
    IsLeast {q | Achievable @Gap q} ((2 - Real.sqrt 3) / 4) ∧
    IsLeast {q | Achievable @Diamond q} ((2 - Real.sqrt 3) / 2) :=
  ⟨optimal_fidelity, optimal_gap, optimal_diamond⟩

/-- A normalized Bell pair realizes the gap, with failure counted as rejection. -/
theorem bell_gap (t : Fin 3) : ∃ D : Decoder (Fin 2) (Kept t) Bool,
    let X := dyad pairState pairState
    State X ∧ Effect (project pairState) ∧
      (project pairState (ideal t X - recovered sixWordCode t D X).1).re =
        (2 - Real.sqrt 3) / 4 := by
  obtain ⟨D, hD⟩ := sixWord_pauli t
  refine ⟨D, pure_state pairState_norm, project_effect pairState_norm, ?_⟩
  simp only [Prod.fst_sub, ideal, map_sub, project_self pairState_norm,
    Complex.sub_re, Complex.one_re, hD.sharp]
  ring

/-- Arbitrary mixed inputs, tested by arbitrary effects on the two sectors. -/
theorem density_gap {D : Decoder (Fin 2) (Kept t) Bool} (hD : PauliError t D)
    (X : Op (Fin 2 × R)) (hp : X.PosSemidef) (ht : X.trace = 1)
    (f : Op (Fin 2 × R) →ₗ[ℂ] ℂ) (g : Op (Kept t × R) →ₗ[ℂ] ℂ)
    (hf : Effect f) (hg : Effect g) :
    |(f (X - (recovered sixWordCode t D X).1) - g (recovered sixWordCode t D X).2).re| ≤
      (2 - Real.sqrt 3) / 4 := by
  simpa only [Prod.fst_sub, Prod.snd_sub, ideal, zero_sub, map_neg, ← sub_eq_add_neg] using
    hD.gap R X (state_iff.mpr ⟨hp, ht⟩) f g hf hg

/-- The two vectors in the dyad need not be equal or even parallel. -/
theorem off_diagonal {D : Decoder (Fin 2) (Kept t) Bool} (hD : PauliError t D)
    (x y : Vec (Fin 2 × R)) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (W : Op (Fin 2 × R)) (hW : ∀ z : Vec (Fin 2 × R), ‖applyOp W z‖ ≤ ‖z‖) :
    ‖((dyad x y - (recovered sixWordCode t D (dyad x y)).1) * W).trace‖ ≤
      (2 - Real.sqrt 3) / 2 := by
  have h : TraceBall (dyad x y) := fun _ hf ↦ by simpa [hx, hy] using hf x y
  have hh := hD.diamond R _ h _ 0 ((contractive_pairing_iff W).mpr hW)
    (fun z w ↦ by simp; positivity)
  rw [LinearMap.zero_apply, add_zero] at hh
  exact hh

/-- An empty environment routes everything to failure. The two error scales
give the respective lower bounds one and two. -/
theorem failure (V : Code) (hc : IsCode V) (t : Fin 3) :
    ∃ D : Decoder (Fin 2) (Kept t) Empty,
      (recovered V t D (dyad pairState pairState)).2.trace = 1 ∧
      ∀ d, (Gap V t D d → 1 ≤ d) ∧ (Diamond V t D d → 2 ≤ d) := by
  let D : Decoder (Fin 2) (Kept t) Empty :=
    { toFun := fun x ↦ WithLp.toLp 2 (x, 0)
      map_add' := fun x y ↦ by apply WithLp.ofLp_injective; simp
      map_smul' := fun c x ↦ by apply WithLp.ofLp_injective; simp
      norm_map' := fun x ↦ by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        simp }
  have hb : bell V t D = 0 := by simp [bell, EuclideanSpace.norm_sq_eq]
  refine ⟨D, ?_, fun d ↦ ⟨fun h ↦ by simpa [hb] using h.bell_bound,
    fun h ↦ by simpa [hb] using h.bell_bound hc⟩⟩
  have he : (recovered V t D (dyad pairState pairState)).1 = 0 := by
    ext
    simp [recovered, PiLp.inner_apply]
  have ht := recovered_trace hc D (dyad pairState pairState)
  rw [he, Matrix.trace_zero, zero_add, (state_iff.mp (pure_state pairState_norm)).2] at ht
  exact ht

#print axioms scores
#print axioms bell_gap
#print axioms density_gap
#print axioms off_diagonal
#print axioms failure
#print axioms state_iff
#print axioms traceBall_iff
#print axioms effect_pairing_iff
#print axioms recovered_pos
#print axioms recovered_trace
#print axioms sixWord_pauli
#print axioms attain
#print axioms obstruction
#print axioms rigidity
#print axioms optimal_fidelity
#print axioms optimal_gap
#print axioms optimal_diamond

end TDCSG.Tiling.SpinReferenceCheck

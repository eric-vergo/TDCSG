/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.SpinFlip

/-! # Reference tests for known one-site loss -/

@[expose] public noncomputable section

open scoped ComplexConjugate InnerProductSpace
open TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower TDCSG.Tiling.SpinFlip

namespace TDCSG.Tiling.SpinReference

abbrev Code := Fin 2 → Word 3 → ℂ
abbrev Kept (t : Fin 3) := {j : Fin 3 // j ∉ ({t} : Finset _)} → Bool
abbrev Op (I : Type) := Matrix I I ℂ
abbrev Vec (I : Type) [Fintype I] := EuclideanSpace ℂ I
abbrev Output (t : Fin 3) (R : Type) := Op (Fin 2 × R) × Op (Kept t × R)

variable {I R B : Type} [Fintype I] [Fintype R] [Fintype B] {t : Fin 3}

/-- The outer product |x⟩⟨y|. -/
def dyad (x y : Vec I) : Op I := Matrix.of fun i j ↦ x i * conj (y j)

/-- Positive matrices of trace one in finite ensemble form, absorbing the weights. -/
def State (X : Op I) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (x : J → Vec I), ∑ j, ‖x j‖ ^ 2 = 1 ∧
    X = ∑ j, dyad (x j) (x j)

/-- A two-outcome test on one sector. -/
def Effect (f : Op I →ₗ[ℂ] ℂ) : Prop :=
  ∀ x : Vec I, (f (dyad x x)).re ∈ Set.Icc 0 (‖x‖ ^ 2)

/-- Dual operator-norm ball, tested on all pairs of vectors. -/
def Contractive (f : Op I →ₗ[ℂ] ℂ) : Prop :=
  ∀ x y : Vec I, ‖f (dyad x y)‖ ≤ ‖x‖ * ‖y‖

/-- Trace-norm ball by duality. -/
def TraceBall (X : Op I) : Prop :=
  ∀ f, Contractive f → ‖f X‖ ≤ 1

/-- The pure-state test. -/
def project (x : Vec I) : Op I →ₗ[ℂ] ℂ where
  toFun X := ∑ i, ∑ j, conj (x i) * X i j * x j
  map_add' _ _ := by simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum, mul_left_comm, mul_assoc]

/-- Ideal transmission with zero failure. -/
def ideal (t : Fin 3) (X : Op (Fin 2 × R)) : Output t R := (X, 0)

/-- Discard the erased site, decode, record the success flag and discard the decoder
environment on success. On failure retain the whole failure register. -/
def recovered (V : Code) (t : Fin 3) (D : Decoder (Fin 2) (Kept t) B)
    (X : Op (Fin 2 × R)) : Output t R :=
  (Matrix.of fun a b ↦ ∑ i, ∑ j, X (i, a.2) (j, b.2) *
      ⟪env D (branch V {t}) j b.1, env D (branch V {t}) i a.1⟫_ℂ,
    Matrix.of fun a b ↦ ∑ i, ∑ j, X (i, a.2) (j, b.2) *
      ∑ e, (D (WithLp.toLp 2 (branch V {t} i e))).fst a.1 *
        conj ((D (WithLp.toLp 2 (branch V {t} j e))).fst b.1))

/-- Squared overlap with the entire pure input including the spectator. -/
def Fidelity (V : Code) (t : Fin 3) (D : Decoder (Fin 2) (Kept t) B) (q : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] (x : Vec (Fin 2 × R)), ‖x‖ = 1 →
    q ≤ (project x (recovered V t D (dyad x x)).1).re

/-- Absolute probability gap, with arbitrary finite spectators and binary effects. -/
def Gap (V : Code) (t : Fin 3) (D : Decoder (Fin 2) (Kept t) B) (d : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] (X : Op (Fin 2 × R)), State X →
    ∀ f g, Effect f → Effect g →
      |(f ((ideal t X - recovered V t D X).1) + g ((ideal t X - recovered V t D X).2)).re| ≤ d

/-- Full completely bounded trace-norm bound in dual form, including non-Hermitian inputs. -/
def Diamond (V : Code) (t : Fin 3) (D : Decoder (Fin 2) (Kept t) B) (d : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] (X : Op (Fin 2 × R)), TraceBall X →
    ∀ f g, Contractive f → Contractive g →
      ‖f ((ideal t X - recovered V t D X).1) + g ((ideal t X - recovered V t D X).2)‖ ≤ d

/-- The decoder depends on the loss but precedes the input and test. -/
def Achievable (P : {B : Type} → [Fintype B] → Code → (t : Fin 3) →
    Decoder (Fin 2) (Kept t) B → ℝ → Prop) (q : ℝ) : Prop :=
  ∃ V, IsCode V ∧ ∀ t, ∃ (B : Type) (_ : Fintype B)
    (D : Decoder (Fin 2) (Kept t) B), P V t D q

theorem pure_state {x : Vec I} (hx : ‖x‖ = 1) : State (dyad x x) :=
  ⟨Unit, inferInstance, fun _ ↦ x, by simp [hx], by simp⟩

theorem State.test {X : Op I} (h : State X) {f : Op I →ₗ[ℂ] ℂ} (hf : Effect f) :
    (f X).re ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨J, _, x, hs, rfl⟩ := h
  rw [map_sum, Complex.re_sum]
  exact ⟨Finset.sum_nonneg fun j _ ↦ (hf (x j)).1,
    hs ▸ Finset.sum_le_sum fun j _ ↦ (hf (x j)).2⟩

theorem pure_traceBall {x : Vec I} (hx : ‖x‖ = 1) : TraceBall (dyad x x) :=
  fun _ hf ↦ by simpa [hx] using hf x x

theorem project_dyad (x y z : Vec I) :
    project x (dyad y z) = ⟪x, y⟫_ℂ * ⟪z, x⟫_ℂ := by
  simp only [project, LinearMap.coe_mk, AddHom.coe_mk, dyad, Matrix.of_apply, PiLp.inner_apply,
    RCLike.inner_apply,
    Finset.mul_sum, mul_left_comm, mul_comm]
  rw [Finset.sum_comm]

theorem project_self {x : Vec I} (hx : ‖x‖ = 1) : project x (dyad x x) = 1 := by
  simp [project_dyad, inner_self_eq_norm_sq_to_K, hx]

theorem project_effect {x : Vec I} (hx : ‖x‖ = 1) : Effect (project x) := by
  intro y
  rw [project_dyad, ← inner_conj_symm x y, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  exact ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _)
    (by simpa [hx] using norm_inner_le_norm (𝕜 := ℂ) y x) 2⟩

theorem trace_dyad (x y : Vec I) : (dyad x y).trace = ⟪y, x⟫_ℂ := by
  simp [dyad, Matrix.trace, PiLp.inner_apply, RCLike.inner_apply]

end TDCSG.Tiling.SpinReference

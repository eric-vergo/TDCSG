/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.SpinReferenceChannel

/-! # One Pauli decomposition for all reference tests -/

@[expose] public noncomputable section

open scoped ComplexConjugate InnerProductSpace
open TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower TDCSG.Tiling.SpinFlip

namespace TDCSG.Tiling.SpinReference

variable {R : Type} [Fintype R] {t : Fin 3}

def phase (b : Bool) (i : Fin 2) : ℂ :=
  if b ∧ i = 1 then -1 else 1

def shift (a : Bool) (i : Fin 2) : Fin 2 := if a then 1 - i else i

private def act (a b : Bool) (x : Vec (Fin 2 × R)) : Vec (Fin 2 × R) :=
  WithLp.toLp 2 fun p ↦ phase b p.1 * x (shift a p.1, p.2)

private theorem act_norm (a b : Bool) (x : Vec (Fin 2 × R)) : ‖act a b x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  cases a <;> cases b <;> simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    Fin.sum_univ_two, act, phase, shift, add_comm]

/-- Conjugate by Z^b X^a on the first register. -/
def pauli (a b : Bool) : Op (Fin 2 × R) →ₗ[ℂ] Op (Fin 2 × R) where
  toFun X := Matrix.of fun p q ↦ phase b p.1 * X (shift a p.1, p.2) (shift a q.1, q.2) *
    conj (phase b q.1)
  map_add' _ _ := by ext; simp [mul_add, add_mul]
  map_smul' _ _ := by ext; simp [mul_assoc, mul_left_comm]

private theorem pauli_dyad (a b : Bool) (x y : Vec (Fin 2 × R)) :
    pauli a b (dyad x y) = dyad (act a b x) (act a b y) := by
  ext
  simp [pauli, dyad, act, mul_assoc, mul_left_comm, mul_comm]

theorem State.pauli_map {X : Op (Fin 2 × R)} (h : State X) (a b : Bool) :
    State (pauli a b X) := by
  obtain ⟨J, _, x, hs, rfl⟩ := h
  exact ⟨J, inferInstance, fun j ↦ act a b (x j), by simpa only [act_norm] using hs,
    by simp only [map_sum, pauli_dyad]⟩

theorem TraceBall.pauli_map {X : Op (Fin 2 × R)} (h : TraceBall X) (a b : Bool) :
    TraceBall (pauli a b X) := by
  intro f hf
  apply h (f.comp (pauli a b))
  intro x y
  rw [LinearMap.comp_apply, pauli_dyad]
  simpa only [act_norm] using hf (act a b x) (act a b y)

/-- Mass of each nonidentity Pauli. -/
def weight : ℝ := (2 - Real.sqrt 3) / 12

theorem weight_nonneg : 0 ≤ weight := by
  unfold weight
  have hs : Real.sqrt 3 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith

/-- Identity minus the recovered map, on arbitrary matrices. -/
def PauliError (t : Fin 3) (D : Decoder (Fin 2) (Kept t) Bool) : Prop :=
  ∀ (R : Type) (X : Op (Fin 2 × R)),
    ideal t X - recovered sixWordCode t D X =
      ((weight : ℂ) • ((X - pauli true false X) + (X - pauli false true X) +
        (X - pauli true true X)), 0)

theorem sixWord_pauli (t : Fin 3) : ∃ D, PauliError t D := by
  obtain ⟨D, hf, -, hm⟩ := channel t
  refine ⟨D, fun R X ↦ Prod.ext ?_ ?_⟩
  · ext ⟨k, r⟩ ⟨l, s⟩
    fin_cases k <;> fin_cases l <;>
      simp [ideal, recovered, pauli, weight, shift, phase, Fin.sum_univ_two, hm] <;> ring
  · ext
    simp [ideal, recovered, hf]

variable {D : Decoder (Fin 2) (Kept t) Bool}

theorem PauliError.gap (h : PauliError t D) : Gap sixWordCode t D ((2 - Real.sqrt 3) / 4) := by
  intro R _ X hX f g hf _
  have he (a b : Bool) : |(f (X - pauli a b X)).re| ≤ 1 := by
    rw [map_sub, Complex.sub_re, abs_le]
    obtain ⟨h₁, h₂⟩ := hX.test hf
    obtain ⟨h₃, h₄⟩ := (hX.pauli_map a b).test hf
    constructor <;> linarith
  rw [h]
  simp only [map_zero, add_zero, map_smul, smul_eq_mul, map_add, Complex.re_ofReal_mul,
    Complex.add_re, abs_mul, abs_of_nonneg weight_nonneg]
  have hu := he true false
  have hv := he false true
  have hw := he true true
  rw [abs_le] at hu hv hw
  apply le_trans (b := weight * 3)
  · apply mul_le_mul_of_nonneg_left _ weight_nonneg
    rw [abs_le]
    constructor <;> linarith
  unfold weight
  linarith

theorem PauliError.diamond (h : PauliError t D) :
    Diamond sixWordCode t D ((2 - Real.sqrt 3) / 2) := by
  intro R _ X hX f g hf _
  have he (a b : Bool) : ‖f (X - pauli a b X)‖ ≤ 2 := by
    rw [map_sub]
    exact (norm_sub_le _ _).trans
      (by linarith [hX f hf, hX.pauli_map a b f hf])
  rw [h]
  simp only [map_zero, add_zero, map_smul, smul_eq_mul, map_add, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg weight_nonneg]
  apply le_trans (b := weight * 6)
  · apply mul_le_mul_of_nonneg_left _ weight_nonneg
    apply (norm_add_le _ _).trans
    apply (add_le_add_left (norm_add_le _ _) _).trans
    linarith [he true false, he false true, he true true]
  unfold weight
  linarith

theorem Gap.fidelity {B : Type} [Fintype B] {V : Code} {E : Decoder (Fin 2) (Kept t) B}
    {d : ℝ} (h : Gap V t E d) : Fidelity V t E (1 - d) := by
  intro R _ x hx
  have hh := h _ _ (pure_state hx) _ 0 (project_effect hx) (fun y ↦ ⟨le_rfl, sq_nonneg ‖y‖⟩)
  simp only [Prod.fst_sub, ideal, map_sub, project_self hx, LinearMap.zero_apply,
    add_zero, Complex.sub_re, Complex.one_re] at hh
  linarith [(abs_le.mp hh).2]

theorem PauliError.fidelity (h : PauliError t D) :
    Fidelity sixWordCode t D ((2 + Real.sqrt 3) / 4) := by
  rw [show (2 + Real.sqrt 3) / 4 = 1 - (2 - Real.sqrt 3) / 4 by ring]
  exact h.gap.fidelity

end TDCSG.Tiling.SpinReference

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.ForMathlib.PermutationWires
import all TDCSG.ForMathlib.PermutationWires
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Entanglement of permutation wires

For disjoint sides and c directed crossings, the trace-normalized left Gram matrix ρ
has trace one, satisfies ρ² = 2⁻ᶜ ρ and has Rényi-2 entropy c bits.
The count includes both directions. Internal edges, including loops, contribute
only to the squared norm of the state.
-/

open Matrix

noncomputable section

namespace TDCSG.PermutationWires

variable {X : Type*} [DecidableEq X] {f : Equiv.Perm X} {A B : Finset X}

/-- Read out the independent bits on the edges internal to one side. -/
private def internal (f : Equiv.Perm X) (u : Configuration A) (x : crossingSources f A A) :
    Bool := (u ⟨x, (mem_crossingSources.mp x.property).1⟩).2

private def writeBits (s : CutAddress f A B) (t : crossingSources f A A → Bool) (x : X) :
    Bool :=
  if h : x ∈ crossingSources f A A then t ⟨x, h⟩ else bitsBySource s x

private def encode (s : CutAddress f A B) (t : crossingSources f A A → Bool) :
    Configuration A :=
  configurationOfBits f (writeBits s t) A

private theorem read_encode (s : CutAddress f A B) (t : crossingSources f A A → Bool) :
    internal f (encode s t) = t := by
  funext x
  simp only [internal, encode, configurationOfBits, writeBits, dite_eq_left x.property]

private theorem valid_encode (hAB : Disjoint A B) (s : CutAddress f A B)
    (t : crossingSources f A A → Bool) :
    localValid f B (encode s t) ∧ s = rowAddress f (encode s t) := by
  constructor
  · intro x hx hy
    by_cases h : x ∈ A <;> by_cases k : f x ∈ A <;>
      simp [portsAt, encode, configurationOfBits, writeBits, bitsBySource, h, k, hx, hy]
  · refine (rowAddress_configurationOfBits hAB s).symm.trans ?_
    apply Prod.ext <;> funext x
    · obtain ⟨hx, hy⟩ := mem_crossingSources.mp x.property
      simp [rowAddress, encode, configurationOfBits, writeBits, Finset.disjoint_left.mp hAB.symm hy]
    · obtain ⟨hx, hy⟩ := mem_crossingSources.mp x.property
      simp [rowAddress, encode, configurationOfBits, writeBits, Finset.disjoint_left.mp hAB.symm hx]

private theorem encode_read (hAB : Disjoint A B) (u : Configuration A)
    (hu : localValid f B u) :
    encode (rowAddress f (B := B) u) (internal f u) = u := by
  funext x
  have hx := x.property
  have hx' := Finset.disjoint_left.mp hAB hx
  apply Prod.ext
  · by_cases h : f.symm x ∈ A
    · have e := hu (f.symm x) (Finset.disjoint_left.mp hAB h) (by simpa)
      simp [portsAt, hx, h] at e
      simp [encode, configurationOfBits, writeBits, hx, h, internal, e]
    · by_cases k : f.symm x ∈ B
      · simp [encode, configurationOfBits, writeBits, bitsBySource, rowAddress, hx, h, k]
      · have e := hu (f.symm x) k (by simpa)
        simp [portsAt, hx, h] at e
        simp [encode, configurationOfBits, writeBits, bitsBySource, hx, h, k, e]
  · by_cases h : f x ∈ A
    · simp [encode, configurationOfBits, writeBits, hx, h, internal]
    · by_cases k : f x ∈ B
      · simp [encode, configurationOfBits, writeBits, bitsBySource, rowAddress, hx, h, k]
      · have e := hu x hx' k
        simp [portsAt, hx, h] at e
        simp [encode, configurationOfBits, writeBits, bitsBySource, hx, h, k, e.symm]

open Classical in
private theorem count_rows (hAB : Disjoint A B) (s : CutAddress f A B) :
    ∑ u : Configuration A, (if localValid f B u ∧ s = rowAddress f u then (1 : ℂ) else 0) =
      2 ^ (crossingSources f A A).card := by
  rw [← Finset.sum_filter]
  have e : ∑ _ : (crossingSources f A A → Bool), (1 : ℂ) =
      2 ^ (crossingSources f A A).card := by simp
  rw [← e]
  refine Finset.sum_bij' (fun u _ ↦ internal f u) (fun t _ ↦ encode s t)
    (fun _ _ ↦ Finset.mem_univ _) (fun t _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, valid_encode hAB s t⟩) ?_ (fun t _ ↦ read_encode s t) (fun _ _ ↦ rfl)
  intro u hu
  obtain ⟨hv, hs⟩ := (Finset.mem_filter.mp hu).2
  rw [hs, encode_read hAB u hv]

open Classical in
private def basisCols (f : Equiv.Perm X) (A B : Finset X) :
    Matrix (Configuration A) (CutAddress f A B) ℂ :=
  Matrix.of fun u s ↦ if localValid f B u ∧ s = rowAddress f u then 1 else 0

private theorem gram_cols (hAB : Disjoint A B) :
    (basisCols f A B)ᴴ * basisCols f A B =
      (2 ^ (crossingSources f A A).card : ℂ) • (1 : Matrix (CutAddress f A B) _ ℂ) := by
  classical
  ext s t
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : s = t
  · subst t
    simpa +contextual [basisCols, apply_ite star, ite_mul] using count_rows hAB s
  · simp only [ite_eq_right h, smul_zero]
    apply Finset.sum_eq_zero
    intro u _
    by_cases hs : s = rowAddress f u
    · simp [basisCols, show t ≠ rowAddress f u from fun he ↦ h (hs.trans he.symm)]
    · simp [basisCols, hs]

open Classical in
private def basisRows (f : Equiv.Perm X) (A B : Finset X) :
    Matrix (CutAddress f A B) (Configuration B) ℂ :=
  Matrix.of fun s v ↦ if localValid f A v ∧ s = colAddress f v then 1 else 0

private theorem gram_rows (hAB : Disjoint A B) :
    basisRows f A B * (basisRows f A B)ᴴ =
      (2 ^ (crossingSources f B B).card : ℂ) • (1 : Matrix (CutAddress f A B) _ ℂ) := by
  classical
  ext s t
  have e := congrArg (fun M : Matrix (CutAddress f B A) _ ℂ ↦ M s.swap t.swap)
    (gram_cols (f := f) hAB.symm)
  simpa [Matrix.mul_apply, basisCols, basisRows, Matrix.one_apply, colAddress,
    ← Prod.swap_eq_iff_eq_swap, apply_ite star] using e


@[expose] public section

/-- The number of directed crossing edges. -/
def crossings (f : Equiv.Perm X) (A B : Finset X) : ℕ :=
  (crossingSources f A B).card + (crossingSources f B A).card

/-- The number of free bits off the cut. -/
def internalEdges (f : Equiv.Perm X) (A B : Finset X) : ℕ :=
  (crossingSources f A A).card + (crossingSources f B B).card

/-- The left reduced state, with the squared norm of the coefficient matrix divided out. -/
def reduced {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) : Matrix ι ι ℂ :=
  (M * Mᴴ).trace⁻¹ • (M * Mᴴ)

/-- Rényi entropy of order two in bits, evaluated on the left reduced state. -/
def renyiTwo {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) : ℝ :=
  -Real.logb 2 ((reduced M * reduced M).trace.re)

/-- Every free bit doubles the squared norm. -/
theorem trace_tensor_mul_adjoint (f : Equiv.Perm X) (hAB : Disjoint A B) :
    (tensor f A B * (tensor f A B)ᴴ).trace =
      (2 : ℂ) ^ internalEdges f A B * 2 ^ crossings f A B := by
  have e : tensor f A B = basisCols f A B * basisRows f A B := tensor_eq_mul f hAB
  rw [e, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (basisCols _ _ _), gram_rows hAB,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, trace_smul, trace_mul_comm,
    gram_cols hAB, trace_smul, trace_one]
  simp [CutAddress, internalEdges, crossings, pow_add, mul_assoc, mul_left_comm, mul_comm]

theorem tensor_mul_adjoint_mul (f : Equiv.Perm X) (hAB : Disjoint A B) :
    tensor f A B * (tensor f A B)ᴴ * tensor f A B =
      (2 ^ internalEdges f A B : ℂ) • tensor f A B := by
  have e : tensor f A B = basisCols f A B * basisRows f A B := tensor_eq_mul f hAB
  rw [e, conjTranspose_mul, ← Matrix.mul_assoc _ (basisRows _ _ _)ᴴ,
    Matrix.mul_assoc (basisCols _ _ _), gram_rows hAB,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc _ (basisCols _ _ _), gram_cols hAB, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, smul_smul, mul_comm, internalEdges, pow_add]

theorem trace_reduced_tensor (f : Equiv.Perm X) (hAB : Disjoint A B) :
    (reduced (tensor f A B)).trace = 1 := by
  rw [reduced, trace_smul, smul_eq_mul, trace_tensor_mul_adjoint f hAB,
    inv_mul_cancel₀ (by norm_num)]

/-- The column space of the coefficient matrix is a single eigenspace. -/
theorem reduced_tensor_mul (f : Equiv.Perm X) (hAB : Disjoint A B) :
    reduced (tensor f A B) * tensor f A B =
      ((2 : ℂ) ^ crossings f A B)⁻¹ • tensor f A B := by
  rw [reduced, Matrix.smul_mul, tensor_mul_adjoint_mul f hAB, smul_smul,
    trace_tensor_mul_adjoint f hAB, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ (by norm_num),
    mul_one]

/-- Flat spectrum in operator form. The only possible nonzero eigenvalue is 2⁻ᶜ. -/
theorem reduced_tensor_sq (f : Equiv.Perm X) (hAB : Disjoint A B) :
    reduced (tensor f A B) * reduced (tensor f A B) =
      ((2 : ℂ) ^ crossings f A B)⁻¹ • reduced (tensor f A B) := by
  conv_lhs => rhs; unfold reduced
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, reduced_tensor_mul f hAB, Matrix.smul_mul, smul_comm]
  rfl

theorem adjoint_reduced_tensor (f : Equiv.Perm X) (hAB : Disjoint A B) :
    (reduced (tensor f A B))ᴴ = reduced (tensor f A B) := by
  rw [reduced, trace_tensor_mul_adjoint f hAB, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_conjTranspose]
  simp

/-- The eigenspace for the flat weight is exactly the image of the reduced state. -/
theorem reduced_tensor_eigenspace (f : Equiv.Perm X) (hAB : Disjoint A B)
    (v : Configuration A → ℂ) :
    reduced (tensor f A B) *ᵥ v = ((2 : ℂ) ^ crossings f A B)⁻¹ • v ↔
      v ∈ LinearMap.range (reduced (tensor f A B)).mulVecLin := by
  constructor
  · intro hv
    refine ⟨(2 ^ crossings f A B : ℂ) • v, ?_⟩
    rw [mulVecLin_apply, mulVec_smul, hv, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
  · rintro ⟨w, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, reduced_tensor_sq f hAB, smul_mulVec]

/-- Exact multiplicity of the nonzero part of the reduced state. -/
theorem rank_reduced_tensor (f : Equiv.Perm X) (hAB : Disjoint A B) :
    (reduced (tensor f A B)).rank = 2 ^ crossings f A B := by
  change _ = 2 ^ ((crossingSources f A B).card + (crossingSources f B A).card)
  rw [← rank_tensor_eq f hAB]
  apply le_antisymm
  · unfold reduced
    rw [← Matrix.mul_smul]
    exact Matrix.rank_mul_le_left _ _
  · have h : reduced (tensor f A B) * ((2 ^ crossings f A B : ℂ) • tensor f A B) =
        tensor f A B := by
      rw [Matrix.mul_smul, reduced_tensor_mul f hAB, smul_smul,
        mul_inv_cancel₀ (by norm_num), one_smul]
    conv_lhs => rw [← h]
    exact Matrix.rank_mul_le_left (reduced (tensor f A B))
      ((2 ^ crossings f A B : ℂ) • tensor f A B)

/-- One ebit per directed crossing, for every disjoint pair of finite sides. -/
theorem renyiTwo_tensor (f : Equiv.Perm X) (hAB : Disjoint A B) :
    renyiTwo (tensor f A B) = crossings f A B := by
  rw [renyiTwo, reduced_tensor_sq f hAB, trace_smul, trace_reduced_tensor f hAB, smul_eq_mul,
    mul_one, show ((2 : ℂ) ^ crossings f A B)⁻¹ = ((↑((2 : ℝ) ^ crossings f A B)⁻¹) : ℂ)
      from by push_cast; rfl,
    Complex.ofReal_re, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    mul_one, neg_neg]

end

end TDCSG.PermutationWires

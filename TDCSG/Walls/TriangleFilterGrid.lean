/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Finite Parseval for a square of lattice frequencies
-/

@[expose] public section

namespace TDCSG.Walls.TriangleFilter

open Finset AddMonoidAlgebra
open scoped ComplexConjugate

noncomputable section

abbrev Index := ℤ × ℤ
abbrev Poly := AddMonoidAlgebra ℂ Index

/-- A square containing the support, measured in lattice coordinates. -/
def box (r : ℕ) : Finset Index := Icc (-(r : ℤ)) r ×ˢ Icc (-(r : ℤ)) r

def Inside (P : Poly) (r : ℕ) : Prop := P.coeff.support ⊆ box r

def ev (X Y : ℂ) (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) : Poly →ₐ[ℂ] ℂ :=
  lift ℂ ℂ Index {
    toFun := fun i ↦ X ^ i.toAdd.1 * Y ^ i.toAdd.2
    map_one' := by simp
    map_mul' := by
      have hx : X ≠ 0 := norm_ne_zero_iff.mp (hX ▸ one_ne_zero)
      have hy : Y ≠ 0 := norm_ne_zero_iff.mp (hY ▸ one_ne_zero)
      intros
      simp [zpow_add₀ hx, zpow_add₀ hy]
      ring }

def root (L j : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / L) ^ j

theorem norm_root {L : ℕ} (hL : 0 < L) (j : ℕ) : ‖root L j‖ = 1 := by
  rw [root, norm_pow, (Complex.isPrimitiveRoot_exp L hL.ne').norm'_eq_one hL.ne', one_pow]

def grid (L : ℕ) := range L ×ˢ range L

def sample {L : ℕ} (hL : 0 < L) (j : ℕ × ℕ) : Poly →ₐ[ℂ] ℂ :=
  ev (root L j.1) (root L j.2) (norm_root hL _) (norm_root hL _)

private theorem recover {ι κ : Type} [DecidableEq ι] (s : Finset ι) (t : Finset κ)
    (A : ι → κ → ℂ) (D : ℝ)
    (ha : ∀ i ∈ s, ∀ k ∈ s, ∑ j ∈ t, A i j * conj (A k j) = if i = k then (D : ℂ) else (0 : ℂ))
    (c : ι → ℂ) {k : ι} (hk : k ∈ s) :
    ∑ j ∈ t, (∑ i ∈ s, c i * A i j) * conj (A k j) = c k * D := by
  simp only [sum_mul, mul_assoc]
  rw [sum_comm, sum_eq_single_of_mem k hk]
  · rw [← mul_sum, ha k hk k hk, ite_eq_left rfl]
  · intro i hi hne
    rw [← mul_sum, ha i hi k hk, ite_eq_right hne, mul_zero]

private theorem energy {ι κ : Type} [DecidableEq ι] (s : Finset ι) (t : Finset κ)
    (A : ι → κ → ℂ) (D : ℝ)
    (ha : ∀ i ∈ s, ∀ k ∈ s, ∑ j ∈ t, A i j * conj (A k j) = if i = k then (D : ℂ) else (0 : ℂ))
    (c : ι → ℂ) :
    ∑ j ∈ t, ‖∑ i ∈ s, c i * A i j‖ ^ 2 = (∑ i ∈ s, ‖c i‖ ^ 2) * D := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj]
  simp only [map_sum, map_mul, mul_sum]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [← mul_right_comm, ← recover s t A D ha c hk, sum_mul]
  exact sum_congr rfl fun j _ ↦ by ring

private theorem orthogonal {L : ℕ} (hL : 0 < L) {i k : ℤ}
    (hd : (i - k).natAbs < L) :
    ∑ j ∈ range L, (root L j) ^ i * conj (root L j ^ k) = if i = k then (L : ℂ) else (0 : ℂ) := by
  let z := Complex.exp (2 * Real.pi * Complex.I / L)
  have hz : IsPrimitiveRoot z L := Complex.isPrimitiveRoot_exp L hL.ne'
  have h (j : ℕ) : root L j ^ i * conj (root L j ^ k) = (z ^ (i - k)) ^ j := by
    have hj := norm_root hL j
    have hj' : root L j ≠ 0 := norm_ne_zero_iff.mp (hj ▸ one_ne_zero)
    rw [← Complex.inv_eq_conj (by rw [norm_zpow, hj, one_zpow]), ← div_eq_mul_inv,
      ← zpow_sub₀ hj']
    change (z ^ j) ^ (i - k) = _
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  simp only [h]
  split
  · next e => simp [e]
  · next e =>
    have hne : z ^ (i - k) ≠ 1 := by
      intro he
      exact e (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
        ((hz.zpow_eq_one_iff_dvd _).mp he) (by simpa using hd)))
    rw [geom_sum_eq hne, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      hz.pow_eq_one, one_zpow, sub_self, zero_div]

/-- The squared geometric sum has average at most its length. -/
theorem geometric {L n : ℕ} (hn : n ≤ L) (hL : 0 < L) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∑ j ∈ range L, ‖∑ k ∈ range n, (z * root L j) ^ k‖ ^ 2 ≤ (n : ℝ) * L := by
  have h := energy (range n) (range L) (fun k j ↦ root L j ^ k) L
    (by
      intro i hi k hk
      simpa using orthogonal hL (i := i) (k := k) (by
        simp only [mem_range] at hi hk
        omega)) (fun i ↦ z ^ i)
  simp only [mul_pow]
  rw [h]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa using sum_le_sum (s := range n) fun i _ ↦
    show ‖z ^ i‖ ^ 2 ≤ (1 : ℝ) by
      rw [norm_pow]
      exact pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) hz)

private def basis (L : ℕ) (i : Index) (j : ℕ × ℕ) :=
  root L j.1 ^ i.1 * root L j.2 ^ i.2

private theorem orthogonal₂ {L r : ℕ} (h : 2 * r < L) {P : Poly} (hp : Inside P r) :
    ∀ i ∈ P.coeff.support, ∀ k ∈ P.coeff.support,
      ∑ j ∈ grid L, basis L i j * conj (basis L k j) =
        if i = k then (((L : ℝ) ^ 2 : ℝ) : ℂ) else (0 : ℂ) := by
  intro i hi k hk
  have hi' := hp hi
  have hk' := hp hk
  simp only [box, mem_product, mem_Icc] at hi' hk'
  have hL : 0 < L := by omega
  rw [grid, sum_product]
  simp only [basis, map_mul, mul_mul_mul_comm (root L _ ^ i.1) (root L _ ^ i.2)
    (conj (root L _ ^ k.1))]
  rw [← sum_mul_sum, orthogonal hL (by omega), orthogonal hL (by omega)]
  by_cases h₁ : i.1 = k.1 <;> by_cases h₂ : i.2 = k.2 <;> simp [Prod.ext_iff, h₁, h₂, sq]

theorem parseval {L r : ℕ} (hL : 0 < L) (h : 2 * r < L) {P : Poly} (hp : Inside P r) :
    ∑ j ∈ grid L, ‖sample hL j P‖ ^ 2 =
      (∑ i ∈ P.coeff.support, ‖P.coeff i‖ ^ 2) * (L : ℝ) ^ 2 := by
  simpa [sample, ev, lift_apply, Finsupp.sum, basis] using
    energy _ _ _ _ (orthogonal₂ h hp) P.coeff

theorem coefficient {L r : ℕ} (hL : 0 < L) (h : 2 * r < L) {P : Poly} (hp : Inside P r)
    {k : Index} (hk : k ∈ P.coeff.support) :
    ‖P.coeff k‖ * (L : ℝ) ^ 2 ≤ ∑ j ∈ grid L, ‖sample hL j P‖ := by
  have he : ∑ j ∈ grid L, sample hL j P * conj (basis L k j) =
      P.coeff k * ((L : ℝ) ^ 2 : ℝ) := by
    simpa [sample, ev, lift_apply, Finsupp.sum, basis] using
      recover _ _ _ _ (orthogonal₂ h hp) P.coeff hk
  have ht := norm_sum_le (grid L) (fun j ↦ sample hL j P * conj (basis L k j))
  rw [he] at ht
  simpa [norm_mul, basis, norm_zpow, norm_root hL,
    Complex.norm_real, Real.norm_eq_abs] using ht

end

end TDCSG.Walls.TriangleFilter

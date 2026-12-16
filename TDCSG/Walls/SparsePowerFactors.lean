/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SparsePowerOrder

/-!
# Compact families of factorizations

Allow a constant linear factor to keep the parameter space compact when
a leading coefficient vanishes.
-/

open Polynomial Finset Filter Topology

namespace TDCSG.Walls.SparsePower

noncomputable section

/-- Unit sphere for the two coefficients of a linear polynomial. -/
public abbrev Factor := Metric.sphere (0 : ℂ × ℂ) 1

/-- The leading entry can vanish. -/
@[expose] public def lin (u : Factor) : ℂ[X] := C u.val.1 * X + C u.val.2

public theorem factor_norm (u : Factor) : max ‖u.val.1‖ ‖u.val.2‖ = 1 := by
  exact (dist_zero_right u.val).symm.trans (Metric.mem_sphere.mp u.property)

public theorem lin_ne (u : Factor) : lin u ≠ 0 := by
  intro h
  have h₀ := congrArg (fun p : ℂ[X] ↦ p.coeff 0) h
  have h₁ := congrArg (fun p : ℂ[X] ↦ p.coeff 1) h
  simp [lin, coeff_C] at h₀ h₁
  simpa [h₀, h₁] using factor_norm u

variable {D : ℕ}

/-- A subproduct indexed by a subset of the factor labels. -/
@[expose] public def block (t : Finset (Fin D)) (u : Fin D → Factor) :=
  ∏ i ∈ t, lin (u i)

public theorem block_ne (t : Finset (Fin D)) (u : Fin D → Factor) : block t u ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ ↦ lin_ne _

public theorem block_degree (t : Finset (Fin D)) (u : Fin D → Factor) :
    (block t u).natDegree ≤ t.card := by
  refine (natDegree_prod_le ..).trans ?_
  calc
    _ ≤ ∑ _i ∈ t, 1 := by
      refine sum_le_sum fun i _ ↦ (natDegree_add_le ..).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le _ _).trans (natDegree_X.le)
      · simp
    _ = _ := by simp

public theorem block_continuous (t : Finset (Fin D)) (j : ℕ) :
    Continuous fun u ↦ (block t u).coeff j := by
  induction t using Finset.induction_on generalizing j with
  | empty => simp [block, continuous_const]
  | @insert i t hi ih =>
    have e (u : Fin D → Factor) : block (insert i t) u = lin (u i) * block t u :=
      prod_insert hi
    simp_rw [e, coeff_mul]
    apply continuous_finsetSum
    intro a _
    apply Continuous.mul _ (ih a.2)
    simp only [lin, coeff_add, coeff_C_mul_X, coeff_C]
    split_ifs <;> fun_prop

private theorem split_one (p : ℂ[X]) (hp : p ≠ 0) (hd : p.natDegree ≤ D + 1) :
    ∃ (u : Factor) (q : ℂ[X]), p = lin u * q ∧ q.natDegree ≤ D := by
  by_cases he : p.natDegree = 0
  · refine ⟨⟨(0, 1), by simp [Prod.norm_def]⟩, p, ?_, by omega⟩
    simp [lin]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p
    (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero he)).ne'
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hz
  have hn : q ≠ 0 := fun h ↦ hp (by rw [hq, h, mul_zero])
  rw [hq, natDegree_mul (X_sub_C_ne_zero _) hn, natDegree_X_sub_C] at hd
  let v : ℂ × ℂ := (1, -z)
  let r := (‖v‖ : ℂ)
  have hv : v ≠ 0 := by simp [v]
  have hr : r ≠ 0 := by simpa [r] using hv
  let u : Factor := ⟨r⁻¹ • v, by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm hv⟩
  refine ⟨u, C r * q, ?_, (natDegree_C_mul_le _ _).trans (by omega)⟩
  have hu : lin u = C r⁻¹ * (X - C z) := by
    simp [lin, u, v, mul_sub]
    ring
  rw [hq, hu, ← mul_assoc, mul_right_comm (C r⁻¹), ← C_mul, inv_mul_cancel₀ hr, C_1, one_mul]

public theorem factors {p : ℂ[X]} (hp : p ≠ 0) (hd : p.natDegree ≤ D) :
    ∃ (r : ℂ) (u : Fin D → Factor), r ≠ 0 ∧ p = C r * block univ u := by
  induction D generalizing p with
  | zero =>
    obtain ⟨r, hr⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    refine ⟨r, Fin.elim0, C_ne_zero.mp (hr.symm ▸ hp), ?_⟩
    simp [block, hr]
  | succ D ih =>
    obtain ⟨v, q, h, hq⟩ := split_one p hp hd
    obtain ⟨r, u, hr, hu⟩ := ih (show q ≠ 0 from fun e ↦ hp (by rw [h, e, mul_zero])) hq
    refine ⟨r, Fin.cons v u, hr, ?_⟩
    rw [h, hu]
    simp only [block, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring

end

end TDCSG.Walls.SparsePower

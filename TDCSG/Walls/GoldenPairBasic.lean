/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.DepthWindow
public import TDCSG.Walls.RhombRadius
import all TDCSG.Walls.ZoomScale
import all TDCSG.Walls.StarCode
import Mathlib.Algebra.Ring.GeomSum

/-!
# Arithmetic for testing unmarked fivefold photographs

The two projections and the weight of a cyclic convolution multiply.
A nonzero cyclotomic integer has product of physical and internal norms at least one.
-/

@[expose] public section

open Set
open scoped goldenRatio ComplexConjugate

namespace TDCSG.Five.GoldenPair

open Label

/-- A nonzero difference cannot be small in both planes. -/
theorem norm_product {a : Label} (h : proj a ≠ 0) : 1 ≤ ‖proj a‖ * ‖internal a‖ := by
  have hi : internal a ≠ 0 := mt (internal_eq_zero_iff_proj_eq_zero a).mp h
  obtain ⟨A, B, hp, hs⟩ := normSq_conjugates a
  have he : (‖proj a‖ * ‖internal a‖) ^ 2 = ((A ^ 2 + A * B - B ^ 2 : ℤ) : ℝ) := by
    rw [mul_pow, hp, hs]
    push_cast
    linear_combination (A : ℝ) * B * Real.goldenRatio_add_goldenConj +
      (B : ℝ) ^ 2 * Real.goldenRatio_mul_goldenConj
  have hz : 0 < ((A ^ 2 + A * B - B ^ 2 : ℤ) : ℝ) := by rw [← he]; positivity
  have hz' : (1 : ℤ) ≤ A ^ 2 + A * B - B ^ 2 := Int.add_one_le_of_lt (by exact_mod_cast hz)
  have : (1 : ℝ) ≤ (‖proj a‖ * ‖internal a‖) ^ 2 := by rw [he]; exact_mod_cast hz'
  nlinarith [show 0 ≤ ‖proj a‖ * ‖internal a‖ by positivity]

/-- Multiplication in the integral group ring of the five directions. -/
def convolution (a b : Label) : Label := ∑ i, a i • (fun k ↦ b (k + -i) : Label)

private theorem conj_neg_dir (i : Fin 5) : conj (dir (-i)) = dir i := by
  simpa using dir_mul_conj_dir (-i) 0

theorem proj_convolution (a b : Label) :
    proj (convolution a b) = proj a * proj b := by
  rw [convolution, map_sum, proj_apply a, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, ← proj_mul_conj_dir, conj_neg_dir, zsmul_eq_mul]
  ring

theorem weight_convolution (a b : Label) :
    weight (convolution a b) = weight a * weight b := by
  simp only [convolution, map_sum, map_zsmul, weight_shift, smul_eq_mul, ← Finset.sum_mul]
  rfl

private noncomputable def second : Label →+ ℂ where
  toFun := internal
  map_zero' := by simp [internal, Lattice.mode]
  map_add' := internal_add

theorem internal_convolution (a b : Label) :
    internal (convolution a b) = internal a * internal b := by
  change second (∑ i, a i • (fun k ↦ b (k + -i) : Label)) =
    (∑ i, (a i : ℂ) * dir i ^ 2) * internal b
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, zsmul_eq_mul]
  change (a i : ℂ) * internal (fun k ↦ b (k + -i)) = _
  rw [← internal_mul_conj_dir, conj_neg_dir]
  ring

theorem weight_congr {a b : Label} (h : proj a = proj b) :
    weight a % 5 = weight b % 5 := by
  obtain ⟨m, hm⟩ := (proj_zero_iff_const _).mp (show proj (a - b) = 0 by simp [h])
  have hw := congrArg weight (show a - b = (fun _ ↦ m : Label) from funext hm)
  simp [weight_apply (fun _ ↦ m : Label)] at hw
  omega

/-- The integer and geometric progressions share the same sequence of residues. -/
def step (geometric : Bool) (i : Fin 5) : Label :=
  ∑ j ∈ Finset.range i.val, basis (if geometric then (Fin.ofNat 5 j) else 0)

theorem weight_step (g : Bool) (i : Fin 5) : weight (step g i) = i.val := by
  rw [step, map_sum]
  simp

theorem proj_step (i : Fin 5) : proj (step false i) = i.val := by
  rw [step, map_sum]
  simp

theorem proj_step_mul (i : Fin 5) : proj (step true i) * (zeta - 1) = dir i - 1 := by
  unfold step
  rw [map_sum, dir, ← geom_sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [proj_basis, ite_eq_left rfl, dir, Fin.val_ofNat, Nat.mod_eq_of_lt
    ((Finset.mem_range.mp hj).trans i.isLt)]

theorem step_bounds (g : Bool) (i : Fin 5) :
    ‖proj (step g i)‖ ≤ 4 ∧ ‖internal (step g i)‖ ≤ 4 := by
  have hi : (i.val : ℝ) ≤ 4 := by exact_mod_cast (show i.val ≤ 4 by omega)
  constructor
  · rw [step, map_sum]
    exact (norm_sum_le ..).trans (by simpa [norm_dir] using hi)
  · change ‖second (step g i)‖ ≤ 4
    rw [step, map_sum]
    have hb (i : Fin 5) : ‖second (basis i)‖ = 1 := by
      change ‖internal _‖ = 1
      rw [internal_basis, norm_pow, norm_dir, one_pow]
    exact (norm_sum_le ..).trans (by simpa [hb] using hi)

/-- Two-way local matching. Partners may be just outside the ball. -/
def Matches (X Y : Set ℂ) (R η : ℝ) : Prop :=
  (∀ x ∈ X, ‖x‖ ≤ R → ∃ y ∈ Y, ‖y - x‖ ≤ η) ∧
  (∀ y ∈ Y, ‖y‖ ≤ R → ∃ x ∈ X, ‖y - x‖ ≤ η)

/-- Nine required sites, possibly coincident, and a five-class outer bound. -/
structure Witnesses (X : Set ℂ) (p : ℂ) (B : ℝ) : Prop where
  bounded : ‖p‖ ≤ 2
  integers : ∀ j : Fin 5, (j.val : ℂ) ∈ X
  slopes : ∀ i : Fin 5, proj (step true i) * p ∈ X
  outer : ∀ x ∈ X, ∃ (i : Fin 5) (n : Label),
    x = proj (step true i) * p + proj n ∧ ‖internal n‖ ≤ B

/-- Any two vertices can be tested in one closed four-window model. -/
def CommonWindow (S : Set ℂ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ u, x ∈ penroseWindow u ∧ y ∈ penroseWindow u

theorem commonWindow_side (k : ℕ) : CommonWindow (penroseSide k) := by
  intro x hx y hy
  simp only [penroseSide, mem_ofPred_eq] at hx hy
  obtain ⟨ε, h⟩ := (Filter.Eventually.and hx hy).exists
  exact ⟨_, h⟩

theorem commonWindow_window (u : ℂ) : CommonWindow (penroseWindow u) :=
  fun _ hx _ hy ↦ ⟨u, hx, hy⟩

private theorem lift {u x : ℂ} (hx : x ∈ penroseWindow u) :
    ∃ a : Label, proj a = x ∧ weight a % 5 ≠ 0 ∧ ‖internal a + u‖ ≤ 2 := by
  obtain ⟨a, rfl, ha⟩ := hx
  have hφ : ‖(φ : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.goldenRatio_pos]
    exact Real.goldenRatio_lt_two.le
  refine ⟨a, rfl, ?_⟩
  rcases ha with ⟨hw, h⟩ | ⟨hw, h⟩ | ⟨hw, h⟩ | ⟨hw, h⟩
  · rw [← cubeSlice_one] at h
    exact ⟨by omega, (norm_le_one_of_cubeSlice_one h).trans (by norm_num)⟩
  · exact ⟨by omega, scaled_pentagon_bound (by rwa [norm_neg]) h⟩
  · exact ⟨by omega, scaled_pentagon_bound hφ h⟩
  · exact ⟨by omega, scaled_pentagon_bound (by norm_num) h⟩

/-- The missing residue is common to all differences from the chosen vertex. -/
theorem CommonWindow.differences {S : Set ℂ} (hs : CommonWindow S) {x : ℂ} (hx : x ∈ S) :
    ∃ c : ℤ, ∀ y ∈ S, ∃ a : Label, proj a = y - x ∧ ‖internal a‖ ≤ 4 ∧
      (c + weight a) % 5 ≠ 0 := by
  obtain ⟨_, hv, -⟩ := hs x hx x hx
  obtain ⟨v, hv, -⟩ := lift hv
  refine ⟨weight v, fun y hy ↦ ?_⟩
  obtain ⟨u, hu, hu'⟩ := hs x hx y hy
  obtain ⟨a, ha, -, hi⟩ := lift hu
  obtain ⟨b, hb, hw, hj⟩ := lift hu'
  refine ⟨b - a, by rw [map_sub, ha, hb], ?_, ?_⟩
  · rw [internal_sub, ← add_sub_add_right_eq_sub _ _ u]
    exact (norm_sub_le ..).trans (by linarith)
  · have := weight_congr (hv.trans ha.symm)
    rw [map_sub]
    omega

end TDCSG.Five.GoldenPair

end

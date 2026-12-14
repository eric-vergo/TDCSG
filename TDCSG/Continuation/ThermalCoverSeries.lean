/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.PeriodicSeries
public import Mathlib.Analysis.Fourier.ZMod

/-!
# Fourier synthesis and residues of periodic Dirichlet series
-/

@[expose] public section

open Filter Topology Finset ZMod Metric
open scoped Real

namespace TDCSG.Continuation.ThermalCover

noncomputable section

variable {N : ℕ} [NeZero N] {x : ℂ}

/-- The logistic probe in the odds coordinate. -/
def fermi (x : ℂ) : ℂ := x / (1 + x)

/-- A branch with pole at the reciprocal of the multiplier.
The sign is chosen to give positive geometric coefficients. -/
def bose (a x : ℂ) : ℂ := a * x / (1 - a * x)

theorem bose_eq (a x : ℂ) : bose a x = -fermi (-a * x) := by
  simp [bose, fermi, sub_eq_add_neg, neg_div]

/-- The coefficient table after a positive rotation by `j/N` turns. -/
def twist (c : ZMod N → ℂ) (j n : ZMod N) : ℂ := stdAddChar (n * j) * c n

/-- Inverse Fourier transform, indexed by the rotation of the input. -/
def residue (c : ZMod N → ℂ) : ZMod N → ℂ := dft.symm c

/-- The rational readout from the transported branches. -/
def kernel (c : ZMod N → ℂ) (x : ℂ) : ℂ :=
  ∑ j, residue c j * bose (stdAddChar (-j)) x

theorem norm_phase (j : ZMod N) : ‖stdAddChar j‖ = 1 := by
  simp [stdAddChar_apply]

theorem phase_pow (j : ZMod N) (n : ℕ) :
    stdAddChar j ^ n = stdAddChar ((n : ZMod N) * j) := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]

theorem phase_pow_order (j : ZMod N) : stdAddChar j ^ N = 1 := by
  rw [phase_pow, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]

theorem residue_inversion (c : ZMod N → ℂ) (n : ℕ) :
    ∑ j, residue c j * stdAddChar (-j) ^ n = c n := by
  have he := congrFun (dft.apply_symm_apply c) (n : ZMod N)
  rw [dft_apply] at he
  refine Eq.trans (sum_congr rfl fun j _ ↦ ?_) he
  rw [phase_pow, mul_neg, mul_comm (n : ZMod N), smul_eq_mul, mul_comm]
  rfl

theorem mean_twist (c : ZMod N → ℂ) (j : ZMod N) :
    PeriodicSeries.mean N (fun n ↦ twist c j n) = residue c j := by
  have hs : ∑ n ∈ range N, twist c j n = ∑ a : ZMod N, twist c j a := by
    refine sum_bij (fun n _ ↦ (n : ZMod N)) (fun _ _ ↦ mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · intro n hn m hm he
      simpa [ZMod.val_natCast_of_lt (mem_range.mp hn), ZMod.val_natCast_of_lt
        (mem_range.mp hm)] using congrArg ZMod.val he
    · exact fun a _ ↦ ⟨a.val, mem_range.mpr a.val_lt, natCast_zmod_val a⟩
  rw [PeriodicSeries.mean, hs, residue, invDFT_apply, smul_eq_mul, div_eq_inv_mul]
  rfl

theorem bose_analytic {a : ℂ} (h : a * x ≠ 1) : AnalyticAt ℂ (bose a) x :=
  (analyticAt_const.mul analyticAt_id).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (sub_ne_zero.mpr h.symm)

theorem regular {a : ℂ} (ha : ‖a‖ = 1) (hx : ‖x‖ < 1) : a * x ≠ 1 := by
  intro he
  have := congrArg norm he
  rw [norm_mul, ha, one_mul, norm_one] at this
  exact hx.ne this

theorem kernel_analytic (c : ZMod N → ℂ) (hx : ‖x‖ < 1) : AnalyticAt ℂ (kernel c) x :=
  univ.analyticAt_fun_sum fun j _ ↦ analyticAt_const.mul
    (bose_analytic (regular (norm_phase (-j)) hx))

theorem hasSum_bose {a : ℂ} (ha : ‖a‖ = 1) (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ (a * x) ^ (n + 1)) (bose a x) := by
  rw [bose, div_eq_mul_inv]
  have h : ‖a * x‖ < 1 := by rwa [norm_mul, ha, one_mul]
  exact ((hasSum_geometric_of_norm_lt_one h).mul_left _).congr_fun (fun _ ↦ pow_succ' ..)

/-- Every periodic sequence, with the constant term omitted. -/
theorem hasSum_kernel (c : ZMod N → ℂ) (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ c (↑(n + 1) : ZMod N) * x ^ (n + 1)) (kernel c x) := by
  apply (hasSum_sum (s := univ) (fun j _ ↦
    (hasSum_bose (norm_phase (-j)) hx).mul_left (residue c j))).congr_fun
  intro n
  rw [← residue_inversion c (n + 1), sum_mul]
  exact sum_congr rfl fun j _ ↦ by rw [mul_pow, mul_assoc]

theorem kernel_rotate (c : ZMod N → ℂ) (j : ZMod N) (hx : ‖x‖ < 1) :
    kernel c (stdAddChar j * x) = kernel (twist c j) x := by
  have h : ‖stdAddChar j * x‖ < 1 := by rwa [norm_mul, norm_phase, one_mul]
  refine (hasSum_kernel c h).unique ((hasSum_kernel (twist c j) hx).congr_fun ?_)
  intro n
  rw [mul_pow, phase_pow, twist]
  ring

/-- The ordinary series and the pole test use the very same twisted table. -/
theorem dirichlet (c : ZMod N → ℂ) (j : ZMod N) :
    ∃ F : ℂ → ℂ,
      (∀ s : ℂ, 1 < s.re →
        HasSum (fun n : ℕ ↦ twist c j (↑(n + 1 : ℕ)) / ((n : ℂ) + 1) ^ s) (F s)) ∧
      (∀ s, residue c j = 0 ∨ s ≠ 1 → AnalyticAt ℂ F s) ∧
      (∀ s, AnalyticAt ℂ (fun z ↦ if z = 1 then residue c j else (z - 1) * F z) s) ∧
      Tendsto (fun s ↦ (s - 1) * F s) (𝓝[≠] 1) (𝓝 (residue c j)) := by
  rw [← mean_twist]
  exact PeriodicSeries.continuation (a := fun n ↦ twist c j n) (NeZero.pos N)
    (show Function.Periodic (fun n : ℕ ↦ twist c j n) N from fun n ↦ by simp)

end

end TDCSG.Continuation.ThermalCover

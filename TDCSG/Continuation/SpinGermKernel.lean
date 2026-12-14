/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.SpinGermBasic
public import TDCSG.Continuation.ThermalCoverCharacter

/-!
# The thermal kernel of a marked spin reading

A general centered detector yields the reversed residue table. Primitivity lets us
factor this table into one constant and the inverse character.
-/

@[expose] public section

open Filter Topology Finset ZMod Complex
open scoped Real ComplexConjugate

namespace TDCSG.Continuation.SpinGerm

open ThermalCover

noncomputable section

variable {N : ℕ} [NeZero N] {ε : ℝ}

variable {a b : ZMod N → ℂ} {χ : DirichletCharacter ℂ N} {t x : ℂ}

/-- An entire reading is uniquely determined by observations accumulating at any finite time. -/
theorem readout_unique {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Set.univ) {z : ℂ}
    (h : ∃ᶠ w in 𝓝[≠] z, f w = readout a ε w) : f = readout a ε :=
  hf.eq_of_frequently_eq (readout_entire a ε) h

/-- Integer samples of an arbitrary centered detector. -/
theorem readout_int (ha : residue a 0 = 0) (ε : ℝ) (n : ℤ) :
    readout a ε n = ε * (-1 : ℂ) ^ n * a (-n) := by
  have h : ∑ j, a j * (N : ℂ)⁻¹ = 0 := by
    rw [← sum_mul, mul_comm]
    simpa [residue, invDFT_apply] using ha
  simp only [readout, site_int, mul_add, sum_add_distrib, h, zero_add]
  simp_rw [mul_left_comm (a _) ((ε : ℂ) * _), mul_sub]
  simp [← mul_sum, sum_sub_distrib, h]

/-- With known nonzero gain, even the detector table is fixed by the germ. -/
theorem detector_unique (ha : residue a 0 = 0) (hb : residue b 0 = 0) (hε : ε ≠ 0) {z : ℂ}
    (h : ∃ᶠ w in 𝓝[≠] z, readout a ε w = readout b ε w) : a = b := by
  have he := readout_unique (readout_entire a ε) h
  funext j
  let n := -(j.val : ℤ)
  have hj : -(n : ZMod N) = j := by simp [n]
  have hs := congrFun he (n : ℂ)
  rw [readout_int ha, readout_int hb, hj] at hs
  exact mul_left_cancel₀ (mul_ne_zero (ofReal_ne_zero.mpr hε) (zpow_ne_zero _ (by norm_num))) hs

/-- Evaluate the marked reading by exchanging the two finite sums. -/
theorem readout_modes (a : ZMod N → ℂ) (ε : ℝ) (t : ℂ) :
    readout a ε t = ∑ k, residue a (-k) * mode ε t k := by
  simp only [readout, site, dft_apply, residue, invDFT_apply, smul_eq_mul, sum_div,
    mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [mul_neg, mul_comm j]
  ring

/-- Clear one geometric period of the actual thermal kernel. The zero coefficient
must vanish because the kernel omits the constant term. -/
theorem period_kernel (ha : a 0 = 0) (hx : ‖x‖ < 1) :
    (1 - x ^ N) * kernel a x = ∑ k, a k * x ^ k.val := by
  let f (n : ℕ) := a n * x ^ n
  have hs : HasSum f (kernel a x) := by
    apply (hasSum_nat_add_iff' 1).mp
    simpa [f, ha] using hasSum_kernel a hx
  have ht : HasSum (fun n ↦ f (n + N)) (x ^ N * kernel a x) := by
    apply (hs.mul_left (x ^ N)).congr_fun
    intro n
    simp [f, pow_add]
    ring
  have he := ht.unique ((hasSum_nat_add_iff' N).mpr hs)
  calc
    _ = ∑ n ∈ range N, f n := by linear_combination -he
    _ = _ := by
      refine sum_bij (fun n _ ↦ (n : ZMod N)) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
      · intro n hn m hm hnm
        simpa [val_natCast_of_lt (mem_range.mp hn), val_natCast_of_lt (mem_range.mp hm)]
          using congrArg ZMod.val hnm
      · exact fun k _ ↦ ⟨k.val, mem_range.mpr k.val_lt, natCast_zmod_val k⟩
      · exact fun n hn ↦ by rw [val_natCast_of_lt (mem_range.mp hn)]

/-- The bridge holds for every centered detector, without a character hypothesis. -/
theorem readout_kernel (ha : residue a 0 = 0) (ε : ℝ) (ht : ‖phase N t‖ < 1) :
    readout a ε t = ε * exp (π * I * t) * (1 - phase N t ^ N) *
      kernel (fun k ↦ residue a (-k)) (phase N t) := by
  rw [mul_assoc, period_kernel (a := fun k ↦ residue a (-k)) (by simpa using ha) ht,
    mul_sum, readout_modes]
  refine sum_congr rfl fun k _ ↦ ?_
  by_cases h : k = 0
  · simp [h, ha]
  rw [mode_eq ε _ h]
  ring

/-- A primitive character at level above one has zero mean. -/
theorem centered (hN : 1 < N) (hχ : χ.IsPrimitive) : residue χ 0 = 0 := by
  let : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr hN.ne'
  rw [residue_primitive hχ, MulChar.map_zero, zero_mul]

/-- The negative-exponent Gauss factor is nonzero. -/
theorem scale_ne_zero (hχ : χ.IsPrimitive) : residue χ (-1) ≠ 0 :=
  (mem_support _ _).mp ((primitive_support hχ _).mpr isUnit_one.neg)

/-- The negative Fourier convention forces the residue at minus one. -/
theorem reversed_residue (hχ : χ.IsPrimitive) (k : ZMod N) :
    residue χ (-k) = residue χ (-1) * χ⁻¹ k := by
  rw [residue_primitive hχ, residue_primitive hχ (-1), ← neg_one_mul k, map_mul]
  ring

/-- The marked measurement equals the cleared thermal kernel of the inverse character. -/
theorem character_kernel (hN : 1 < N) (hχ : χ.IsPrimitive) (ε : ℝ)
    (ht : ‖phase N t‖ < 1) :
    readout χ ε t = ε * exp (π * I * t) * (1 - phase N t ^ N) * residue χ (-1) *
      kernel (χ⁻¹ : DirichletCharacter ℂ N) (phase N t) := by
  let : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr hN.ne'
  rw [readout_kernel (centered hN hχ) ε ht, mul_assoc, period_kernel
    (a := fun k ↦ residue χ (-k)) (by simpa using centered hN hχ) ht]
  rw [mul_right_comm _ _ (kernel _ _), mul_assoc _ (1 - _),
    period_kernel (MulChar.map_zero χ⁻¹) ht]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [reversed_residue hχ k]
  ring

/-- Every nonzero thermal argument is reached by a complex time. -/
theorem phase_surjective (N : ℕ) [NeZero N] (hx : x ≠ 0) : ∃ t, phase N t = x := by
  refine ⟨log x * N / (-2 * π * I), ?_⟩
  have hn : (N : ℂ) ≠ 0 := NeZero.ne _
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd : (-2 * π * I : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hp) I_ne_zero
  rw [phase, mul_div_cancel₀ _ hd, mul_div_cancel_right₀ _ hn, exp_log hx]

end

end TDCSG.Continuation.SpinGerm

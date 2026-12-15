/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.Twelfth

/-!
# Exponentially small separation at the half reading
-/

@[expose] public section

namespace TDCSG.Continuation.RealThermal.Half.Twelfth

open RationalRow ThermalCover

/-- A pair of principal rows giving an exponentially small gap. -/
theorem prime_gap (p : ℕ) [NeZero p] (hp : p.Prime) :
    (kernel (1 : DirichletCharacter ℂ 1) (1 / 2)).re -
      (kernel (1 : DirichletCharacter ℂ p) (1 / 2)).re = 1 / (2 ^ p - 1) := by
  let x := (1 : DirichletCharacter ℂ 1)
  let y := (1 : DirichletCharacter ℂ p)
  let z : ℂ := 1 / 2
  have hz : ‖z‖ < 1 := by norm_num [z]
  have hx := period_kernel x (one_dvd p) hz
  have hy := period_kernel y (dvd_refl p) hz
  have first (i : ℕ) : x i = 1 := by
    rw [show (i : ZMod 1) = 1 from Subsingleton.elim _ _, map_one]
  have he : block (fun i : ℕ ↦ x (i + 1 : ℕ)) z (p - 1) =
      block (fun i : ℕ ↦ y (i + 1 : ℕ)) z (p - 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hu : IsUnit (↑(i + 1 : ℕ) : ZMod p) := by
      rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, hp.coprime_iff_not_dvd]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    dsimp only [y]
    rw [first, MulChar.one_apply hu]
  have hs : (1 - z ^ p) * (kernel x z - kernel y z) = z ^ p := by
    rw [mul_sub, ← hx, ← hy]
    have h := Nat.sub_add_cancel (show 1 ≤ p from hp.pos)
    have splitBlock (f : ℕ → ℂ) :
        block f z p = block f z (p - 1) + f (p - 1) * z ^ (p - 1) := by
      simpa only [h] using block_succ f z (p - 1)
    rw [splitBlock, splitBlock (fun i : ℕ ↦ y (i + 1 : ℕ)), he]
    simp only [h]
    rw [first, (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl p), y.map_zero' hp.ne_one]
    conv_rhs => rw [← h, pow_succ]
    ring
  have hn : (2 : ℂ) ^ p - 1 ≠ 0 := by
    have ht : 1 < (2 : ℝ) ^ p := one_lt_pow₀ (by norm_num) hp.pos.ne'
    exact sub_ne_zero.mpr (by exact_mod_cast ht.ne' : (2 : ℂ) ^ p ≠ 1)
  have hc : kernel x z - kernel y z = 1 / (2 ^ p - 1) := by
    apply (eq_div_iff hn).mpr
    rw [show z ^ p = 1 / 2 ^ p by simp [z]] at hs
    field_simp at hs
    linear_combination hs
  have ht := congrArg Complex.re hc
  rw [show (1 / (2 ^ p - 1) : ℂ) = ↑(1 / (2 ^ p - 1) : ℝ) by push_cast; rfl] at ht
  exact ht

end TDCSG.Continuation.RealThermal.Half.Twelfth

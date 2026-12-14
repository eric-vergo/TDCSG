/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareBoundaryHull

/-!
# All-length asymptotics of the optimal projective message dimension
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift Finset
open scoped ComplexConjugate

namespace TDCSG.Physics.ActionReadout.Square.Census.Boundary

/-- Lower control on each free rank. The character can extend any erased subgroup. -/
theorem lower_free {k : ℕ} (B : Erasure) (x : Slots k) (ψ : Frequency B) :
    2 * 6 ^ k + 4 * support k (zeta ^ k) - 1024 * (4 : ℝ) ^ k - 15360 * (2 : ℝ) ^ k ≤
      1024 * (freeSector B x ψ).card := by
  obtain ⟨r, hr⟩ := phase_bijective.surjective (extended B x ψ)
  change phase (normalized r) = _ at hr
  have hs := support_le (inside_normalized r) (zeta ^ k)
  have ht : support (∑ i, normalized r i) (zeta ^ k) = support k (zeta ^ k) := by
    rw [support, parity hr, support]
  rw [ht] at hs
  have hb : ((sector B x ψ).card : ℝ) ≤ (freeSector B x ψ).card + 15 * (2 : ℝ) ^ k :=
    by exact_mod_cast short_error B x ψ
  linarith only [hs, hb, (abs_le.mp (sector_error hr)).1]

/-- The floor and loss of short strings cost less than the spectral gap, uniformly in k. -/
theorem capacity_error (k : ℕ) :
    |(capacity projective k : ℝ) - 6 ^ k / 61440 -
      support k (zeta ^ k) / 30720| ≤ 2 * (4 : ℝ) ^ k := by
  classical
  let x : Slots k := fun _ ↦ 0
  have hpow : (2 : ℝ) ^ k ≤ 4 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hone : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  rw [abs_le]
  constructor
  · have hn : ¬Achievable projective k (capacity projective k + 1) := by
      rw [achievable_iff_le]
      omega
    rw [projective_iff_free x] at hn
    push Not at hn
    obtain ⟨ψ, hψ⟩ := hn
    have hl : ((freeSector projective x ψ).card : ℝ) <
        120 * ((capacity projective k : ℝ) + 1) := by exact_mod_cast hψ
    linarith only [hl, lower_free projective x ψ, hpow, hone]
  · obtain ⟨r, hp, he⟩ := support_attained k (zeta ^ k)
    obtain ⟨ψ, hψ⟩ := exists_projective_frequency x _ hp
    have hs := (projective_iff_free x _).mp (isGreatest_capacity projective k).1 ψ
    have hu : 120 * (capacity projective k : ℝ) ≤ (sector projective x ψ).card := by
      exact_mod_cast hs.trans (card_filter_le _ _)
    have hb := (abs_le.mp (sector_error hψ)).2
    rw [he] at hb
    linarith only [hu, hb, hone]

/-- The spectral radius of the noncentral peaks. -/
def rho : ℝ := Real.sqrt 20

theorem rho_sq : rho ^ 2 = 20 := Real.sq_sqrt (by norm_num)

theorem four_lt_rho : 4 < rho := by
  have h : 0 ≤ rho := Real.sqrt_nonneg _
  nlinarith [rho_sq]

theorem rho_lt_six : rho < 6 := by nlinarith [rho_sq]

theorem rho_pos : 0 < rho := by linarith [four_lt_rho]

theorem norm_zeta : ‖zeta‖ = rho := by
  rw [Complex.norm_def, Complex.normSq_apply]
  norm_num [zeta, rho]

/-- Rotation sampled by the exact optimal dimensions. -/
def turn : Circle :=
  ⟨zeta / rho, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, norm_zeta, Complex.norm_real, Real.norm_of_nonneg rho_pos.le,
      div_self rho_pos.ne'])⟩

def signal (k : ℕ) : ℝ := support k ((turn : ℂ) ^ k)

theorem signal_bound (k : ℕ) : |signal k| ≤ 15 := by
  have hr := Complex.abs_re_le_norm ((turn : ℂ) ^ k)
  have hi := Complex.abs_im_le_norm ((turn : ℂ) ^ k)
  simp only [norm_pow, Circle.norm_coe, one_pow] at hr hi
  have hn := abs_nonneg ((turn : ℂ) ^ k).im
  unfold signal support
  split <;> rw [abs_le, le_min_iff, min_le_iff] <;>
    (constructor <;> [constructor; left]) <;> linarith [abs_le.mp hr]

theorem support_scale (k : ℕ) : support k (zeta ^ k) = rho ^ k * signal k := by
  have hz : zeta ^ k = ↑(rho ^ k) * (turn : ℂ) ^ k := by
    rw [Complex.ofReal_pow, ← mul_pow]
    change _ = (↑rho * (zeta / ↑rho)) ^ k
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr rho_pos.ne')]
  have hn := pow_nonneg rho_pos.le k
  rw [hz, signal, support, support]
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_nonneg hn]
  split <;> rw [mul_min_of_nonneg _ _ hn] <;> congr 1 <;> ring

/-- Uniform all-length expansion, with the bounded angular signal factored out. -/
theorem expansion (k : ℕ) :
    |(capacity projective k : ℝ) - 6 ^ k / 61440 -
      rho ^ k * signal k / 30720| ≤ 2 * (4 : ℝ) ^ k := by
  rw [← support_scale]
  exact capacity_error k

end TDCSG.Physics.ActionReadout.Square.Census.Boundary

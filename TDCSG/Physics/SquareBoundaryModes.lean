/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareBoundaryMean

/-!
# From the capacity signal to its even angular harmonics
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift Finset
open scoped ComplexConjugate

namespace TDCSG.Physics.ActionReadout.Square.Census.Boundary

open Filter Topology AddCircle MeasureTheory
open scoped Real

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- Character at frequency minus twice n. -/
def wave (n : ℕ) : C(Angle, ℂ) :=
  ⟨fun a ↦ conj ((a.toCircle : ℂ) ^ 2) ^ n, by
    have h : Continuous (fun a : Angle ↦ (a.toCircle : ℂ)) :=
      continuous_subtype_val.comp continuous_toCircle
    fun_prop⟩

theorem wave_add (n : ℕ) (a b : Angle) : wave n (a + b) = wave n a * wave n b := by
  simp only [wave, ContinuousMap.coe_mk, toCircle_add, Circle.coe_mul, mul_pow, map_mul]

theorem wave_smul (n k : ℕ) (a : Angle) : wave n (k • a) = (wave n a) ^ k := by
  simp only [wave, ContinuousMap.coe_mk, toCircle_nsmul, Circle.coe_pow, map_pow]
  rw [pow_right_comm _ k 2, pow_right_comm _ k n]

/-- The 2n-th Fourier coefficient on the angular circle. -/
def mode (n : ℕ) : C(Angle, ℂ) →ₗ[ℂ] ℂ where
  toFun f := mean (wave n * f)
  map_add' f g := by
    rw [mul_add]
    exact integral_add (integrable_map _) (integrable_map _)
  map_smul' c f := by
    rw [mul_smul_comm]
    exact integral_const_mul _ _

def face (p : ℕ) : C(Angle, ℂ) :=
  ⟨fun a ↦ support p a.toCircle, by
    have h : Continuous (fun a : Angle ↦ (a.toCircle : ℂ)) :=
      continuous_subtype_val.comp continuous_toCircle
    unfold support
    split <;> fun_prop⟩

private theorem wave_turn {a : Angle} (ha : a.toCircle = turn) (n : ℕ) :
    wave n a = ((step ^ n : Circle) : ℂ) := by
  simp only [wave, ContinuousMap.coe_mk, step, ha, Circle.coe_pow, Circle.coe_inv_eq_conj]

private theorem parity_term {a : Angle} (ha : a.toCircle = turn) (n p k : ℕ) (t : ℝ) :
    (signal (2 * k + p) : ℂ) * ((t : ℂ) * ((step ^ n : Circle) : ℂ)) ^ (2 * k + p) =
      (t : ℂ) ^ p * ((wave n * face p) (p • a + k • (2 • a)) * (↑(t ^ 2) : ℂ) ^ k) := by
  have he : p • a + k • (2 • a) = (2 * k + p) • a := by
    rw [add_smul, mul_comm 2 k, mul_smul, add_comm]
  have hf : face p ((2 * k + p) • a) = (signal (2 * k + p) : ℂ) := by
    have hm : (2 * k + p) % 2 = p % 2 := by omega
    simp only [face, ContinuousMap.coe_mk, toCircle_nsmul, ha, Circle.coe_pow, signal, support, hm]
  rw [he, ContinuousMap.mul_apply, hf, wave_smul, wave_turn ha, Complex.ofReal_pow, mul_pow,
    pow_add (t : ℂ), pow_mul]
  ring

private theorem parity_sum {a : Angle} (ha : a.toCircle = turn) (n : ℕ)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - (t : ℂ)) * series signal (t * ((step ^ n : Circle) : ℂ)) =
      (average 0 (2 • a) (wave n * face 0) (t ^ 2) +
        (t : ℂ) * average a (2 • a) (wave n * face 1) (t ^ 2)) / (1 + t) := by
  have ht' : t ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨pow_pos ht.1 _, pow_lt_one₀ ht.1.le ht.2 (by decide)⟩
  let G (p : ℕ) (k : ℕ) := (wave n * face p) (p • a + k • (2 • a)) * (↑(t ^ 2) : ℂ) ^ k
  have hs (p : ℕ) : HasSum (fun k : ℕ ↦ (signal (2 * k + p) : ℂ) *
      ((t : ℂ) * ((step ^ n : Circle) : ℂ)) ^ (2 * k + p)) (t ^ p * ∑' k, G p k) :=
    ((summable_average _ _ _ ht').hasSum.mul_left ((t : ℂ) ^ p)).congr_fun (parity_term ha n p · t)
  have hz : 1 + (t : ℂ) ≠ 0 := by exact_mod_cast (show 1 + t ≠ 0 by linarith [ht.1])
  have he : series signal (t * ((step ^ n : Circle) : ℂ)) =
      (t : ℂ) ^ 0 * (∑' k, G 0 k) + (t : ℂ) ^ 1 * (∑' k, G 1 k) :=
    (HasSum.even_add_odd (hs 0) (hs 1)).tsum_eq
  rw [he, eq_div_iff hz]
  simp only [average, G, zero_smul, one_smul, Complex.ofReal_pow]
  ring

/-- The radial limit is the arithmetic mean of the two Fourier coefficients. -/
theorem radial_limit (n : ℕ) : Tendsto
    (fun t : ℝ ↦ (1 - (t : ℂ)) * series signal (t * ((step ^ n : Circle) : ℂ)))
    (𝓝[<] 1) (𝓝 ((mode n (face 0) + mode n (face 1)) / 2)) := by
  obtain ⟨a, ha⟩ := (homeomorphCircle (show 2 * π ≠ 0 by positivity)).surjective turn
  rw [homeomorphCircle_apply] at ha
  have ho : orderOf (toCircle (2 • a)) = 0 := by
    rw [toCircle_nsmul, ha, ← orderOf_inv]
    change orderOf step = 0
    by_contra hn
    exact step_infinite (Nat.pos_of_ne_zero hn) (pow_orderOf_eq_one _)
  have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[<] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
  have hu : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[<] 1) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hp : Continuous (fun t : ℝ ↦ t ^ 2) := by fun_prop
      simpa using (hp.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio 1))
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht using
        pow_lt_one₀ ht.1.le ht.2 (by decide)
  have hl := ((average_tendsto 0 _ (wave n * face 0) ho).comp hu).add
    (ht.mul ((average_tendsto a _ (wave n * face 1) ho).comp hu))
  have hb := hl.div ((tendsto_const_nhds (x := (1 : ℂ))).add ht) (by norm_num)
  rw [one_mul, one_add_one_eq_two] at hb
  exact hb.congr' (by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht using (parity_sum ha n ht).symm)

end TDCSG.Physics.ActionReadout.Square.Census.Boundary

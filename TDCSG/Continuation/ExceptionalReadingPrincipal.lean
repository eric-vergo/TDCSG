/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ExceptionalReadingBasic
public import TDCSG.Continuation.ExceptionalReadingSieve

/-!
# Principal row readings near a fixed weight and near one

Agreement of the first coprimality tests controls the tail at a fixed interior weight.
At the right endpoint the normalized reading tends to the density of units.
-/

@[expose] public section

noncomputable section

namespace TDCSG.Continuation.ExceptionalReading

open Finset Filter Topology ThermalCover

variable {n m R : ℕ} {r : ℝ}

/-- The principal row at level `n`, with zeros at nonunits. -/
def principal (n : ℕ) := reading (1 : DirichletCharacter ℂ n)

private theorem principal_digit (n i : ℕ) :
    ((1 : DirichletCharacter ℂ n) i).re = if i.Coprime n then 1 else 0 := by
  by_cases h : IsUnit (i : ZMod n)
  · rw [MulChar.one_apply h, ite_eq_left ((ZMod.isUnit_iff_coprime _ _).mp h), Complex.one_re]
  rw [(1 : DirichletCharacter ℂ n).map_nonunit h, Complex.zero_re,
    ite_eq_right (mt (ZMod.isUnit_iff_coprime _ _).mpr h)]

/-- Series in terms of the divisibility tests at positive indices. -/
theorem hasSum_principal (hn : 0 < n) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun i : ℕ ↦ if (i + 1).Coprime n then r ^ (i + 1) else 0) (principal n r) := by
  let : NeZero n := ⟨hn.ne'⟩
  have hl : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    exact hr.2
  rw [principal, reading_eq _ hr]
  apply (Complex.hasSum_re (hasSum_kernel (1 : DirichletCharacter ℂ n) hl)).congr_fun
  intro i
  rw [← Complex.ofReal_pow, Complex.re_mul_ofReal, principal_digit]
  simp [ite_mul]

/-- A shared prefix of length `R` leaves only the geometric tail, with constant one. -/
theorem tail_bound (hn : 0 < n) (hm : 0 < m) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (h : ∀ i, 0 < i → i ≤ R → (Nat.Coprime i n ↔ Nat.Coprime i m)) :
    |principal n r - principal m r| ≤ r ^ (R + 1) / (1 - r) := by
  have hs := (hasSum_principal hn hr).sub (hasSum_principal hm hr)
  have ht := (hasSum_nat_add_iff' R).mpr hs
  rw [sum_eq_zero (fun i hi ↦ by
    simp only [h (i + 1) (Nat.succ_pos _) (mem_range.mp hi), sub_self]), sub_zero] at ht
  rw [← Real.norm_eq_abs, div_eq_mul_inv]
  refine ht.norm_le_of_bounded
    ((hasSum_geometric_of_lt_one hr.1.le hr.2).mul_left (r ^ (R + 1))) ?_
  intro i
  have he : i + R + 1 = R + 1 + i := by omega
  have hp : 0 ≤ r ^ (R + 1 + i) := pow_nonneg hr.1.le _
  rw [he, ← pow_add, Real.norm_eq_abs]
  split_ifs <;> simp [abs_of_nonneg hp, hp]

/-- As new prime factors escape to infinity, the readings converge at each fixed weight. -/
theorem tendsto_multiples (hn : 0 < n) {d : ℕ → ℕ} (hd : ∀ R, 0 < d R)
    (hc : ∀ R i, 0 < i → i ≤ R → Nat.Coprime i (d R)) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun R ↦ principal (n * d R) r) atTop (𝓝 (principal n r)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun R ↦
    tail_bound (R := R) (Nat.mul_pos hn (hd R)) hn hr fun i hi hir ↦ ?_) ?_
  · rw [Nat.coprime_mul_iff_right, and_iff_left (hc R i hi hir)]
  · have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2
    simpa only [pow_succ, zero_mul, zero_div] using (ht.mul_const r).div_const (1 - r)

private def block (n : ℕ) (r : ℝ) : ℝ :=
  r * ∑ i ∈ range n, ((1 : DirichletCharacter ℂ n) (↑(i + 1 : ℕ))).re * r ^ i

private theorem block_eq (hn : 0 < n) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    block n r = (1 - r ^ n) * principal n r := by
  let : NeZero n := ⟨hn.ne'⟩
  exact period (1 : DirichletCharacter ℂ n) hr

private theorem block_one (n : ℕ) : block n 1 = n.totient := by
  let f : ℕ → ℝ := fun i ↦ if i.Coprime n then 1 else 0
  have he : f 0 = f n := by
    simp [f, Nat.coprime_self, Nat.coprime_zero_left]
  have h := (sum_range_succ' f n).symm.trans (sum_range_succ f n)
  rw [he] at h
  have hs := add_right_cancel h
  simp only [block, one_pow, mul_one, one_mul, principal_digit]
  rw [hs]
  simp [f, Nat.totient_eq_card_coprime, Nat.coprime_comm (n := n)]

/-- Principal readings are continuous throughout the interval of geometric weights. -/
theorem continuousOn_principal (hn : 0 < n) :
    ContinuousOn (principal n) (Set.Ioo (0 : ℝ) 1) := by
  have hd (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) : 1 - r ^ n ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_one₀ hr.1.le hr.2 hn.ne').ne'
  have hf : ContinuousOn (block n) (Set.Ioo (0 : ℝ) 1) := by unfold block; fun_prop
  refine (hf.div (g := fun r ↦ 1 - r ^ n) (by fun_prop) hd).congr ?_
  intro r hr
  rw [Pi.div_apply, block_eq hn hr, mul_div_cancel_left₀ _ (hd r hr)]

/-- The Abel limit of the principal row is its unit density, also at level one. -/
theorem tendsto_density (hn : 0 < n) :
    Tendsto (fun r ↦ (1 - r) * principal n r) (𝓝[<] (1 : ℝ)) (𝓝 (density n)) := by
  let g (r : ℝ) := ∑ i ∈ range n, r ^ i
  have hg : g 1 = n := by simp [g]
  have hf : ContinuousAt (fun r ↦ block n r / g r) 1 := by
    refine ContinuousAt.div ?_ ?_ (by rw [hg]; exact Nat.cast_ne_zero.mpr hn.ne')
    · unfold block
      fun_prop
    · unfold g
      fun_prop
  have ht := hf.continuousWithinAt (s := Set.Iio 1) |>.tendsto
  rw [density, ← hg, ← block_one]
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  have hpos : 0 < g r := geom_sum_pos hr.1.le hn.ne'
  rw [block_eq hn hr, ← geom_sum_mul_neg, mul_assoc]
  exact mul_div_cancel_left₀ _ hpos.ne'

/-- Strictly smaller density gives the smaller reading at all weights sufficiently near one. -/
theorem eventually_lt_of_density_lt (hn : 0 < n) (hm : 0 < m) (h : density n < density m) :
    ∀ᶠ r in 𝓝[<] (1 : ℝ), principal n r < principal m r := by
  filter_upwards [(tendsto_density hn).eventually_lt (tendsto_density hm) h,
    self_mem_nhdsWithin] with r hr hr'
  exact (mul_lt_mul_iff_right₀ (sub_pos.mpr (show r < 1 from hr'))).mp hr

end TDCSG.Continuation.ExceptionalReading

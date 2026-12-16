/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.TriangleUniformOrdered
public import TDCSG.Walls.MaskThreeSharp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Sharp quadratic loss as a triangle flattens
-/

@[expose] public section

namespace TDCSG.Walls.TriangleUniform

open TriangleFilter Finset AddMonoidAlgebra
open scoped ComplexConjugate

noncomputable section

variable {P : Poly} {u v w p q : ℂ} {f : ℂ → ℂ} {M ε W C : ℝ}

private theorem independent_act (hi : Function.Injective (address p q))
    (hf : Summable f) (hm : (∑' z, ‖f z‖) ≤ M) (x : ℂ) :
    ‖act p q (P ^ 2) f x‖ ≤ energy 0 W P * M := by
  classical
  let F := fun i j ↦ ‖f (x + address p q i + address p q j)‖
  have hrow (i : Index) :
      ∑ j ∈ P.coeff.support, 1 / weight W (height 0 j) * F i j ≤ M := by
    let a := fun j ↦ x + address p q i + address p q j
    have ha : Function.Injective a := fun _ _ h ↦ hi (add_left_cancel h)
    have ht := hf.norm.sum_le_tsum (P.coeff.support.image a) (fun _ _ ↦ norm_nonneg _)
    rw [sum_image ha.injOn] at ht
    refine le_trans (sum_le_sum fun j _ ↦ ?_) (ht.trans hm)
    exact mul_le_of_le_one_left (norm_nonneg _) (one_div_le_one_div_of_le zero_lt_one
      (show 1 ≤ weight W (height 0 j) from le_add_of_nonneg_right (by positivity))
      |>.trans_eq (by norm_num))
  have h := weighted_sum F (fun _ _ ↦ norm_nonneg _)
    (fun i j ↦ by unfold F; rw [add_right_comm]) hrow
  rw [sq, act_mul]
  unfold act Finsupp.sum
  refine (norm_sum_le _ _).trans (le_trans ?_ h)
  refine sum_le_sum fun i _ ↦ ?_
  simp only [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, norm_mul, ← mul_assoc]

/-- The available decay at a given address map and triangle. -/
def Tail (p q : ℂ) (a b c L : ℝ) (d : ℕ) : Prop :=
  ∀ n : ℝ, 1 ≤ n →
    (1 + n * c) * n ^ d ≤ n * width n a b c * L ∨
      Function.Injective (address p q) ∧ n ^ d ≤ n * width n a b c * L

private theorem from_tail {u v w : ℂ} {n L B : ℝ} {d k : ℕ}
    (hp : p ≠ 0) (hc : 0 < ‖w‖) (ht : Tail p q ‖u‖ ‖v‖ ‖w‖ L d)
    (hl : 1 ≤ L) (hn : 1 ≤ n) (hb : 0 < B)
    (hi : Inside P (36 * 2 ^ k))
    (he : n * width n ‖u‖ ‖v‖ ‖w‖ * energy 0 (1 + n * ‖w‖) P ≤ B)
    (hf : Summable f) (hm : (∑' z, ‖f z‖) ≤ M) (x : ℂ) :
    ‖act p q (P ^ 2) f x‖ ≤ 8 * B * (L * M / n ^ d) := by
  have hM := (tsum_nonneg fun _ ↦ norm_nonneg _).trans hm
  have hE := energy_nonneg 0 (1 + n * ‖w‖) P
  have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ L * M by positivity)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  rcases ht n hn with h | ⟨hi', h⟩
  · refine (mul_le_mul_of_nonneg_right (square_act
      (show 1 ≤ 1 + n * ‖w‖ from le_add_of_nonneg_right (by positivity)) hi hp hf hm x)
      (by positivity : 0 ≤ n ^ d)).trans ?_
    linarith only [hh, mul_le_mul_of_nonneg_right h (mul_nonneg hE hM)]
  · refine (mul_le_mul_of_nonneg_right (independent_act (W := 1 + n * ‖w‖) hi' hf hm x)
      (by positivity : 0 ≤ n ^ d)).trans ?_
    linarith only [hh, mul_le_mul_of_nonneg_right h (mul_nonneg hE hM),
      show 0 ≤ B * (L * M) by positivity]

/-- A choice of decay rate from the two widths gives a homogeneous peak estimate. -/
theorem adaptive : ∃ C : ℝ, 0 < C ∧
    ∀ {u v w p q : ℂ}, p ≠ 0 → 0 < ‖w‖ → ‖w‖ ≤ ‖v‖ → ‖v‖ ≤ ‖u‖ →
      ‖u‖ < ‖v‖ + ‖w‖ → ‖u‖ + ‖v‖ + ‖w‖ = 1 →
      ∀ {f : ℂ → ℂ} {M ε : ℝ}, Summable f → (∑' z, ‖f z‖) ≤ M →
        (∀ z, ‖u * f z + v * f (z + p) + w * f (z + q)‖ ≤ ε) →
        ∀ x, ∀ {d : ℕ} {L : ℝ}, 0 < d → 1 ≤ L → Tail p q ‖u‖ ‖v‖ ‖w‖ L d →
          ‖f x‖ ^ (d + 1) ≤ ((2 * C) ^ d * 2 ^ (d + 1) * (C + 1)) * (L * M) * ε ^ d := by
  obtain ⟨K, hk, h⟩ := mean
  let B := 3000 ^ 2 * K
  let C := 584 * (B + 1)
  have hb : 0 < B := by unfold B; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro u v w p q hp hc hcb hba hg hs f M ε hf hm he x d L hd hL ht
  have hM := (tsum_nonneg fun _ ↦ norm_nonneg _).trans hm
  have hx := (hf.norm.le_tsum x (fun _ _ ↦ norm_nonneg _)).trans hm
  apply balance hd (norm_nonneg _) (hx.trans (le_mul_of_one_le_left hM hL))
    ((norm_nonneg _).trans (he x)) hC
  intro k
  have h₁ (j : ℕ) := energies hc hcb hg hs (u := u) (v := v) (w := w) rfl rfl rfl j
    (h hc hcb hba hg hs rfl rfl rfl j)
  have h₂ (j : ℕ) :
      ∑ i ∈ (inverseStep (symbol u v w) (dual u v w) j).coeff.support,
        ‖(inverseStep (symbol u v w) (dual u v w) j).coeff i‖ ≤ C * ((2 ^ j : ℕ) : ℝ) := by
    refine inverse_mass hb ?_ (inverse_inside (inside_symbol ..) (inside_dual ..) j) (h₁ j).2
    unfold width
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  have h₃ : ∀ z, ‖act p q (symbol u v w) f z‖ ≤ ε := by simpa only [symbol_act] using he
  have herr := error hC h₃ h₂ x k
  have hn : 1 ≤ ((2 ^ k : ℕ) : ℝ) := by push_cast; exact one_le_pow₀ (by norm_num)
  have hrem := from_tail hp hc ht hL hn hb
    (half_inside (inside_symbol ..) (inside_dual ..) k) (h₁ k).1 hf hm x
  push_cast at herr hrem
  refine (norm_le_norm_sub_add (f x) _).trans ((add_le_add herr hrem).trans ?_)
  have h₄ : 8 * B ≤ C := by unfold C; linarith
  linarith only [mul_le_mul_of_nonneg_right h₄ (show 0 ≤ L * M / ((2 : ℝ) ^ k) ^ d by positivity)]
/-- The gap enters the quadratic bound through the ratio to the smallest
tap. With independent addresses even this loss disappears. -/
theorem angle : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ {u v w p q : ℂ}, p ≠ 0 → 0 < ‖w‖ → ‖w‖ ≤ ‖v‖ → ‖v‖ ≤ ‖u‖ →
      ‖u‖ < ‖v‖ + ‖w‖ → ‖u‖ + ‖v‖ + ‖w‖ = 1 →
      ∀ {f : ℂ → ℂ} {M ε : ℝ}, Summable f → (∑' z, ‖f z‖) ≤ M →
        (∀ z, ‖u * f z + v * f (z + p) + w * f (z + q)‖ ≤ ε) →
        ∀ x, let g := ‖v‖ + ‖w‖ - ‖u‖
             ‖f x‖ ^ 2 ≤ A * √(‖w‖ / g) * M * ε ∧
               (Function.Injective (address p q) → ‖f x‖ ^ 2 ≤ A * M * ε ∧
                 ‖f x‖ ^ 3 ≤ B * (1 / √(‖w‖ * g)) * M * ε ^ 2) := by
  obtain ⟨C, hc, h⟩ := adaptive
  let D (d : ℕ) := (2 * C) ^ d * 2 ^ (d + 1) * (C + 1)
  refine ⟨D 1, D 2, by unfold D; positivity, by unfold D; positivity, ?_⟩
  intro u v w p q hp hw hwv hvu hg hs f M ε hf hm he x g
  have hg₀ : 0 < g := sub_pos.mpr hg
  have hg₁ : g ≤ ‖w‖ := by unfold g; linarith
  have hw₁ : ‖w‖ ≤ 1 := by linarith [norm_nonneg u, norm_nonneg v]
  have h₁ : 1 ≤ √(‖w‖ / g) := Real.one_le_sqrt.mpr ((one_le_div hg₀).mpr hg₁)
  have h₂ : 1 ≤ 1 / √(‖w‖ * g) := (one_le_div (by positivity)).mpr
    (Real.sqrt_le_one.mpr ((mul_le_of_le_one_right hw.le (hg₁.trans hw₁)).trans hw₁))
  have h₃ : √(‖w‖ * g) * √(‖w‖ / g) = ‖w‖ := by
    rw [← Real.sqrt_mul (by positivity), show ‖w‖ * g * (‖w‖ / g) = ‖w‖ ^ 2 by field_simp,
      Real.sqrt_sq hw.le]
  constructor
  · have ht : Tail p q ‖u‖ ‖v‖ ‖w‖ √(‖w‖ / g) 1 := by
      intro n hn
      left
      rw [pow_one, mul_comm _ n, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [width, add_mul, mul_assoc, h₃]
      exact add_le_add (one_le_mul_of_one_le_of_one_le
        (le_add_of_nonneg_right (Real.sqrt_nonneg _)) h₁) le_rfl
    simpa only [D, pow_one, mul_assoc] using h hp hw hwv hvu hg hs hf hm he x
      (by decide : 0 < 1) h₁ ht
  intro hi
  have ht : Tail p q ‖u‖ ‖v‖ ‖w‖ 1 1 := by
    intro n hn
    right
    refine ⟨hi, ?_⟩
    rw [pow_one, mul_one]
    exact le_mul_of_one_le_right (by positivity)
      (le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))
  have ht' : Tail p q ‖u‖ ‖v‖ ‖w‖ (1 / √(‖w‖ * g)) 2 := by
    intro n hn
    right
    refine ⟨hi, ?_⟩
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  constructor
  · simpa only [D, pow_one, one_mul] using h hp hw hwv hvu hg hs hf hm he x
      (by decide : 0 < 1) le_rfl ht
  · simpa only [D, mul_assoc] using h hp hw hwv hvu hg hs hf hm he x (by decide : 0 < 2) h₂ ht'

/-- For every gap up to one there is a finite signal forcing the
inverse-square-root loss on the same three sites. -/
theorem angle_lower {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ (f : ℂ → ℂ) (M : ℝ), (Function.support f).Finite ∧ Summable f ∧
      0 < M ∧ (∑' z, ‖f z‖) ≤ M ∧
      (∀ z, ‖2 * f z - (3 - (η : ℂ)) * f (z - 1) + f (z - 3)‖ ≤ 13) ∧
      √(1 / η) * M * 13 ≤ 130 * ‖f 0‖ ^ 2 := by
  let N := ⌊√(1 / η)⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by
    rw [Nat.cast_one]
    exact Real.one_le_sqrt.mpr ((one_le_div hη).mpr hη'))
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have h₁ : η * (N : ℝ) ^ 2 ≤ 1 := by
    have hl : (N : ℝ) ≤ √(1 / η) := Nat.floor_le (by positivity)
    rw [mul_comm, ← le_div_iff₀ hη]
    exact (pow_le_pow_left₀ (by positivity) hl 2).trans_eq (Real.sq_sqrt (by positivity))
  have h₂ : √(1 / η) ≤ 2 * N := by
    have hh : √(1 / η) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  obtain ⟨f, hs, hf, hm, hx, hb, hr⟩ := MaskPower.box_signal 2 N hN
  refine ⟨f, 5 * (N : ℝ) ^ 3, hs, hf, by positivity, by norm_num at hm; exact hm, ?_, ?_⟩
  · intro z
    rw [show 2 * f z - (3 - (η : ℂ)) * f (z - 1) + f (z - 3) =
        (2 * f z - 3 * f (z - 1) + f (z - 3)) + (η : ℂ) * f (z - 1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le]
    linarith only [MaskThree.skipped_residual hr z,
      (mul_le_mul_of_nonneg_left (hb (z - 1)) hη.le).trans h₁]
  · rw [hx]
    linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (N : ℝ) ^ 3 by positivity)]

end

end TDCSG.Walls.TriangleUniform

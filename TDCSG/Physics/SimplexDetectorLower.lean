/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SimplexDetectorScalar
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Universal lower bound for a positive measurement

Sum three entries of each effect. Testing positivity on `k • w j + w i`
proves the upper bound on the last entry without a trace or dimension hypothesis.
Only the correct-label errors are needed.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace TDCSG.Physics.Holography.SimplexDetector

variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {k a b t y D E : ℝ} {v : H} {w : ι → H}

/-- A regular unit simplex with a perpendicular unit vector. The ambient
space may contain additional dimensions. -/
structure Frame (k : ℝ) (v : H) (w : ι → H) : Prop where
  large : 2 ≤ k
  count : (Fintype.card ι : ℝ) = k + 1
  unit : ⟪v, v⟫_ℂ = 1
  perp : ∀ i, ⟪v, w i⟫_ℂ = 0
  gram : ∀ i j, ⟪w i, w j⟫_ℂ = if i = j then 1 else -(1 / (k : ℂ))
  center : ∑ i, w i = 0

/-- Left detector state for a matched label. -/
def state (a b : ℝ) (v : H) (w : ι → H) (i : ι) := (a : ℂ) • v + (b : ℂ) • w i

/-- One positive measurement approximates all sector projectors within squared error
`E`. The differences are taken in the ambient space before any compression. -/
def Feasible (u : ι → H) (E : ℝ) : Prop :=
  ∃ F : ι → H →ₗ[ℂ] H, (∀ i, (F i).IsPositive) ∧ (∑ i, F i) = 1 ∧
    ∀ i j, ‖F i (u j) - (if i = j then u j else 0)‖ ^ 2 ≤ E

namespace Frame

variable (h : Frame k v w)
include h

theorem pos : 0 < k := by linarith [h.large]

theorem perp' (i : ι) : ⟪w i, v⟫_ℂ = 0 := by rw [← inner_conj_symm, h.perp, map_zero]

theorem diag (i : ι) : ⟪w i, w i⟫_ℂ = 1 := by rw [h.gram, ite_eq_left rfl]

theorem norm_state (i : ι) (x z : ℝ) : ‖state x z v w i‖ ^ 2 = x ^ 2 + z ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [state, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    h.unit, h.perp, h.perp', h.diag]
  simp [pow_two]

variable {F : ι → H →ₗ[ℂ] H}

omit h [DecidableEq ι] in
private theorem total (hF : ∑ i, F i = 1) {x : H} (hx : ⟪x, x⟫_ℂ = 1) :
    ∑ i, (⟪F i x, x⟫_ℂ).re = 1 := by
  rw [← Complex.re_sum, ← sum_inner, ← LinearMap.sum_apply, hF, one_apply_eq_self, hx]
  rfl

omit h [DecidableEq ι] in
private theorem quadratic {T : H →ₗ[ℂ] H} (hT : T.IsPositive) (x z : H) (s : ℝ) :
    (⟪T ((s : ℂ) • x + z), (s : ℂ) • x + z⟫_ℂ).re =
      s ^ 2 * (⟪T x, x⟫_ℂ).re + 2 * s * (⟪T x, z⟫_ℂ).re + (⟪T z, z⟫_ℂ).re := by
  have hs : (⟪T z, x⟫_ℂ).re = (⟪T x, z⟫_ℂ).re := by
    rw [hT.isSymmetric z x]
    exact inner_re_symm (𝕜 := ℂ) _ _
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  simp [hs]
  ring

private theorem parabola (hp : ∀ i, (F i).IsPositive) (hF : ∑ i, F i = 1) :
    (∑ i, (⟪F i v, w i⟫_ℂ).re) ^ 2 ≤ ∑ i, (⟪F i (w i), w i⟫_ℂ).re := by
  let s := -(∑ i, (⟪F i v, w i⟫_ℂ).re)
  have he (i : ι) : 0 ≤ (⟪F i ((s : ℂ) • v + w i), (s : ℂ) • v + w i⟫_ℂ).re :=
    (hp i).re_inner_nonneg_left _
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ he i)
  simp_rw [fun i ↦ quadratic (hp i), Finset.sum_add_distrib, ← Finset.mul_sum,
    total hF h.unit] at hn
  dsimp [s] at hn
  linarith

private theorem trace_bound (hp : ∀ i, (F i).IsPositive) (i : ι) :
    (k + 1) * (⟪F i (w i), w i⟫_ℂ).re ≤ k * ∑ j, (⟪F i (w j), w j⟫_ℂ).re := by
  let g := fun j ↦ (⟪F i ((k : ℂ) • w j + w i), (k : ℂ) • w j + w i⟫_ℂ).re
  have hg (j : ι) (_ : j ∈ Finset.univ) : 0 ≤ g j := (hp i).re_inner_nonneg_left _
  have he := Finset.single_le_sum hg (Finset.mem_univ i)
  have hz : ∑ j, (⟪F i (w j), w i⟫_ℂ).re = 0 := by
    rw [← Complex.re_sum, ← sum_inner, ← map_sum, h.center, map_zero, inner_zero_left]
    rfl
  simp only [g, quadratic (hp i), Finset.sum_add_distrib, ← Finset.mul_sum, hz,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h.count] at he
  apply le_of_mul_le_mul_left _ h.pos
  linarith

private theorem cap (hp : ∀ i, (F i).IsPositive) (hF : ∑ i, F i = 1) :
    ∑ i, (⟪F i (w i), w i⟫_ℂ).re ≤ k := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h.trace_bound hp i
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm] at he
  simp_rw [fun j ↦ total hF (h.diag j), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    h.count] at he
  apply le_of_mul_le_mul_left _ (show 0 < k + 1 by linarith [h.pos])
  linarith

private theorem test (hp : ∀ i, (F i).IsPositive) (i : ι) (x z : ℝ)
    (he : ‖F i (state a b v w i) - state a b v w i‖ ^ 2 ≤ E) :
    2 * (k + 1) * (x * (a - a * (⟪F i v, v⟫_ℂ).re - b * (⟪F i v, w i⟫_ℂ).re) +
      z * (b - a * (⟪F i v, w i⟫_ℂ).re - b * (⟪F i (w i), w i⟫_ℂ).re)) ≤
        (k + 1) ^ 2 * E + (x ^ 2 + z ^ 2) := by
  let u := state a b v w i
  let e := ((k + 1 : ℝ) : ℂ) • (u - F i u)
  have hn : ‖e‖ ^ 2 ≤ (k + 1) ^ 2 * E := by
    unfold e
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
  have ht := sq_nonneg ‖e - state x z v w i‖
  rw [norm_sub_sq (𝕜 := ℂ), h.norm_state] at ht
  have hs : (⟪F i (w i), v⟫_ℂ).re = (⟪F i v, w i⟫_ℂ).re := by
    rw [(hp i).isSymmetric]
    exact inner_re_symm (𝕜 := ℂ) _ _
  have hr : (⟪e, state x z v w i⟫_ℂ).re = (k + 1) *
      (x * (a - a * (⟪F i v, v⟫_ℂ).re - b * (⟪F i v, w i⟫_ℂ).re) +
        z * (b - a * (⟪F i v, w i⟫_ℂ).re - b * (⟪F i (w i), w i⟫_ℂ).re)) := by
    simp only [e, u, state, map_add, map_smul, inner_sub_left, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, h.unit, h.perp, h.perp', h.diag]
    simp [hs]
    ring
  change 0 ≤ ‖e‖ ^ 2 - 2 * (⟪e, state x z v w i⟫_ℂ).re + _ at ht
  linarith only [ht, hr, hn]

/-- Even testing only the correct labels forces the certificate's squared error.
No symmetry under permutations of labels is assumed. -/
theorem lower (c : Certificate k a b t y D) (hp : ∀ i, (F i).IsPositive)
    (hF : ∑ i, F i = 1) (he : ∀ i, ‖F i (state a b v w i) - state a b v w i‖ ^ 2 ≤ E) :
    D / (k + 1) ^ 2 ≤ E := by
  have hs := c.support _ _ (h.parabola hp hF) (h.cap hp hF)
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    h.test hp i (axis k a b t) (planar k a b t y) (he i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h.count, total hF h.unit, c.size] at ht
  have hk : 0 < k + 1 := by linarith [h.pos]
  apply (div_le_iff₀ (sq_pos_of_pos hk)).mpr
  apply le_of_mul_le_mul_left _ hk
  have hs' := mul_le_mul_of_nonneg_left hs hk.le
  unfold axis planar at hs' ht
  linarith only [ht, hs']

end Frame

end TDCSG.Physics.Holography.SimplexDetector

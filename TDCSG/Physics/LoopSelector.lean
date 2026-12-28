/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.SimplexDetectorThree
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Positive selector errors for a controlled overlap

The left labels use two interference outputs and a known reference in orthogonal
flags. The code keeps orthonormal right labels. The least squared error is
computed for the actual coherent code, with arbitrary positive effects.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace TensorProduct

namespace TDCSG.Physics.Holography.LoopSelector

open SimplexDetector

variable {ι A H K : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Three mutually orthogonal flags with the same payload space. -/
abbrev Flags (V : Type*) := WithLp 2 (V × WithLp 2 (V × V))

/-- Place three payloads in the flags. -/
def flags {V : Type*} (a b c : V) : Flags V :=
  WithLp.toLp 2 (a, WithLp.toLp 2 (b, c))

theorem inner_flags {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (a b c d e f : V) :
    ⟪flags a b c, flags d e f⟫_ℂ = ⟪a, d⟫_ℂ + (⟪b, e⟫_ℂ + ⟪c, f⟫_ℂ) := rfl

/-- The output in the first branch of the interference of two inputs with a relative phase. -/
def constructive (X Y : H) (phase : ℂ) : H := (2 : ℂ)⁻¹ • (X + phase • Y)

/-- The output in the second orthogonal branch of the interference. -/
def destructive (X Y : H) (phase : ℂ) : H := (2 : ℂ)⁻¹ • (X - phase • Y)

/-- The real quadrature selected by a relative phase. -/
def quadrature (X Y : H) (phase : ℂ) : ℝ := (phase * ⟪X, Y⟫_ℂ).re

/-- The known parameter `q` is the probability assigned to the simplex reference.
The preparation uses no overlap value. -/
def labels (s e : ι → A) (X Y : H) (phase : ℂ) (q : ℝ) (i : ι) :
    Flags (A ⊗[ℂ] H) :=
  flags (s i ⊗ₜ[ℂ] ((Real.sqrt (1 - q) : ℂ) • constructive X Y phase))
    (e i ⊗ₜ[ℂ] ((Real.sqrt (1 - q) : ℂ) • destructive X Y phase))
    (s i ⊗ₜ[ℂ] ((Real.sqrt q : ℂ) • X))

/-- Total weight of the two simplex blocks. -/
def simplexWeight (q x : ℝ) : ℝ := q + (1 - q) * (1 + x) / 2

/-- The optimal error for reference weight one half, as a function of a quadrature. -/
def error (m x : ℝ) : ℝ := (3 + x) ^ 2 / (16 * m ^ 2)

theorem abs_quadrature_le_one {X Y : H} {phase : ℂ}
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hphase : ‖phase‖ = 1) :
    |quadrature X Y phase| ≤ 1 := by
  calc
    _ ≤ ‖phase * ⟪X, Y⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ 1 := by simpa [norm_mul, hphase, hX, hY] using
      (norm_inner_le_norm X Y : ‖⟪X, Y⟫_ℂ‖ ≤ ‖X‖ * ‖Y‖)

private theorem inner_constructive {X Y : H} {phase : ℂ}
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hphase : ‖phase‖ = 1) :
    ⟪constructive X Y phase, constructive X Y phase⟫_ℂ =
      ((1 + quadrature X Y phase) / 2 : ℝ) := by
  have hZ : ‖phase • Y‖ = 1 := by rw [norm_smul, hphase, hY, mul_one]
  have hsum : ⟪X, phase • Y⟫_ℂ + ⟪phase • Y, X⟫_ℂ =
      2 * (quadrature X Y phase : ℂ) := by
    rw [show ⟪phase • Y, X⟫_ℂ = star ⟪X, phase • Y⟫_ℂ from
      (inner_conj_symm (𝕜 := ℂ) (phase • Y) X).symm]
    simp only [inner_smul_right]
    change (phase * ⟪X, Y⟫_ℂ) + star (phase * ⟪X, Y⟫_ℂ) =
      2 * ((phase * ⟪X, Y⟫_ℂ).re : ℂ)
    generalize phase * ⟪X, Y⟫_ℂ = z
    apply Complex.ext <;> simp [two_mul]
  have hXX : ⟪X, X⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hX]
  have hZZ : ⟪phase • Y, phase • Y⟫_ℂ = 1 := by
    simp [inner_self_eq_norm_sq_to_K, hZ]
  rw [constructive, inner_smul_left, inner_smul_right, inner_add_add_self, hXX, hZZ]
  push_cast
  norm_num [map_ofNat]
  linear_combination hsum / 4

private theorem inner_destructive {X Y : H} {phase : ℂ}
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hphase : ‖phase‖ = 1) :
    ⟪destructive X Y phase, destructive X Y phase⟫_ℂ =
      ((1 - quadrature X Y phase) / 2 : ℝ) := by
  simpa [destructive, constructive, quadrature, neg_smul, sub_eq_add_neg] using
    inner_constructive (phase := -phase) hX hY (by simpa using hphase)

/-- The flagged states are unit with a known common real overlap. -/
theorem common {v : A} {s e : ι → A} {k q : ℝ} {X Y : H} {phase : ℂ}
    (hs : Frame k v s) (he : Orthonormal ℂ e) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hphase : ‖phase‖ = 1) :
    Common (labels s e X Y phase q) (-simplexWeight q (quadrature X Y phase) / k) := by
  intro i j
  have hX' : ⟪X, X⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hX]
  have hcross : ∀ (t : ℝ) (ht : 0 ≤ t) (z : H),
      ⟪(Real.sqrt t : ℂ) • z, (Real.sqrt t : ℂ) • z⟫_ℂ = (t : ℂ) * ⟪z, z⟫_ℂ := by
    intro t ht z
    simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← pow_two,
      ← Complex.ofReal_pow, Real.sq_sqrt ht]
  simp only [labels, inner_flags, TensorProduct.inner_tmul, hcross _ hq.1,
    hcross _ (sub_nonneg.mpr hq.2), inner_constructive hX hY hphase,
    inner_destructive hX hY hphase, hX', hs.gram, orthonormal_iff_ite.mp he, simplexWeight]
  push_cast
  split_ifs <;> ring

private theorem weight_mem {q x : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (hx : |x| ≤ 1) :
    simplexWeight q x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  obtain ⟨hq₀, hq₁⟩ := hq
  constructor
  · exact add_nonneg hq₀ (div_nonneg (mul_nonneg (sub_nonneg.mpr hq₁) (by linarith)) (by norm_num))
  · unfold simplexWeight
    nlinarith [mul_nonneg (sub_nonneg.mpr hq₁) (sub_nonneg.mpr hu)]

/-- The weight-one endpoint has orthogonal reference axis in the last flag.
This proves attainment and the lower bound even for singular flagged left labels. -/
private theorem endpoint {v : A} {s e : ι → A} {k q : ℝ} {X Y : H} {phase : ℂ} {g : ι → K}
    (hs : Frame k v s) (he : Orthonormal ℂ e) (hg : Orthonormal ℂ g)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hphase : ‖phase‖ = 1)
    (hp : simplexWeight q (quadrature X Y phase) = 1) :
    IsLeast {E | Realizable (labels s e X Y phase q) g E} (optimum k (-1 / k)) := by
  let w := labels s e X Y phase q
  let a : Flags (A ⊗[ℂ] H) := flags 0 0 (v ⊗ₜ[ℂ] X)
  have hc := common hs he hq hX hY hphase
  rw [hp] at hc
  have hk := hs.pos.ne'
  have hk' := Complex.ofReal_ne_zero.mpr hk
  have hm : (k : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (show k + 1 ≠ 0 by linarith [hs.large])
  have hcast : ((Fintype.card ι : ℕ) : ℂ) = (k : ℂ) + 1 := by exact_mod_cast hs.count
  have hw : Frame k a w := by
    refine ⟨hs.large, hs.count, ?_, ?_, ?_, ?_⟩
    · dsimp only [a]
      rw [inner_flags]
      simp only [inner_zero_left, zero_add, TensorProduct.inner_tmul, hs.unit, one_mul]
      rw [inner_self_eq_norm_sq_to_K, hX]
      norm_num
    · intro i
      dsimp only [a, w, labels]
      rw [inner_flags, inner_zero_left, inner_zero_left, zero_add, zero_add,
        TensorProduct.inner_tmul, hs.perp, zero_mul]
    · intro i j
      simpa [neg_div] using hc i j
    · apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      simp only [sum_inner, inner_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hrow (j : ι) : ⟪w j, w i⟫_ℂ =
          (if i = j then (1 + 1 / (k : ℂ)) else 0) - 1 / (k : ℂ) := by
        by_cases hij : i = j
        · subst j
          rw [hc i i, ite_eq_left rfl, ite_eq_left rfl]
          ring
        · rw [hc j i, ite_eq_right (Ne.symm hij), ite_eq_right hij]
          push_cast
          ring
      simp only [hrow, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcast]
      field_simp
      ring
  have h₀ : (1 + k * (-1 / k)) / (k + 1) = 0 := by field_simp; ring
  have h₁ : k * (1 - (-1 / k)) / (k + 1) = 1 := by
    field_simp [show k + 1 ≠ 0 by linarith [hs.large]]
    ring
  have hstate : state 0 1 a w = w := by
    funext i
    simp [state]
  simpa only [h₀, h₁, Real.sqrt_zero, Real.sqrt_one, hstate] using
    hw.optimal_record (r := -1 / k) le_rfl (by
      have := hs.pos
      apply (div_le_iff₀ this).2
      linarith [hs.large]) hg

/-- The least squared detector error over positive effects on the prepared left
space, including leakage and arbitrary logical superpositions. -/
theorem optimal_mix {v : A} {s e : ι → A} {k q : ℝ} {X Y : H} {phase : ℂ} {g : ι → K}
    (hs : Frame k v s) (he : Orthonormal ℂ e) (hg : Orthonormal ℂ g)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hphase : ‖phase‖ = 1) :
    IsLeast {E | Realizable (labels s e X Y phase q) g E}
      (simplexWeight q (quadrature X Y phase) ^ 2 / (k + 1) ^ 2) := by
  let p := simplexWeight q (quadrature X Y phase)
  change IsLeast _ (p ^ 2 / (k + 1) ^ 2)
  have hp := weight_mem hq (abs_quadrature_le_one hX hY hphase)
  change p ∈ Set.Icc (0 : ℝ) 1 at hp
  have h₀ : -p / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.1) hs.pos.le
  have hopt : optimum k (-p / k) = p ^ 2 / (k + 1) ^ 2 := by
    have hm : k * (-p / k) = -p := by field_simp [hs.pos.ne']
    simp [optimum, h₀, hm]
  rw [← hopt]
  rcases hp.2.eq_or_lt with h | h
  · have hend := endpoint hs he hg hq hX hY hphase h
    simpa only [h] using hend
  · exact SimplexDetector.optimal hs.large hs.count (by
      apply (div_lt_div_iff_of_pos_right hs.pos).2
      linarith) (h₀.trans_lt zero_lt_one) (common hs he hq hX hY hphase) hg

/-- Equal reference and interference weights yield the stable two-setting response. -/
theorem optimal {v : A} {s e : ι → A} {k : ℝ} {X Y : H} {phase : ℂ} {g : ι → K}
    (hs : Frame k v s) (he : Orthonormal ℂ e) (hg : Orthonormal ℂ g)
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hphase : ‖phase‖ = 1) :
    IsLeast {E | Realizable (labels s e X Y phase (1 / 2)) g E}
      (error (k + 1) (quadrature X Y phase)) := by
  convert optimal_mix hs he hg (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1) hX hY hphase using 1
  unfold error simplexWeight
  field_simp [show k + 1 ≠ 0 by linarith [hs.large]]
  ring

/-- Use a unitary transport on one unit input, fixed triangle tags and three right letters. -/
theorem optimal_three {X : H} (hX : ‖X‖ = 1) (U : H ≃ₗᵢ[ℂ] H) {phase : ℂ}
    (hphase : ‖phase‖ = 1) :
    IsLeast {E | Realizable
      (labels Three.triangle Three.basis X (U X) phase (1 / 2)) Three.basis E}
      (error 3 (quadrature X (U X) phase)) := by
  have hY : ‖U X‖ = 1 := by rw [U.norm_map, hX]
  simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using
    optimal Three.frame Three.orthonormal Three.orthonormal hX hY hphase

end TDCSG.Physics.Holography.LoopSelector

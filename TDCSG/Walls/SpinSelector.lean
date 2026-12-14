/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.SpinSelectorBasic
public import TDCSG.Physics.HolographyDisk
public import TDCSG.Physics.LoopSelectorInverse

/-!
# Positive selectors for controlled spin transport

Two lifted words act on a common prepared site ket. The positive selector
optimum reads quadratures of the overlap of the two arms. Transported disk
probes specialize this construction to binary phases.
-/

public noncomputable section

open Complex Equiv Set
open scoped ComplexConjugate InnerProductSpace
open TDCSG.CriticalRadius TDCSG.Family TDCSG.Physics.Holography
  TDCSG.InfiniteErasure.SingleExcitation

namespace TDCSG.SpinSelector

open SimplexDetector LoopSelector

variable {n : ℕ} {r : ℝ} {z : ℂ}

theorem relative_loop (hn : n ≠ 0) (hr : 0 < r) {u v : List Letter}
    (hend : applyWord n r u z = applyWord n r v z) :
    applyWord n r (v ++ u.reverse.map inverseLetter) z = z ∧
      pathPhase n r (v ++ u.reverse.map inverseLetter) z =
        conj (pathPhase n r u z) * pathPhase n r v z := by
  have hy : (wordLift n r u).val.1.symm ((wordLift n r v).val.1 z) = z := by
    rw [wordLift_fst hr.le, ← hend, ← wordLift_fst hr.le, Equiv.symm_apply_apply]
  constructor
  · rw [← wordLift_fst hr.le, wordLift_append, wordLift_reverse, Subgroup.coe_mul,
      Prod.fst_mul, Subgroup.coe_inv, Prod.fst_inv, Perm.mul_apply]
    exact hy
  · rw [pathPhase, wordLift_append, wordLift_reverse, Subgroup.coe_mul,
      spinLiftPhase_mul hn hr (wordLift n r u)⁻¹.property (wordLift n r v).property,
      Subgroup.coe_inv, spinLiftPhase_inv hn hr (wordLift n r u).property, hy]
    exact congrArg (· * pathPhase n r v z) (Complex.inv_eq_conj (norm_pathPhase hn hr u z))

private theorem norm_transport_ket (hn : n ≠ 0) (hr : 0 < r) (w : List Letter) (z : ℂ) :
    ‖transport hn hr w (ket z)‖ = 1 := by
  rw [LinearIsometryEquiv.norm_map]
  simp [ket, lp.norm_single]

/-- The least squared error of the triangle selector when its two arms apply the
specified lifts to the same site ket. The reference flag has probability `q`. -/
@[expose] def IsOptimum (hn : n ≠ 0) (hr : 0 < r) (u v : List Letter) (z : ℂ)
    (α : ℂ) (q E : ℝ) : Prop :=
  IsLeast {e | Realizable
    (labels Three.triangle Three.basis (transport hn hr u (ket z))
      (transport hn hr v (ket z)) α q) Three.basis e} E

theorem optimal (hn : n ≠ 0) (hr : 0 < r) (u v : List Letter) (z : ℂ)
    {α : ℂ} (hα : ‖α‖ = 1) {q : ℝ} (hq : q ∈ Icc 0 1) :
    IsOptimum hn hr u v z α q
      (simplexWeight q
        (quadrature (transport hn hr u (ket z)) (transport hn hr v (ket z)) α) ^ 2 / 9) := by
  simpa only [IsOptimum, show ((2 : ℝ) + 1) ^ 2 = 9 by norm_num] using
    optimal_mix Three.frame Three.orthonormal Three.orthonormal hq
      (norm_transport_ket hn hr u z) (norm_transport_ket hn hr v z) hα

/-- Uncontrolled rephasings of the arm outputs change exactly the relative
setting, so interpreting a selector reading requires calibrating that phase. -/
theorem quadrature_rephased {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (X Y : H) (α c d : ℂ) :
    quadrature (c • X) (d • Y) α = quadrature X Y (α * conj c * d) := by
  simp only [quadrature, inner_smul_left, inner_smul_right]
  congr 1
  ring

/-- The balanced selector obtains the uniformly stable quadrature response. -/
theorem optimal_balanced (hn : n ≠ 0) (hr : 0 < r) (u v : List Letter) (z : ℂ)
    {α : ℂ} (hα : ‖α‖ = 1) :
    IsOptimum hn hr u v z α (1 / 2)
      (error 3 (quadrature (transport hn hr u (ket z)) (transport hn hr v (ket z)) α)) := by
  simpa only [IsOptimum, show (2 : ℝ) + 1 = 3 by norm_num] using
    LoopSelector.optimal Three.frame Three.orthonormal Three.orthonormal
      (norm_transport_ket hn hr u z) (norm_transport_ket hn hr v z) hα

/-- The two calibrated settings recover the relative phase of the closed comparison word. -/
theorem recover_relative (hn : n ≠ 0) (hr : 0 < r) {u v : List Letter}
    (hend : applyWord n r u z = applyWord n r v z) {E₀ E₁ t₀ t₁ ε₀ ε₁ : ℝ}
    (hE₀ : IsOptimum hn hr u v z 1 (1 / 2) E₀)
    (hE₁ : IsOptimum hn hr u v z (-I) (1 / 2) E₁)
    (h₀ : |t₀ - E₀| ≤ ε₀) (h₁ : |t₁ - E₁| ≤ ε₁) :
    ‖readAmplitude 3 t₀ t₁ - pathPhase n r (v ++ u.reverse.map inverseLetter) z‖ ≤
      36 * Real.sqrt (ε₀ ^ 2 + ε₁ ^ 2) := by
  have hoverlap := inner_transport hn hr u v z
  rw [ite_eq_left hend] at hoverlap
  rw [(relative_loop hn hr hend).2, ← hoverlap]
  simpa only [show (2 : ℝ) + 1 = 3 by norm_num, show 4 * (3 : ℝ) ^ 2 = 36 by norm_num] using
    recover Three.frame Three.orthonormal Three.orthonormal
      (norm_transport_ket hn hr u z) (norm_transport_ket hn hr v z) hE₀ hE₁ h₀ h₁

/-- A literal disk word for the conjugated full turn implementing a transported membership test. -/
def probeWord (hn : n ≠ 0) (hr : 0 < r) (t : Probe n r) : List Letter :=
  (wordLift_surjective n r ⟨_, reading_lift hn hr t⟩).choose

theorem wordLift_probe (hn : n ≠ 0) (hr : 0 < r) (t : Probe n r) :
    wordLift n r (probeWord hn hr t) = ⟨_, reading_lift hn hr t⟩ :=
  (wordLift_surjective n r _).choose_spec

@[simp]
theorem applyWord_probe (hn : n ≠ 0) (hr : 0 < r) (t : Probe n r) (z : ℂ) :
    applyWord n r (probeWord hn hr t) z = z := by
  rw [← wordLift_fst hr.le, wordLift_probe]
  rfl

theorem pathPhase_probe (hn : n ≠ 0) (hr : 0 < r) (t : Probe n r) (z : ℂ) :
    pathPhase n r (probeWord hn hr t) z = if reading t z then -1 else 1 := by
  cases h : reading t z <;> simp [pathPhase, wordLift_probe, spinLiftPhase, signPerm_apply, h]

/-- Prepending a transported disk test modulates the source by its membership sign.
The compared word can end at a different site than the source. -/
theorem inner_transport_probe_append (hn : n ≠ 0) (hr : 0 < r) (t : Probe n r)
    (w : List Letter) (z : ℂ) :
    ⟪transport hn hr w (ket z), transport hn hr (probeWord hn hr t ++ w) (ket z)⟫_ℂ =
      if reading t z then -1 else 1 := by
  have hs : ‖pathPhase n r w z‖ = 1 := norm_pathPhase hn hr w z
  have hu : conj (pathPhase n r w z) * pathPhase n r w z = 1 := by
    rw [mul_comm, Complex.mul_conj', hs]
    norm_num
  have hphase : pathPhase n r (probeWord hn hr t ++ w) z =
      pathPhase n r w z * pathPhase n r (probeWord hn hr t) z := by
    simp only [pathPhase, wordLift_append, Subgroup.coe_mul,
      spinLiftPhase_mul hn hr (wordLift n r w).property
        (wordLift n r (probeWord hn hr t)).property, wordLift_fst hr.le, applyWord_probe]
  rw [inner_transport, applyWord_append, applyWord_probe, ite_eq_left rfl, hphase,
    ← mul_assoc, hu, one_mul, pathPhase_probe]

/-- One real selector setting reads the sign. The two possible squared optima
are `q^2 / 9` and `1 / 9`, including the preparation without a third flag. -/
theorem optimal_probe (hn : n ≠ 0) (hr : 0 < r) (t : Probe n r) (w : List Letter) (z : ℂ)
    {q : ℝ} (hq : q ∈ Icc 0 1) :
    IsOptimum hn hr w (probeWord hn hr t ++ w) z 1 q
      (if reading t z then q ^ 2 / 9 else 1 / 9) := by
  convert optimal hn hr w (probeWord hn hr t ++ w) z (by simp : ‖(1 : ℂ)‖ = 1) hq using 1
  rw [quadrature, inner_transport_probe_append]
  cases reading t z
  · simp [simplexWeight]
    ring
  · simp [simplexWeight]

/-- Threshold decoding for one squared optimum under absolute deterministic noise. -/
theorem reading_eq_true_iff_lt (hn : n ≠ 0) (hr : 0 < r) (t : Probe n r) (w : List Letter)
    (z : ℂ) {q E y ε : ℝ} (hq : q ∈ Icc 0 1)
    (hE : IsOptimum hn hr w (probeWord hn hr t ++ w) z 1 q E) (hy : |y - E| ≤ ε)
    (hε : ε < (1 - q ^ 2) / 18) :
    reading t z = true ↔ y < (1 + q ^ 2) / 18 := by
  rw [hE.unique (optimal_probe hn hr t w z hq)] at hy
  cases h : reading t z
  · simp only [h, Bool.false_eq_true, ite_false] at hy
    simp only [Bool.false_eq_true, false_iff, not_lt]
    linarith [(abs_le.mp hy).1]
  · simp only [h, ite_true] at hy
    simp only [true_iff]
    linarith [(abs_le.mp hy).2]

/-- A single noisy real reading can fit both signs exactly at half their separation
or above it. At `q = 0` this radius is largest within this family. -/
theorem sign_readings_overlap_iff {q ε : ℝ} (hq : q ∈ Icc 0 1) :
    (∃ y : ℝ, |y - q ^ 2 / 9| ≤ ε ∧ |y - 1 / 9| ≤ ε) ↔
      (1 - q ^ 2) / 18 ≤ ε := by
  constructor
  · rintro ⟨y, hy₀, hy₁⟩
    linarith [(abs_le.mp hy₀).2, (abs_le.mp hy₁).1]
  · intro h
    have hs : q ^ 2 ≤ 1 := by nlinarith [mul_nonneg hq.1 (sub_nonneg.mpr hq.2)]
    refine ⟨(1 + q ^ 2) / 18, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩

end TDCSG.SpinSelector

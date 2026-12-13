/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FrameTileConverse
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TDCSG.ForMathlib.BoundedSteps
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Small frame shifts below the critical radius

Three frame shifts of total length less than the radius margin cannot have a real
dependence with one shift of infinite order modulo the other two. The shifts shorter
than a third of the margin generate a discrete subgroup. Their rational and real ranks
agree.
-/

@[expose] public section

open Complex Metric Set Submodule

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r : ℝ} {p : ℂ}

/-- A shift in the real span of two others has finite order modulo their integer span
when their total length fits strictly inside the remaining radius margin. -/
theorem FrameShift.exists_nsmul_eq_zsmul_add_zsmul_of_lt_criticalRadius
    {v w d : ℂ} {a b : ℝ} (hd : FrameShift n r p d) (hv : FrameShift n r p v)
    (hw : FrameShift n r p w) (hn : n ≠ 0) (hcoord : d = a • v + b • w)
    (hlt : r + (‖v‖ + ‖w‖ + ‖d‖) < criticalRadius n) :
    ∃ k : ℕ, 0 < k ∧ ∃ i j : ℤ, k • d = i • v + j • w := by
  by_contra! horder
  let s := r + (‖v‖ + ‖w‖ + ‖d‖)
  let P := {x : ℂ | p + x ∈ orbit n n s s p}
  have hinf : {x ∈ P | ‖x‖ ≤ ‖v‖ + ‖w‖ + ‖d‖}.Infinite := by
    refine infinite_of_bounded_steps hcoord horder ?_ ?_
    · simpa [P] using mem_orbit_self n n s s p
    intro u hu x hx hx'
    have hshift : FrameShift n r p u := by
      rcases hu with rfl | rfl | rfl
      · exact hv
      · exact hw
      · exact hd
    have hx₀ : ‖x‖ ≤ s - r := by simpa [s] using hx
    have hx₁ : ‖x + u‖ ≤ s - r := by simpa [s] using hx'
    refine ⟨hshift.add_mem_orbit hn hx₀ hx₁, fun h ↦ ?_⟩
    simpa [P] using hshift.neg.add_mem_orbit hn hx₁ (by simpa using hx₀) h
  have horbit : (orbit n n s s p).Infinite := by
    refine (hinf.image (add_right_injective p).injOn).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hx.1
  exact hlt.not_ge (criticalRadius_le (infinite_GG_of_infinite_orbit horbit))

/-- A seed has only finitely many frame shifts below the critical radius. -/
theorem finite_frameShifts_of_lt_criticalRadius (hn : n ≠ 0) (hr : r < criticalRadius n)
    (p : ℂ) : {d | FrameShift n r p d}.Finite := by
  let _ := finite_GG_of_lt_criticalRadius hr
  have hframes : (reachableFrames n r p).Finite := by
    have hcard := encard_reachableFrames_le_card (r := r) hn p
    rw [← Nat.cast_mul] at hcard
    exact finite_of_encard_le_coe hcard
  let shift (f : (ℂ × ℂ) × (ℂ × ℂ)) := (f.2.2 - f.1.2) / f.1.1
  refine ((hframes.prod hframes).image shift).subset ?_
  rintro d ⟨u, b, hf, hg⟩
  have hu : u ≠ 0 := by
    have hnorm := norm_eq_one_of_pow_eq_one (hf.pow_fst_eq_one hn) hn
    exact norm_ne_zero_iff.1 (hnorm.trans_ne one_ne_zero)
  refine ⟨((u, b), (u, b + u * d)), ⟨hf, hg⟩, ?_⟩
  simp only [shift, add_sub_cancel_left, mul_div_cancel_left₀ _ hu]

private theorem discreteTopology_span_pair {v w : ℂ} (hdet : determinant v w ≠ 0) :
    DiscreteTopology (span ℤ ({v, w} : Set ℂ)) := by
  have hrange : range ![v, w] = ({v, w} : Set ℂ) := by
    ext z
    simp [Matrix.range_cons, Matrix.range_empty, or_comm]
  have hspan : ⊤ ≤ span ℝ (range ![v, w]) := by
    rw [hrange]
    exact fun z _ ↦ mem_span_pair.2 ⟨_, _, (eq_smul_add_smul_of_determinant_ne_zero hdet).symm⟩
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ ℂ := by simp
  let b := basisOfTopLeSpanOfCardEqFinrank ![v, w] hspan hcard
  have hb : range b = ({v, w} : Set ℂ) := by
    rw [show ⇑b = ![v, w] from coe_basisOfTopLeSpanOfCardEqFinrank _ _ _, hrange]
  rw [← hb]
  infer_instance

private theorem discreteTopology_span_of_nsmul_mem {S : Set ℂ} (hfin : S.Finite)
    {L : Submodule ℤ ℂ} [DiscreteTopology L] (h : ∀ d ∈ S, ∃ k : ℕ, 0 < k ∧ k • d ∈ L) :
    DiscreteTopology (span ℤ S) := by
  have hcommon : ∃ k : ℕ, 0 < k ∧ ∀ d ∈ S, k • d ∈ L := by
    induction S, hfin using Set.Finite.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert a S _ _ ih =>
      obtain ⟨i, hi, ha⟩ := h a (mem_insert _ _)
      obtain ⟨j, hj, hS⟩ := ih fun d hd ↦ h d (mem_insert_of_mem _ hd)
      refine ⟨i * j, Nat.mul_pos hi hj, ?_⟩
      rintro d (rfl | hd)
      · rw [mul_comm, mul_smul]
        exact nsmul_mem ha _
      · rw [mul_smul]
        exact nsmul_mem (hS d hd) _
  obtain ⟨k, hk, hkS⟩ := hcommon
  have hmem (x : ℂ) (hx : x ∈ span ℤ S) : k • x ∈ L := by
    induction hx using span_induction with
    | mem x hx => exact hkS x hx
    | zero => simp
    | add x y _ _ ix iy => rw [smul_add]; exact L.add_mem ix iy
    | smul a x _ ix => rw [smul_comm]; exact L.smul_mem a ix
  let f : span ℤ S → L := fun x ↦ ⟨k • (x : ℂ), hmem x x.2⟩
  refine DiscreteTopology.of_continuous_injective (f := f) ?_ ?_
  · exact (continuous_subtype_val.nsmul k).subtype_mk _
  · intro x y hxy
    exact Subtype.ext (smul_right_injective ℂ hk.ne' (congrArg Subtype.val hxy))

/-- Small shifts below the critical radius generate a discrete additive subgroup.
Each shift may be any length strictly less than a third of the radius margin. -/
theorem discreteTopology_span_of_small_frameShifts {S : Set ℂ} (hn : n ≠ 0)
    (hS : ∀ d ∈ S, FrameShift n r p d ∧ r + 3 * ‖d‖ < criticalRadius n) :
    DiscreteTopology (span ℤ S) := by
  by_cases hex : ∃ v ∈ S, v ≠ 0
  · obtain ⟨v, hv, hv₀⟩ := hex
    have hfin : S.Finite :=
      (finite_frameShifts_of_lt_criticalRadius hn (by
        linarith only [(hS v hv).2, norm_nonneg v]) p).subset fun d hd ↦ (hS d hd).1
    by_cases hpair : ∃ w ∈ S, determinant v w ≠ 0
    · obtain ⟨w, hw, hdet⟩ := hpair
      let _ := discreteTopology_span_pair hdet
      refine discreteTopology_span_of_nsmul_mem hfin (L := span ℤ {v, w}) ?_
      intro d hd
      obtain ⟨k, hk, i, j, he⟩ :=
        (hS d hd).1.exists_nsmul_eq_zsmul_add_zsmul_of_lt_criticalRadius
          (hS v hv).1 (hS w hw).1 hn (eq_smul_add_smul_of_determinant_ne_zero hdet)
          (by linarith only [(hS d hd).2, (hS v hv).2, (hS w hw).2])
      exact ⟨k, hk, mem_span_pair.2 ⟨i, j, he.symm⟩⟩
    · have hdet : determinant v (I * v) ≠ 0 := by
        rw [determinant_I_mul]
        exact mul_ne_zero (by norm_num) (normSq_pos.2 hv₀).ne'
      let _ := discreteTopology_span_pair hdet
      refine discreteTopology_span_of_nsmul_mem hfin (L := span ℤ {v, I * v}) ?_
      intro d hd
      have hz : determinant v d = 0 := by_contra fun h ↦ hpair ⟨d, hd, h⟩
      have hline : d = (determinant d (I * v) / determinant v (I * v)) • v + (0 : ℝ) • (0 : ℂ) := by
        simpa [hz] using eq_smul_add_smul_of_determinant_ne_zero (z := d) hdet
      obtain ⟨k, hk, i, j, he⟩ :=
        (hS d hd).1.exists_nsmul_eq_zsmul_add_zsmul_of_lt_criticalRadius
          (hS v hv).1 (FrameShift.zero n r p) hn hline
          (by rw [norm_zero]; linarith only [(hS d hd).2, (hS v hv).2, norm_nonneg v])
      exact ⟨k, hk, mem_span_pair.2 ⟨i, 0, by simpa using he.symm⟩⟩
  · have hzero : S ⊆ {0} := fun d hd ↦ mem_singleton_iff.2 (by_contra fun h ↦ hex ⟨d, hd, h⟩)
    have he : span ℤ S = ⊥ := by simpa using span_mono (R := ℤ) hzero
    rw [he]
    infer_instance

/-- The subgroup generated by small frame shifts meets any bounded set in finitely many points. -/
theorem finite_isBounded_inter_span_of_small_frameShifts {S T : Set ℂ} (hn : n ≠ 0)
    (hS : ∀ d ∈ S, FrameShift n r p d ∧ r + 3 * ‖d‖ < criticalRadius n)
    (hT : Bornology.IsBounded T) : (T ∩ (span ℤ S : Set ℂ)).Finite := by
  let _ : DiscreteTopology (span ℤ S).toAddSubgroup :=
    discreteTopology_span_of_small_frameShifts hn hS
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hT
    (AddSubgroup.isClosed_of_discreteTopology (U := (span ℤ S).toAddSubgroup))

/-- The rational and real ranks of the small frame shifts agree and are at most two. -/
theorem finrank_of_small_frameShifts {S : Set ℂ} (hn : n ≠ 0)
    (hS : ∀ d ∈ S, FrameShift n r p d ∧ r + 3 * ‖d‖ < criticalRadius n) :
    Set.finrank ℚ S = Set.finrank ℝ S ∧ Set.finrank ℚ S ≤ 2 := by
  let _ := discreteTopology_span_of_small_frameShifts hn hS
  have he : Set.finrank ℚ S = Set.finrank ℝ S :=
    (Submodule.finrank_span_eq_finrank_span ℤ ℚ S).trans
      (Real.finrank_eq_int_finrank_of_discrete (s := S) inferInstance).symm
  exact ⟨he, he.le.trans ((span ℝ S).finrank_le.trans_eq Complex.finrank_real_complex)⟩

end TDCSG.CriticalRadius

end

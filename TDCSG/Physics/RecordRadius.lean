/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.Linarith

/-!
# Worst-input fidelity and the geometry of correct-output amplitudes

On the diagonal purification with probabilities `p`, project the output onto the
input. The remaining environment vector is the barycenter of the correct-output
amplitudes. One supporting direction certifies a uniform lower bound for all
such inputs. For independently selectable amplitudes the choice of direction
can therefore precede every choice of amplitude.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Set

namespace TDCSG.Physics.RecordRadius

variable {ι E : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ}

/-- A positive squared fidelity guarantee is equivalent to a common center.
Use the underlying real inner product for complex amplitudes. -/
theorem worst_iff_center (v : ι → E) (hr : 0 < r) :
    (∀ p : ι → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → r ^ 2 ≤ ‖∑ i, p i • v i‖ ^ 2) ↔
      ∃ c : E, ‖c‖ = 1 ∧ ∀ i, r ≤ ⟪c, v i⟫_ℝ := by
  classical
  constructor
  · intro h
    have hc := convex_convexHull ℝ (range v)
    have hk := (finite_range v).isCompact_convexHull ℝ
    have hv (i : ι) := subset_convexHull ℝ (range v) (mem_range_self i)
    obtain ⟨t, ht, hmin⟩ := exists_norm_eq_iInf_of_complete_convex
      ⟨_, hv (Classical.arbitrary ι)⟩ hk.isComplete hc 0
    have hnorm : r ≤ ‖t‖ := by
      have hm := ht
      rw [convexHull_range_eq_exists_affineCombination] at hm
      obtain ⟨s, w, hw, hs, he⟩ := hm
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at he
      have hsum (p : ι → ℝ) : ∑ i, (if i ∈ s then p i else 0) = ∑ i ∈ s, p i := by
        rw [← Finset.sum_filter]
        simp
      have hb := h (fun i ↦ if i ∈ s then w i else 0)
        (fun i ↦ by split <;> first | exact hw i ‹_› | exact le_rfl) ((hsum w).trans hs)
      simp only [ite_smul, zero_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter, he] at hb
      exact le_of_sq_le_sq hb (norm_nonneg _)
    have htpos := hr.trans_le hnorm
    refine ⟨‖t‖⁻¹ • t, by simp [norm_smul, htpos.ne'], fun i ↦ ?_⟩
    have hi := (norm_eq_iInf_iff_real_inner_le_zero hc ht).mp hmin _ (hv i)
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hi
    rw [real_inner_smul_left, le_inv_mul_iff₀ htpos]
    exact (mul_le_mul_of_nonneg_left hnorm htpos.le).trans (by linarith)
  · rintro ⟨c, hc, h⟩ p hp hs
    apply pow_le_pow_left₀ hr.le _ 2
    calc
      r = ∑ i, p i * r := by rw [← Finset.sum_mul, hs, one_mul]
      _ ≤ ∑ i, p i * ⟪c, v i⟫_ℝ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h i) (hp i)
      _ = ⟪c, ∑ i, p i • v i⟫_ℝ := by simp only [inner_sum, real_inner_smul_right]
      _ ≤ _ := by simpa [hc] using real_inner_le_norm c (∑ i, p i • v i)

/-- Each allowed set can for example be a full orbit of purifications of one record.
No convexity of these sets is required. -/
theorem selectable_iff_center (A : ι → Set E) (hr : 0 < r) :
    (∃ v : ι → E, (∀ i, v i ∈ A i) ∧
      ∀ p : ι → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → r ^ 2 ≤ ‖∑ i, p i • v i‖ ^ 2) ↔
    ∃ c : E, ‖c‖ = 1 ∧ ∀ i, ∃ x ∈ A i, r ≤ ⟪c, x⟫_ℝ := by
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨c, hc, hcv⟩ := (worst_iff_center v hr).mp h
    exact ⟨c, hc, fun i ↦ ⟨v i, hv i, hcv i⟩⟩
  · rintro ⟨c, hc, h⟩
    choose v hv hcv using h
    exact ⟨v, hv, (worst_iff_center v hr).mpr ⟨c, hc, hcv⟩⟩

omit [Fintype ι] [Nonempty ι] in
/-- With equal complex overlaps the logical matrix unit multiplier splits into
a constant identity weight and a residual Gram matrix, including off-diagonal entries. -/
theorem identity_split {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : ι → H) {c : H} (hc : ‖c‖ = 1) (h : ∀ i, ⟪c, v i⟫_ℂ = r) (i k : ι) :
    ⟪v k, v i⟫_ℂ = (r : ℂ) ^ 2 + ⟪v k - (r : ℂ) • c, v i - (r : ℂ) • c⟫_ℂ := by
  have hk : ⟪v k, c⟫_ℂ = r := by rw [← inner_conj_symm, h, Complex.conj_ofReal]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hc, hk, h,
    Complex.conj_ofReal]
  simp
  ring

end TDCSG.Physics.RecordRadius

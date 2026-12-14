/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import TDCSG.Smoothing.Circle
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# Circle transversals for countably many planar motions

An orientation-preserving affine isometry can preserve a circle only by fixing its centre.
Choose the centre away from the fixed points and delete its countably many crossings.
-/

@[expose] public section

open Set Metric MeasureTheory

namespace TDCSG

private theorem not_countable_complex : ¬ Countable ℂ := by
  intro h
  exact (not_countable_iff.mpr (inferInstance : Uncountable ℝ)) Complex.ofReal_injective.countable

private theorem not_countable_sphere (c : ℂ) {s : ℝ} (hs : 0 < s) :
    ¬ (sphere c s).Countable := by
  intro h
  let t (x : ℝ) : ℝ := orderIsoIooNegOneOne ℝ x
  let f (x : ℝ) : ℂ := c + (s : ℂ) * Complex.exp (t x * Complex.I)
  have hf (x : ℝ) : f x ∈ sphere c s := by
    change dist (c + (s : ℂ) * Complex.exp (t x * Complex.I)) c = s
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs, Complex.norm_exp_ofReal_mul_I, mul_one]
  have ht (x : ℝ) : t x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have hx := (orderIsoIooNegOneOne ℝ x).2
    exact ⟨by linarith [Real.pi_gt_three, hx.1], by linarith [Real.pi_gt_three, hx.2]⟩
  have hi : Function.Injective (fun x ↦ (⟨f x, hf x⟩ : sphere c s)) := by
    intro x y hxy
    have he : f x = f y := congrArg Subtype.val hxy
    have hm := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne') (add_left_cancel he)
    have him := congrArg Complex.im hm
    simp only [Complex.exp_ofReal_mul_I_im] at him
    exact (orderIsoIooNegOneOne ℝ).injective
      (Subtype.ext (Real.strictMonoOn_sin.injOn (ht x) (ht y) him))
  let := h.to_subtype
  exact (not_countable_iff.mpr (inferInstance : Uncountable ℝ)) hi.countable

private theorem affine_mem_sphere {a b x c : ℂ} {s : ℝ} (ha : ‖a‖ = 1)
    (hx : x ∈ sphere c s) : a * x + b ∈ sphere (a * c + b) s := by
  rw [mem_sphere, dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub, norm_mul, ha, one_mul]
  simpa [dist_eq_norm] using hx

/-- In every open disk there is a Borel copy of the plane on a single circle. A member of
any given countable family of direct isometries takes one point of this copy to another only
if its coefficients describe the identity and the two points agree. -/
theorem exists_circle_transversal {ι : Type*} [Countable ι] (a b : ι → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (p : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (e : ℂ → ℂ) (c : ℂ) (s : ℝ), MeasurableEmbedding e ∧ 0 < s ∧
      range e ⊆ sphere c s ∧ sphere c s ⊆ ball p ρ ∧
      ∀ i u v, a i * e u + b i = e v → u = v ∧ a i = 1 ∧ b i = 0 := by
  have hd := (countable_range (fun i ↦ b i / (1 - a i))).dense_compl ℝ
  obtain ⟨c, hcp, hc⟩ := hd.inter_open_nonempty (ball p (ρ / 2)) isOpen_ball
    ⟨p, mem_ball_self (half_pos hρ)⟩
  let s := ρ / 2
  let crossing (i : ι) : Set ℂ := sphere c s ∩ sphere (a i * c + b i) s
  let excluded := ⋃ i : {i | a i ≠ 1 ∨ b i ≠ 0}, crossing i
  have hcentre (i : ι) (hi : a i ≠ 1 ∨ b i ≠ 0) : c ≠ a i * c + b i := by
    intro he
    by_cases h : a i = 1
    · have hb : b i = 0 := by simpa [h, eq_comm] using he
      exact hi.elim (fun h' ↦ h' h) (fun h' ↦ h' hb)
    · have hn : 1 - a i ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      have he' : b i / (1 - a i) = c := (div_eq_iff hn).2 (by linear_combination -he)
      exact hc ⟨i, he'⟩
  have hcount : excluded.Countable := countable_iUnion fun i ↦
    (Smoothing.sphere_inter_sphere_finite (hcentre i i.property) s s).countable
  let S := sphere c s \ excluded
  have hS : MeasurableSet S := isClosed_sphere.measurableSet.diff hcount.measurableSet
  have hSc : ¬ Countable S := fun h ↦ not_countable_sphere c (half_pos hρ)
    (h.to_set.of_sdiff hcount)
  have := hS.standardBorel
  let e : ℂ ≃ᵐ S := PolishSpace.measurableEquivOfNotCountable not_countable_complex hSc
  refine ⟨fun u ↦ e u, c, s, (MeasurableEmbedding.subtype_coe hS).comp e.measurableEmbedding,
    half_pos hρ, range_subset_iff.mpr fun u ↦ (e u).2.1, ?_, ?_⟩
  · intro w hw
    have hs : dist w c = ρ / 2 := mem_sphere.mp hw
    exact mem_ball.mpr (lt_of_le_of_lt (dist_triangle w c p)
      (by linarith [hs, mem_ball.mp hcp]))
  intro i u v he
  by_cases hi : a i ≠ 1 ∨ b i ≠ 0
  · exfalso
    have hv : a i * (e u : ℂ) + b i ∈ sphere (a i * c + b i) s :=
      affine_mem_sphere (ha i) (e u).2.1
    rw [he] at hv
    exact (e v).2.2 (mem_iUnion.mpr ⟨⟨i, hi⟩, (e v).2.1, hv⟩)
  · push Not at hi
    exact ⟨e.injective (Subtype.ext (by simpa [hi.1, hi.2] using he)), hi.1, hi.2⟩

end TDCSG

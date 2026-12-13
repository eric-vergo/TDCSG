/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.NumberTheory.Real.Irrational
public import TDCSG.Continuation.Cost
public import TDCSG.CriticalRadius.IntervalOrbit
import TDCSG.Continuation.Attainment
import TDCSG.CriticalRadius.OrbitQuotient
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Two translating words from a geometric sequence in one orbit

If `p + ε ^ k • v`, with nonzero `v` and irrational `0 < ε < 1`, belongs to the orbit
of `p` at radius `r ≥ 0` for every `k`, every radius `s > r` has arbitrarily short
segments starting at `p` on which two fixed words realize rotation by `1 / (1 + ε)`.
Both words are strict throughout a common ball containing the segment.
-/

@[expose] public section

namespace TDCSG.Suspension

open Continuation CriticalRadius Family Metric Set

/-- A rotation with two word representatives, both strictly legal in the entire chart. -/
structure StrictRotation (n : ℕ) (s : ℝ) (p : ℂ) (τ : ℝ) where
  span : ℂ
  advance : List Letter
  wrap : List Letter
  nonzero : span ≠ 0
  unit : τ ∈ Ioo 0 1
  irrational : Irrational τ
  forward : ∀ z, globalWord n advance z = z + τ • span
  backward : ∀ z, globalWord n wrap z = z + (τ - 1) • span
  strict : ∀ z ∈ closedBall p ‖span‖, wordCost n advance z < s ∧ wordCost n wrap z < s

variable {n : ℕ} {s r τ ε δ : ℝ} {p x y u v : ℂ}

namespace StrictRotation

variable (C : StrictRotation n s p τ)

/-- The affine chart on the segment. -/
noncomputable def point (t : ℝ) : ℂ := p + t • C.span

/-- The word at equality wraps to the origin. -/
noncomputable def word (t : ℝ) : List Letter := if t + τ < 1 then C.advance else C.wrap

theorem point_injective : Function.Injective C.point := by
  intro t q h
  exact smul_left_injective ℝ C.nonzero (add_left_cancel h)

theorem cost_lt {t : ℝ} (ht : t ∈ Icc 0 1) : wordCost n (C.word t) (C.point t) < s := by
  have h : C.point t ∈ closedBall p ‖C.span‖ := by
    rw [mem_closedBall, dist_eq_norm, point, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  unfold word
  split
  · exact (C.strict _ h).1
  · exact (C.strict _ h).2

/-- This is the actual action at radius `s`, including the wrap point. -/
theorem applyWord_eq {t : ℝ} (ht : t ∈ Ico 0 1) :
    applyWord n s (C.word t) (C.point t) = C.point (Int.fract (t + τ)) := by
  have hc := C.cost_lt ⟨ht.1, ht.2.le⟩
  have hs := (wordCost_nonneg _ _ _).trans hc.le
  rw [IntervalWalk.applyWord_eq_globalWord_of_valid ((wordCost_le_iff hs).mp hc.le)]
  unfold word point
  split
  next h =>
    rw [C.forward, Int.fract_eq_self.mpr ⟨add_nonneg ht.1 C.unit.1.le, h⟩, add_smul, add_assoc]
  next h =>
    rw [C.backward, ← Int.fract_sub_one, Int.fract_eq_self.mpr
      ⟨by linarith, by linarith [ht.2, C.unit.2]⟩, add_sub_assoc, add_smul, add_assoc]

end StrictRotation

private theorem translation_of_equal_slope (hx : x ∈ frameEndpoints n r p u)
    (hy : y ∈ frameEndpoints n r p u) :
    Active n r (fun z => z + (y - x)) x := by
  have act {q : ℂ} (h : q ∈ frameEndpoints n r p u) :
      Active n r (fun z => u * (z - p) + q) p := by
    obtain ⟨w, hw, he⟩ := h
    exact ⟨w, funext he, hw⟩
  obtain ⟨f, hf, hl, hr⟩ := (act hx).exists_inverse
  simp only [sub_self, mul_zero, zero_add] at hf
  have hfp : f x = p := by simpa using hl p
  have hg := hf.comp (show Active n r (fun z => u * (z - p) + y) (f x) by rw [hfp]; exact act hy)
  convert hg using 2
  rename_i z
  change z + (y - x) = u * (f z - p) + y
  have he : u * (f z - p) + x = z := hr z
  linear_combination -he

private theorem repeat_slopes (hn : n ≠ 0) {q : ℕ → ℂ} (hq : ∀ i, q i ∈ orbit n n r r p)
    (N : ℕ) :
    ∃ i j : ℕ, N ≤ i ∧ N ≤ j ∧ i ≠ j ∧
      Active n r (fun z => z + (q j - q i)) (q i) ∧
      Active n r (fun z => z + (q (i + 1) - q (j + 1))) (q (j + 1)) := by
  let U := {u : ℂ | u ^ n = 1}
  have : Finite U := (finite_setOf_pow_eq_one hn).to_subtype
  have hex (i : ℕ) : ∃ a : U, q i ∈ frameEndpoints n r p a := by
    have hm := hq i
    rw [← image_reachableFrames_eq_orbit hn] at hm
    obtain ⟨⟨a, b⟩, hf, he⟩ := hm
    change ReachableFrame n r p (a, b) at hf
    refine ⟨⟨a, hf.pow_fst_eq_one hn⟩, (mem_frameEndpoints_iff_reachableFrame hn).mpr ?_⟩
    rw [← he]
    change ReachableFrame n r p (a, a * p + b - a * p)
    rwa [add_sub_cancel_left]
  choose a ha using hex
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => (a (N + i), a (N + i + 1)))
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
  refine ⟨N + i, N + j, by omega, by omega, by omega,
    translation_of_equal_slope (ha _) ?_, translation_of_equal_slope (ha _) ?_⟩
  · rw [h₁]
    exact ha _
  · rw [← h₂]
    exact ha _

private theorem strict_near (hr : 0 ≤ r) (h : Active n r (fun z => z + u) x)
    (hx : dist x p < (s - r) / 2) :
    ∃ w, (∀ z, globalWord n w z = z + u) ∧
      ∀ z ∈ closedBall p ((s - r) / 2), wordCost n w z < s := by
  obtain ⟨w, he, hw⟩ := h
  refine ⟨w, congrFun he, fun z hz => ?_⟩
  have hl := (lipschitzWith_wordCost n w).dist_le_mul z x
  rw [Real.dist_eq, NNReal.coe_one, one_mul] at hl
  linarith [(le_abs_self _).trans hl, (wordCost_le_iff hr).mpr hw, mem_closedBall.mp hz,
    dist_triangle z p x, dist_comm p x]

/-- Every geometric tail in a single orbit yields arbitrarily short strict rotation
charts at each larger radius. Both words work on the same ball, independently of `δ`. -/
theorem geometric_rotation (hn : n ≠ 0) (hr : 0 ≤ r) (hs : r < s)
    (hε : ε ∈ Ioo 0 1) (hi : Irrational ε) (hv : v ≠ 0)
    (horb : ∀ i : ℕ, p + (ε ^ i) • v ∈ orbit n n r r p) (hδ : 0 < δ) :
    ∃ C : StrictRotation n s p (1 / (1 + ε)), ‖C.span‖ < δ ∧
      ∀ z ∈ closedBall p ((s - r) / 2), wordCost n C.advance z < s ∧ wordCost n C.wrap z < s := by
  let q (i : ℕ) := p + (ε ^ i) • v
  let B := min δ ((s - r) / 2)
  have hB : 0 < B := lt_min hδ (by linarith)
  have hq : Filter.Tendsto q Filter.atTop (nhds p) := by
    simpa [q] using (tendsto_const_nhds (x := p) (f := Filter.atTop (α := ℕ))).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hε.1.le hε.2).smul_const v)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hq (B / 4) (by positivity)
  obtain ⟨i, j, hiN, hjN, hij, hf, hb⟩ := repeat_slopes hn (q := q) horb N
  let d := q j - q i
  have hd : d ≠ 0 := by
    intro he
    have h := smul_left_injective ℝ hv (add_left_cancel (sub_eq_zero.mp he))
    exact hij ((pow_right_strictAnti₀ hε.1 hε.2).injective h.symm)
  have hd' : ‖d‖ < B / 2 := by
    rw [show d = q j - q i from rfl, ← dist_eq_norm]
    linarith [dist_triangle (q j) p (q i), dist_comm p (q i), hN i hiN, hN j hjN]
  have hp := add_pos zero_lt_one hε.1
  let D := (1 + ε) • d
  have hD : ‖D‖ < B := by
    rw [show D = (1 + ε) • d from rfl, norm_smul, Real.norm_of_nonneg hp.le]
    nlinarith [mul_le_mul_of_nonneg_right hε.2.le (norm_nonneg d)]
  have hB' : B ≤ (s - r) / 2 := min_le_right _ _
  obtain ⟨w, hw, hc⟩ := strict_near (p := p) (s := s) hr hf (by linarith [hN i hiN])
  obtain ⟨w', hw', hc'⟩ := strict_near (p := p) (s := s) hr hb
    (by linarith [hN (j + 1) (by omega)])
  have he : q (i + 1) - q (j + 1) = (-ε) • d := by
    unfold d q
    rw [pow_succ', pow_succ', mul_smul, mul_smul, neg_smul, smul_sub, smul_add, smul_add]
    abel
  have hτ : 1 / (1 + ε) ∈ Ioo 0 1 :=
    ⟨one_div_pos.mpr hp, (div_lt_iff₀ hp).mpr (by linarith [hε.1])⟩
  have hτ' : Irrational (1 / (1 + ε)) := by simpa using (hi.natCast_add 1).inv
  refine ⟨⟨D, w, w', smul_ne_zero hp.ne' hd, hτ, hτ', ?_, ?_, ?_⟩, hD.trans_le (min_le_left _ _),
    fun z hz => ⟨hc z hz, hc' z hz⟩⟩
  · intro z
    rw [hw, show D = (1 + ε) • d from rfl, smul_smul, one_div, inv_mul_cancel₀ hp.ne', one_smul]
  · intro z
    rw [hw', he, show D = (1 + ε) • d from rfl, smul_smul, sub_mul, one_div,
      inv_mul_cancel₀ hp.ne', one_mul, show 1 - (1 + ε) = -ε by ring]
  · intro z hz
    have hz' := closedBall_subset_closedBall (hD.le.trans hB') hz
    exact ⟨hc z hz', hc' z hz'⟩

end TDCSG.Suspension

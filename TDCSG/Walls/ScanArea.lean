/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ScanBasic
public import TDCSG.Supercritical.Basic
import TDCSG.Walls.MeasureTransport
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# An area obstruction for predetermined membership scans

Every fixed word, returning or not, has a constant record on a closed ball
of radius `r / (4 * w.length + 2)` in the seed domain. This lower bound
also applies to the worst error of every decoder of its record.
-/

public section

open Metric MeasureTheory Set TDCSG.Supercritical TDCSG.CriticalRadius

namespace TDCSG.Scan

variable {n : ℕ} {r h : ℝ}

private noncomputable def band (r h : ℝ) (l : Letter) : Set ℂ :=
  closedBall l.center (r + h) \ ball l.center (r - h)

private theorem band_volume (l : Letter) (hh : 0 ≤ h) (hr : h ≤ r) :
    volume (band r h l) = ENNReal.ofReal (4 * r * h * Real.pi) := by
  have hs : 0 ≤ r - h := sub_nonneg.mpr hr
  have ha : 0 ≤ r + h := by linarith
  have hb : ball l.center (r - h) ⊆ closedBall l.center (r + h) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  rw [band, measure_sdiff hb measurableSet_ball.nullMeasurableSet measure_ball_ne_top,
    Complex.volume_closedBall, Complex.volume_ball,
    show 4 * r * h * Real.pi = (r + h) ^ 2 * Real.pi - (r - h) ^ 2 * Real.pi by ring,
    ENNReal.ofReal_sub _ (show 0 ≤ (r - h) ^ 2 * Real.pi by positivity),
    ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow ha, ENNReal.ofReal_pow hs,
    ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

/-- A seed is excluded when its actual trajectory approaches the next rim
at any step. Each preimage uses the full piecewise permutation. -/
private noncomputable def excluded (n : ℕ) (r h : ℝ) : List Letter → Set ℂ
  | [] => ∅
  | l :: w => band r h l ∪ l.perm n r ⁻¹' excluded n r h w

private theorem excluded_bound (n : ℕ) (hh : 0 ≤ h) (hr : h ≤ r) (w : List Letter) :
    MeasurableSet (excluded n r h w) ∧
      volume (excluded n r h w) ≤ ENNReal.ofReal (w.length * (4 * r * h * Real.pi)) := by
  induction w with
  | nil => simp [excluded]
  | cons l w ih =>
    have hp := measurePreserving_GG (l.perm_mem_GG n r)
    rw [excluded]
    refine ⟨(measurableSet_closedBall.diff measurableSet_ball).union
      (ih.1.preimage hp.measurable), (measure_union_le ..).trans ?_⟩
    rw [hp.measure_preimage ih.1.nullMeasurableSet, band_volume l hh hr,
      List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm ((w.length : ℝ) * _)]
    have hr' := hh.trans hr
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add le_rfl ih.2

private theorem constant_of_clear {w : List Letter} {x y : ℂ}
    (hx : x ∉ excluded n r h w) (hy : dist y x ≤ h) :
    bits n r w x = bits n r w y := by
  induction w generalizing x y with
  | nil => rfl
  | cons l w ih =>
    have hn : x ∉ band r h l := fun hm ↦ hx (.inl hm)
    have he : x ∈ closedBall l.center r ↔ y ∈ closedBall l.center r := by
      simp only [band, mem_sdiff, mem_closedBall, mem_ball] at hn ⊢
      have h₁ := dist_triangle x y l.center
      rw [dist_comm x y] at h₁
      have h₂ := dist_triangle y x l.center
      have hh := (dist_nonneg (x := y) (y := x)).trans hy
      constructor <;> intro h' <;> by_contra! h'' <;> apply hn <;> constructor <;> linarith
    refine bits_cons_eq.mpr ⟨he, ih (fun hm ↦ hx (.inr hm)) ?_⟩
    rwa [dist_perm n he.symm]

/-- Any prescribed signed word has a constant-record closed ball in the union.
This holds at every positive radius and every common order. -/
theorem constant_ball (n : ℕ) (hr : 0 < r) (w : List Letter) :
    ∃ x : ℂ, ∀ y ∈ closedBall x (r / (4 * (w.length : ℝ) + 2)),
      y ∈ closedUnion r ∧ bits n r w x = bits n r w y := by
  let h := r / (4 * (w.length : ℝ) + 2)
  have hh : 0 < h := by unfold h; positivity
  have he : h * (4 * (w.length : ℝ) + 2) = r := div_mul_cancel₀ _ (by positivity)
  have hs : 0 < r - h := by nlinarith [Nat.cast_nonneg (α := ℝ) w.length]
  have hv : volume (excluded n r h w) < volume (ball leftCenter (r - h)) := by
    refine (excluded_bound n hh.le (by linarith) w).2.trans_lt ?_
    rw [Complex.volume_ball, ← ENNReal.ofReal_pow hs.le,
      ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
      ← ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_lt_ofReal_iff (by positivity),
      ← mul_assoc]
    apply mul_lt_mul_of_pos_right _ Real.pi_pos
    have hd : (r - h) ^ 2 - w.length * (4 * r * h) = h ^ 2 := by
      linear_combination -r * he
    linarith [sq_pos_of_pos hh]
  obtain ⟨x, hx, hn⟩ := Set.not_subset.mp (fun hsub ↦ hv.not_ge (measure_mono hsub))
  refine ⟨x, fun y hy ↦ ⟨.inl (mem_closedBall.mpr ?_), constant_of_clear hn (mem_closedBall.mp hy)⟩⟩
  have hl : dist y x ≤ h := mem_closedBall.mp hy
  linarith [dist_triangle y x leftCenter, mem_ball.mp hx]

/-- A worst-case lower bound for any decoder, including any deterministic
processing of the bits, with no return condition on the word. -/
theorem decoder_lower (n : ℕ) (hr : 0 < r) (w : List Letter) (f : List Bool → ℂ) :
    ∃ x ∈ closedUnion r, r / (4 * (w.length : ℝ) + 2) ≤ dist x (f (bits n r w x)) := by
  let h := r / (4 * (w.length : ℝ) + 2)
  have hh : 0 < h := by unfold h; positivity
  obtain ⟨x, hx⟩ := constant_ball n hr w
  have ha := hx (x + h) (mem_closedBall.mpr (by
    change dist (x + h) x ≤ h
    simp [dist_eq_norm, abs_of_pos hh]))
  have hb := hx (x - h) (mem_closedBall.mpr (by
    change dist (x - h) x ≤ h
    rw [dist_eq_norm, show x - (h : ℂ) - x = -h by ring]
    simp [abs_of_pos hh]))
  by_contra! hn
  have h₁ := hn _ ha.1
  have h₂ := hn _ hb.1
  rw [← ha.2] at h₁
  rw [← hb.2, dist_comm] at h₂
  have hd : dist (x + h) (x - h) = h + h := by
    rw [dist_eq_norm, show x + (h : ℂ) - (x - h) = ((h + h : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have ht := dist_triangle (x + h) (f (bits n r w x)) (x - h)
  change _ < h at h₁ h₂
  linarith

end TDCSG.Scan

end

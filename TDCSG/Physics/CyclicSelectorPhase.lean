/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.CyclicSelector
public import TDCSG.Physics.RecordRadiusThree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Strict ordering of the simultaneous error by the triangle phase

For a fixed overlap magnitude at most one half, the exact optimum in the
three Fourier coordinates decreases strictly with the real part of the
triangle product. This includes the rank-two trine.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.CyclicSelector

open RecordRadius

variable {a b c A B C d P Q R E F : ℝ} {z w : ℂ}

/-- Exact change at a fixed mixture. The last two factors in the numerator
locate both possible changes in phase ordering. -/
theorem difference (h : det P Q d ≠ 0) (k : det P R d ≠ 0) :
    bound P Q d - bound P R d =
      4 * (1 + d) ^ 2 * (1 - d ^ 2) * P * (R - Q) *
        (1 - 2 * d) * (1 - 2 * d + (1 + d) ^ 2 * P) /
          (9 * det P Q d * det P R d) := by
  unfold bound
  field_simp
  unfold det
  ring

/-- Strict ordering in the product invariant on the lower branch.
The right endpoint can attain the universal floor. -/
theorem strict (h : Frame a b c P Q) (k : Frame A B C P R)
    (hqr : Q < R) (hs : 2 - 12 * P + 54 * R ≤ 0)
    (he : Best a b c E) (hf : Best A B C F) : F < E := by
  obtain ⟨d, hm, hd, ht⟩ := optimal k hs
  have hr : d < 1 := by linarith [hm.2]
  have hu := h.det_pos hm.1 hr
  have hv := k.det_pos hm.1 hr
  rcases hm.2.eq_or_lt with rfl | hl
  · have he' := floor_iff h he
    have hf' := floor_iff k hf
    rw [hf'.2.mpr (ht rfl)]
    exact lt_of_le_of_ne he'.1 (Ne.symm fun e ↦ by linarith [he'.2.mp e])
  obtain ⟨x, y, z, hx⟩ := he.1
  rw [hf.unique hd]
  refine lt_of_lt_of_le ?_ ((lower h hm.1 hr.le hu.ne' x y z).trans hx)
  apply sub_pos.mp
  rw [difference hu.ne' hv.ne']
  have hm' : 0 < 1 - d ^ 2 := by nlinarith [hm.1]
  have hn : 0 < 1 - 2 * d := by linarith
  have ho : 0 < 1 + d := by linarith [hm.1]
  have hp := h.pos
  have hq := sub_pos.mpr hqr
  positivity

/-- Fourier amplitude for the cyclic record. -/
def amp (z : ℂ) (j : Fin 3) := Real.sqrt (triadWeight z j)

/-- The squared error minimized over all symmetric real seeds in Fourier coordinates. -/
def Optimum (z : ℂ) (E : ℝ) := Best (amp z 0) (amp z 1) (amp z 2) E

/-- The overlap magnitude and real triangle product give the two invariants. -/
theorem frame (hz : ∀ j, 0 ≤ triadWeight z j) (hu : ‖z‖ < 1) :
    Frame (amp z 0) (amp z 1) (amp z 2) ((1 - ‖z‖ ^ 2) / 3)
      ((1 - 3 * ‖z‖ ^ 2 + 2 * (z ^ 3).re) / 27) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have ha (j : Fin 3) : amp z j ^ 2 = triadWeight z j := Real.sq_sqrt (hz j)
  constructor
  · rw [ha, ha, ha, ← Fin.sum_univ_three, triadWeight_sum]
  · rw [pairs, ha, ha, ha, Complex.sq_norm, Complex.normSq_apply]
    norm_num [triadWeight, triad, Complex.mul_re]
    linear_combination -z.im ^ 2 / 9 * hs
  · rw [prod, ha, ha, ha, Complex.sq_norm, Complex.normSq_apply]
    norm_num [triadWeight, triad, pow_succ, Complex.mul_re, Complex.mul_im]
    linear_combination -(1 + 2 * z.re) * z.im ^ 2 / 27 * hs
  nlinarith [norm_nonneg z]

private theorem side (hz : ‖z‖ ≤ 1 / 2) :
    2 - 12 * ((1 - ‖z‖ ^ 2) / 3) + 54 * ((1 - 3 * ‖z‖ ^ 2 + 2 * (z ^ 3).re) / 27) ≤ 0 := by
  have h := Complex.re_le_norm (z ^ 3)
  rw [norm_pow] at h
  linarith only [h, mul_le_mul_of_nonneg_left hz (sq_nonneg ‖z‖)]

/-- Exact maximum formula on the half disk, including a minimizing seed. -/
theorem optimum (hz : ‖z‖ ≤ 1 / 2) :
    let p := (1 - ‖z‖ ^ 2) / 3
    let q := (1 - 3 * ‖z‖ ^ 2 + 2 * (z ^ 3).re) / 27
    ∃ E, Optimum z E ∧ IsGreatest (bound p q '' Set.Icc (-1 / 2) (1 / 2)) E := by
  intro p q
  have h := frame (triadWeight_nonneg hz) (by linarith)
  obtain ⟨d, hd, he, _⟩ := optimal h (side hz)
  refine ⟨_, he, ⟨d, hd, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨x, y, w, hw⟩ := he.1
  have hr : t < 1 := by linarith [ht.2]
  exact (lower h ht.1 hr.le (h.det_pos ht.1 hr).ne' x y w).trans hw

/-- At fixed pair magnitude up to one half, the selector optimum distinguishes
all loop products except for complex conjugation. -/
theorem phase_order (hz : ‖z‖ ≤ 1 / 2) (hn : ‖z‖ = ‖w‖) (hp : (z ^ 3).re < (w ^ 3).re)
    (he : Optimum z E) (hf : Optimum w F) : F < E := by
  have hw : ‖w‖ ≤ 1 / 2 := hn ▸ hz
  have h := frame (triadWeight_nonneg hz) (by linarith)
  rw [hn] at h
  exact strict h (frame (triadWeight_nonneg hw) (by linarith)) (by linarith) (side hw) he hf


/-- Squared norm of the seed error on Fourier column `i`. Outcome zero uses
one third of the symmetric matrix with diagonal one and opposite edges `x,y,z`. -/
def column (a b c x y z : ℝ) (i : Fin 3) : ℝ :=
  let u := (a : ℂ) * triad 0 i
  let v := (b : ℂ) * triad 1 i
  let w := (c : ℂ) * triad 2 i
  let t : ℂ := if i = 0 then 3 else 0
  (‖u + z * v + y * w - t * u‖ ^ 2 + ‖z * u + v + x * w - t * v‖ ^ 2 +
    ‖y * u + x * v + w - t * w‖ ^ 2) / 9

/-- Evaluation on the actual complex characters, including both wrong labels. -/
theorem column_eq (ha : a ^ 2 + b ^ 2 + c ^ 2 = 1) (x y z : ℝ) (i : Fin 3) :
    column a b c x y z i = mix a b c (if i = 0 then 1 else -1 / 2) x y z / 9 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  fin_cases i <;>
    norm_num [column, mix, quad, triad, Complex.sq_norm, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  · linear_combination 4 * ha
  all_goals
    linear_combination ha +
      ((z * b - y * c) ^ 2 + (b - x * c) ^ 2 + (x * b - c) ^ 2) / 4 * h

/-- The worst actual Fourier column gives exactly the reduced objective. -/
theorem worst_column (ha : a ^ 2 + b ^ 2 + c ^ 2 = 1) (x y z : ℝ) :
    IsGreatest (Set.range (column a b c x y z)) (loss a b c x y z) := by
  unfold loss
  constructor
  · rcases le_total (mix a b c 1 x y z) (mix a b c (-1 / 2) x y z) with h | h
    · exact ⟨1, by rw [column_eq ha, max_eq_right h]; norm_num⟩
    exact ⟨0, by rw [column_eq ha, max_eq_left h]; norm_num⟩
  rintro _ ⟨i, rfl⟩
  rw [column_eq ha, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 9)]
  split
  · exact le_max_left _ _
  exact le_max_right _ _

/-- The trine is the singular pair of equal occupied amplitudes. -/
theorem trine : Optimum (-1 / 2) (1 / 9) := by
  have h := two_mode (a := Real.sqrt (1 / 2)) (b := Real.sqrt (1 / 2))
    (by norm_num) (by norm_num)
  norm_num at h
  have hf : ∀ a b c E, Best b c a E → Best a b c E := by
    intro a b c E hb
    have hh (x y z : ℝ) : loss a b c x y z = loss b c a y z x := by
      unfold loss mix quad
      congr 2 <;> ring
    obtain ⟨y, z, x, hx⟩ := hb.1
    refine ⟨⟨x, y, z, (hh x y z).trans_le hx⟩, ?_⟩
    rintro _ ⟨X, Y, Z, he⟩
    exact hb.2 ⟨Y, Z, X, (hh X Y Z).symm.trans_le he⟩
  apply hf
  norm_num [amp, triadWeight, triad, Complex.mul_re]
  exact h

end TDCSG.Physics.CyclicSelector

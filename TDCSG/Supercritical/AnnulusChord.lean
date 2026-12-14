/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.AnnulusFrontier
public import TDCSG.Supercritical.AnnulusBounds
import all TDCSG.Supercritical.ChordGeometry
import Mathlib.Analysis.Normed.Module.Convex

/-!
# A chord crossing its rotation in an annulus

An offset strictly beyond the inner radius keeps the whole chord inside
the annulus. If this offset is at most the intermediate radius, the
one-step rotation crosses it within the same patch of parallel segments.
-/

@[expose] public section

open Complex Metric Set Filter
open scoped Real ComplexConjugate Topology

namespace TDCSG.Supercritical.Annulus

variable {n : ℕ} {F : Set ℂ} {s a K d : ℝ} {c u w x : ℂ}

/-- Frontier data in one disk. Parallel patches need only exist on the
annulus. Rotation invariance is needed throughout the open disk. -/
structure Patches (F : Set ℂ) (n : ℕ) (s a : ℝ) (c : ℂ) : Prop where
  closed : IsClosed F
  empty : interior F = ∅
  rotate : MapsTo (rotation n c) (F ∩ ball c s) F
  patch : ∀ x : ℂ, a < ‖x - c‖ → ‖x - c‖ < s → HasLinePatch F x

private theorem crossing (B : Bounds n s a K) (P : Patches F n s a c)
    (h : Chord F s c u d) (hu : ‖u‖ = 1) (hd : a < |d|) (hd' : |d| ≤ K) : False := by
  let θ := π / (n : ℝ)
  have ⟨ht, ht'⟩ := angle_bounds B.hn7
  have hc : 0 < Real.cos θ := lt_trans (by norm_num) (cos_lower B.hn7)
  let z := exp ((-θ : ℝ) * I)
  have hz : ‖z‖ = 1 := norm_exp_ofReal_mul_I _
  have hz' : z.re = Real.cos θ := by unfold z; rw [exp_ofReal_mul_I_re, Real.cos_neg]
  let t := d / Real.cos θ
  have he : t * Real.cos θ = d := div_mul_cancel₀ _ hc.ne'
  have hnorm : |t| = |d| / Real.cos θ := by unfold t; rw [abs_div, abs_of_pos hc]
  have hsmall : |t| < s := hnorm.trans_lt ((div_lt_iff₀ hc).mpr (hd'.trans_lt B.hKcos))
  let y := c + (t : ℂ) * z * u
  have hy : y ∈ ball c s := by
    simpa [y, mem_ball, dist_eq_norm, norm_mul, hz, hu] using hsmall
  have he' : ((y - c) * conj u).re = d := by
    unfold y
    rw [add_sub_cancel_left, mul_assoc, unit_mul_conj hu, mul_one]
    simpa [hz'] using he
  let w := exp (-(2 * π * I / n))
  have hw : w = z * z := by
    unfold w z θ
    rw [← exp_add]
    congr 1
    push_cast
    ring
  have hw' : ‖w * u‖ = 1 := by rw [norm_mul, hu, norm_exp_rotationAngle, one_mul]
  have hrot : Chord F s c (w * u) d := by simpa only [pow_one] using h.rotate P.rotate 1
  have he'' : ((y - c) * conj (w * u)).re = d := by
    have heq : (y - c) * conj (w * u) = (t : ℂ) * conj z := by
      unfold y
      rw [add_sub_cancel_left, hw, map_mul, map_mul]
      linear_combination (t : ℂ) * z * conj z * conj z * (unit_mul_conj hu) +
        (t : ℂ) * conj z * (unit_mul_conj hz)
    rw [heq]
    simpa [hz'] using he
  have hlo : a < ‖y - c‖ := by
    have hh := Complex.abs_re_le_norm ((y - c) * conj u)
    rw [he', norm_mul, norm_conj, hu, mul_one] at hh
    exact hd.trans_le hh
  have hpatch := P.patch y hlo (by rwa [← dist_eq_norm])
  obtain ⟨b, hb⟩ := hpatch.parallel P.empty (mul_ne_zero (unit_ne hu) I_ne_zero)
    (h.local_line hu hy he') (hrot.local_line hw' hy he'')
  have hwreal : w = b := by
    rw [real_smul, ← mul_assoc] at hb
    exact mul_right_cancel₀ (unit_ne hu) (mul_right_cancel₀ I_ne_zero hb)
  have him : w.im = -Real.sin (2 * θ) := by
    rw [show w = exp (((-(2 * θ) : ℝ) : ℂ) * I) by unfold w θ; congr 1; push_cast; ring,
      exp_ofReal_mul_I_im, Real.sin_neg]
  rw [hwreal, ofReal_im] at him
  unfold θ at him
  linarith [B.hgap, B.ha]

/-- No local line in a frontier patch has offset in the interval
`(a,K]`. The entire chord with such offset avoids the inner hole. -/
theorem Patches.no_middle (P : Patches F n s a c) (B : Bounds n s a K)
    (hx : ‖x - c‖ < s) (hw : ‖w‖ = 1) (hl : ∀ᶠ t : ℝ in 𝓝 0, x + t • w ∈ F)
    (hlo : a < |((x - c) * conj w).im|) (hhi : |((x - c) * conj w).im| ≤ K) : False := by
  let J := (fun t : ℝ ↦ x + t • w) ⁻¹' ball c s
  have hconn : IsPreconnected J :=
    (((convex_ball c s).translate_preimage_right x).linear_preimage
      (LinearMap.toSpanSingleton ℝ ℂ w)).isPreconnected
  have hj : (0 : ℝ) ∈ J := by simpa [J, mem_ball, dist_eq_norm]
  have hdir (t : ℝ) (ht : t ∈ J) : HasLinePatch F (x + t • w) := by
    refine P.patch _ ?_ (by rw [← dist_eq_norm]; exact ht)
    have hh := Complex.abs_im_le_norm ((x + t • w - c) * conj w)
    rw [norm_mul, norm_conj, hw, mul_one, real_smul, add_sub_right_comm,
      add_mul, mul_assoc, unit_mul_conj hw, mul_one, add_im, ofReal_im, add_zero] at hh
    rw [real_smul, add_sub_right_comm]
    exact hlo.trans_le hh
  have hall := extend_local_line P.closed P.empty hconn hj hl hdir
  let u := w * I
  have hu : ‖u‖ = 1 := by simp [u, hw]
  have he : ((x - c) * conj u).re = ((x - c) * conj w).im := by
    rw [show u = w * I from rfl, map_mul, conj_I, ← mul_assoc]
    simp
  refine crossing B P (chord_of_line (x := x) hu ?_) hu (he.symm ▸ hlo) (he.symm ▸ hhi)
  intro t ht
  have ht' : t • (u * I) = (-t) • w := by
    simp [u, mul_assoc]
  rw [ht'] at ht ⊢
  exact (interior_subset (s := (fun t : ℝ ↦ x + t • w) ⁻¹' F)) (hall (show -t ∈ J from ht))

end TDCSG.Supercritical.Annulus

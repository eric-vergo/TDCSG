/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.BlockCone
import TDCSG.DiskUnion

/-!
# Projection along a fixed segment direction

Within the ordered orbit of a pair with equal stabilizers, restrict to a
single displacement. On this part of the orbit the perpendicular projection
locally controls physical distance, with constants independent of the base point.
-/

@[expose] public section

namespace TDCSG.Five.Label

variable {r : ℝ} {p q v δ : ℂ}

theorem norm_le_orbit_bound (g : GG 5 5 r r) (p : ℂ) :
    ‖g.val p‖ ≤ max ‖p‖ (1 + r) := by
  by_cases hp : p ∈ diskUnion r r
  · have h := norm_le_of_mem_diskUnion (apply_mem_diskUnion g.property hp)
    rw [max_self] at h
    exact h.trans (le_max_right ..)
  · rw [apply_eq_of_notMem_diskUnion g.property hp]
    exact le_max_left ..

/-- If a word shifted an ordered pair within the cone, each iterate
would translate it by the same amount. All disk orbits are bounded. -/
theorem SameStabilizer.eq_zero_of_cone (hp : SameStabilizer r p (p + v))
    (hv : v ≠ 0) (hc : ChordCone r v δ) (g : GG 5 5 r r)
    (hg : g.val p = p + δ) (hg' : g.val (p + v) = p + δ + v) : δ = 0 := by
  have hq := hp.map g
  rw [hg, hg'] at hq
  have hi (m : ℕ) : (g ^ m).val p = p + m * δ ∧
      (g ^ m).val (p + v) = (g ^ m).val p + v := by
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨a, -, ha, he, he'⟩ := hc.track hv hp hq (g ^ m)
      have ha' : a = 1 :=
        mul_right_cancel₀ hv ((add_left_cancel (ha.symm.trans ih.2)).trans (one_mul _).symm)
      rw [ha', one_mul] at he he'
      rw [pow_succ]
      change (g ^ m).val (g.val p) = _ ∧ (g ^ m).val (g.val (p + v)) =
        (g ^ m).val (g.val p) + v
      rw [hg, hg']
      exact ⟨by rw [he, ih.1, Nat.cast_succ]; ring, he'⟩
  by_contra hne
  obtain ⟨m, hm⟩ := exists_nat_gt ((max ‖p‖ (1 + r) + ‖p‖) / ‖δ‖)
  rw [div_lt_iff₀ (norm_pos_iff.mpr hne)] at hm
  have hh := norm_sub_le ((g ^ m).val p) p
  rw [(hi m).1, add_sub_cancel_left, norm_mul, Complex.norm_natCast] at hh
  have hb := norm_le_orbit_bound (g ^ m) p
  rw [(hi m).1] at hb
  linarith

private theorem cone_of_slope (hv : v ≠ 0)
    (hδ : ‖δ‖ < ‖v‖ / 2) (hg : r < ‖v‖ → ‖δ‖ < ‖v‖ - r)
    (ht : 0 ≤ (δ / v).re)
    (he : (‖v‖ + 4 * (|r| + 1)) * |(δ / v).im| < ‖δ‖) :
    ChordCone r v δ := by
  let z := δ / v
  have hz : δ = z * v := (div_mul_cancel₀ δ hv).symm
  have hn : ‖δ‖ = ‖z‖ * ‖v‖ := by rw [hz, norm_mul]
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hb : ‖δ‖ ≤ (z.re + |z.im|) * ‖v‖ := by
    rw [hn]
    apply mul_le_mul_of_nonneg_right _ hp.le
    simpa only [abs_of_nonneg (show 0 ≤ z.re from ht)] using Complex.norm_le_abs_re_add_abs_im z
  have hs : 4 * (|r| + 1) * |z.im| < z.re * ‖v‖ := by
    change (‖v‖ + 4 * (|r| + 1)) * |z.im| < ‖δ‖ at he
    linarith
  have ht' : 0 < z.re := pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) hs) hp.le
  have hu : ‖z‖ < 1 / 2 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith
  refine ⟨hg, z.re, ht', (Complex.re_le_norm z).trans_lt hu, ?_⟩
  have hsub : δ - z.re * v = (z.im : ℂ) * Complex.I * v := by
    linear_combination hz - v * Complex.re_add_im z
  rw [hsub, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  linarith [mul_lt_mul_of_pos_right hs hp]

/-- In each fixed-displacement part of a synchronized pair orbit, distance
is locally controlled by the perpendicular projection. The radius and
constant do not depend on the specific orbit. -/
theorem chord_projection (r : ℝ) (hv : v ≠ 0) :
    ∃ D > (0 : ℝ), ∃ C > (0 : ℝ), ∀ x y : ℂ, SameStabilizer r x (x + v) →
      (∃ g : GG 5 5 r r, g.val x = y ∧ g.val (x + v) = y + v) →
      ‖x - y‖ < D → ‖x - y‖ ≤ C * |((x - y) / v).im| := by
  let D := if r < ‖v‖ then min (‖v‖ / 2) (‖v‖ - r) else ‖v‖ / 2
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hD : 0 < D := by unfold D; split <;> simp_all [sub_pos]
  refine ⟨D, hD, ‖v‖ + 4 * (|r| + 1), by positivity, ?_⟩
  have forward (p δ : ℂ) (hs : SameStabilizer r p (p + v)) (g : GG 5 5 r r)
      (hg : g.val p = p + δ) (hg' : g.val (p + v) = p + δ + v)
      (hd : ‖δ‖ < D) (ht : 0 ≤ (δ / v).re) :
      ‖δ‖ ≤ (‖v‖ + 4 * (|r| + 1)) * |(δ / v).im| := by
    by_contra! hf
    have hδ : ‖δ‖ < ‖v‖ / 2 := hd.trans_le (by unfold D; split <;> simp)
    have hgap (hh : r < ‖v‖) : ‖δ‖ < ‖v‖ - r := by
      rw [show D = min (‖v‖ / 2) (‖v‖ - r) from ite_eq_left hh] at hd
      exact (lt_min_iff.mp hd).2
    have hz := hs.eq_zero_of_cone hv (cone_of_slope hv hδ hgap ht hf) g hg hg'
    simp [hz] at hf
  rintro x y hs ⟨g, hg, hg'⟩ hd
  rcases le_total 0 ((x - y) / v).re with ht | ht
  · have hy := hs.map g
    rw [hg, hg'] at hy
    apply forward y (x - y) hy g⁻¹ _ _ hd ht
    · rw [add_sub_cancel, ← hg]; exact g.val.symm_apply_apply _
    · rw [add_sub_cancel, ← hg']; exact g.val.symm_apply_apply _
  · have ht' : 0 ≤ ((y - x) / v).re := by
      rw [← neg_sub x y, neg_div, Complex.neg_re]
      exact neg_nonneg.mpr ht
    have hh := forward x (y - x) hs g (by rw [add_sub_cancel, hg])
      (by rw [add_sub_cancel, hg']) (by rwa [norm_sub_rev]) ht'
    rwa [← neg_sub x y, neg_div, Complex.neg_im, abs_neg, norm_neg] at hh

end TDCSG.Five.Label

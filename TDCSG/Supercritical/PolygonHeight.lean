/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.PolygonHeightAngles
public import TDCSG.Supercritical.PolygonHeightLower

/-!
# Exact thresholds for a small order opposite a large order

For orders `3 ≤ m ≤ 6` and `20 ≤ n`, the side of the order-`m` polygon
through the other centre gives both universal infinitude thresholds.
The upper bound uses a pair of switches. Noncentral seeds in the open
order-`n` disk already have infinite orbit at a smaller radius.
-/

public section

open Set Metric Complex
open scoped Real

namespace TDCSG.Supercritical

variable {m n a b : ℕ} {c p : ℂ} {r t : ℝ}

namespace PolygonHeight

open Height.Mixed

/-- The annulus `t ≤ d ≤ r` in the order-`n` chart is preserved by a
positive pair of switches whenever the squared radius deficit is at
most `0.08 * t`. Only the upper bound matters at the intervening chart. -/
theorem infinite_orbit (hm : 3 ≤ m) (hm' : m ≤ 6) (hn : 20 ≤ n)
    (hc : ‖c‖ = 1) (hg : diskPerm n c r ∈ GG a b r r)
    (hg' : diskPerm m (-c) r ∈ GG a b r r)
    (ht : t ≤ 0.05) (hr : r ≤ 4 * Real.sin (π / m))
    (hgap : (4 * Real.sin (π / m)) ^ 2 - 0.08 * t ≤ r ^ 2)
    (h₁ : t ≤ dist p c) (h₂ : dist p c ≤ r) :
    (orbit a b r r p).Infinite := by
  intro hfin
  obtain ⟨k, hk, hi, hs⟩ := exists_exponent hn hm
  let L := n.lcm m
  have hL : 0 < L := Nat.lcm_pos (by omega) (by omega)
  obtain ⟨F, hF⟩ := Height.exists_extension hL hk
  let P := fun z : ℂ ↦ t ≤ ‖z‖ ∧ ‖z‖ ≤ r
  let A := chart a b L r P p c
  have hc₀ := norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero)
  have hp : ‖1 - p / c‖ = dist p c := by
    rw [show 1 - p / c = (c - p) / c by field_simp,
      norm_div, hc, div_one, norm_sub_rev, dist_eq_norm]
  have hne : A.Nonempty := by
    refine ⟨(1, 1 - p / c), one_pow _, ⟨?_, ?_⟩, 1, one_mem _, ?_⟩
    · exact h₁.trans_eq hp.symm
    · exact hp.trans_le h₂
    · simp
      field_simp
  obtain ⟨⟨v, z⟩, h, hmax⟩ := Set.exists_max_image A (fun x ↦ (F x.2).re)
    (finite_chart hL hc hfin) hne
  have hv : v ^ L = 1 := h.1
  have hz : P z := h.2.1
  let q := exp (((2 * (π / m) : ℝ) : ℂ) * I)
  have hq : q ^ m = 1 ∧ q ^ k ≠ 1 := by
    simpa [q] using rotation_root hm (hk.of_dvd_right (Nat.dvd_lcm_right n m))
      (q := 1) (by decide) (by omega)
  obtain ⟨e, δ, he, he', heq, hδ, hgain⟩ := positive_pair hn hi hs
    (norm_eq_one_of_pow_eq_one hv hL.ne') hq.2 z (π / 3 - π / m)
  obtain ⟨hA, hB, hC⟩ := pair_bounds hm hm' hn (hz.2.trans hr) he' heq hδ
  have hr₀ := dist_nonneg.trans h₂
  have hd : (4 * Real.sin (π / m)) ^ 2 - 0.08 * ‖z‖ ≤ r ^ 2 := by
    linarith [hz.1]
  have hstep := chart_switch (Q := fun w ↦ ‖w‖ ≤ r) (by omega : 3 ≤ n)
    (Nat.dvd_lcm_left n m) hL hc hg h hz.2 he
    (le_of_sq_le_sq (hA.trans hd) hr₀)
  have he₀ := norm_ne_zero_iff.mp (he'.trans_ne one_ne_zero)
  have hf : (e * q / e) ^ m = 1 := by rw [mul_div_cancel_left₀ _ he₀, hq.1]
  have hstep' := chart_switch (Q := P) hm (Nat.dvd_lcm_right n m) hL
    (by rwa [norm_neg]) hg' hstep hstep.2.1 hf
    ⟨ht.trans hC, le_of_sq_le_sq (hB.trans hd) hr₀⟩
  rw [neg_neg] at hstep'
  have hle := hmax _ hstep'
  change (F (2 * (e * q) - (2 * e - z))).re ≤ (F z).re at hle
  simp only [two_mul, map_sub, map_add, hF e hstep.1, hF (e * q) hstep'.1,
    Complex.sub_re, Complex.add_re] at hle
  linarith

/-- A noncentral open seed on the large-order side has infinite orbit
already at a smaller radius. -/
theorem exists_infinite_lt (hm : 3 ≤ m) (hm' : m ≤ 6) (hn : 20 ≤ n)
    (hc : ‖c‖ = 1) (hg : ∀ r, diskPerm n c r ∈ GG a b r r)
    (hg' : ∀ r, diskPerm m (-c) r ∈ GG a b r r)
    (h₁ : 0 < dist p c) (h₂ : dist p c < 4 * Real.sin (π / m)) :
    ∃ r : ℝ, dist p c ≤ r ∧ r < 4 * Real.sin (π / m) ∧ (orbit a b r r p).Infinite := by
  let t := min (dist p c) 0.05
  let R := 4 * Real.sin (π / m)
  let r := max (dist p c) (√(R ^ 2 - 0.08 * t))
  have hR : 0 < R := h₁.trans h₂
  have ht : 0 < t := lt_min h₁ (by norm_num)
  have hr : r < R := max_lt h₂ ((Real.sqrt_lt' hR).mpr (by linarith))
  have hd : dist p c ≤ r := le_max_left _ _
  refine ⟨r, hd, hr, infinite_orbit hm hm' hn hc (hg r) (hg' r) (min_le_right _ _)
    hr.le ?_ (min_le_left _ _) hd⟩
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (R ^ 2 - 0.08 * t))
    (le_max_right (dist p c) _) 2
  rw [Real.sq_sqrt'] at hsq
  exact (le_max_left _ _).trans hsq

private theorem overlap_nonempty (hm : 3 ≤ m) (hm' : m ≤ 6) :
    (overlap (4 * Real.sin (π / m))).Nonempty := by
  have h : 1 ≤ 4 * Real.sin (π / m) := le_trans (by norm_num) (two_le_side hm hm')
  exact ⟨0, by simpa [overlap, leftDisk, rightDisk, leftCenter, rightCenter]⟩

theorem admissible_left (hm : 3 ≤ m) (hn : 20 ≤ n) : Admissible m n := by
  refine ⟨hm, by omega, ?_⟩
  have hl := hn.trans (Nat.le_lcm_right n (show 0 < m by omega))
  simp
  omega

theorem admissible_right (hm : 3 ≤ m) (hn : 20 ≤ n) : Admissible n m := by
  refine ⟨by omega, hm, ?_⟩
  have hl := hn.trans (Nat.le_lcm_left n (show 0 < m by omega))
  simp
  omega

end PolygonHeight

open PolygonHeight

/-- With the small order on the left, the polygon side is the exact threshold
for universal infinitude on the overlap and on the union. -/
theorem polygon_thresholds_left (hm : 3 ≤ m) (hm' : m ≤ 6) (hn : 20 ≤ n) :
    overlapSuperRadius m n = 4 * Real.sin (π / m) ∧
      superRadius m n = 4 * Real.sin (π / m) := by
  have h := admissible_left hm hn
  have he := overlapSuperRadius_eq_superRadius_of_min_le_six h (by omega)
  suffices hU : overlapSuperRadius m n = 4 * Real.sin (π / m) from ⟨hU, he.symm.trans hU⟩
  refine le_antisymm ((allInfinite_overlap_iff h).mp ⟨overlap_nonempty hm hm', ?_⟩)
    ((four_mul_sin_le_superRadius h).1.trans_eq he.symm)
  intro p hp
  exact infinite_orbit hm hm' hn (c := 1) (t := 0) (by simp)
    (permB_mem_GG _ _ _ _) (permA_mem_GG _ _ _ _) (by norm_num) le_rfl
    (by simp) dist_nonneg (mem_closedBall.mp hp.2)

/-- With the small order on the right, the same polygon gives both thresholds. -/
theorem polygon_thresholds_right (hm : 3 ≤ m) (hm' : m ≤ 6) (hn : 20 ≤ n) :
    overlapSuperRadius n m = 4 * Real.sin (π / m) ∧
      superRadius n m = 4 * Real.sin (π / m) := by
  have h := admissible_right hm hn
  have he := overlapSuperRadius_eq_superRadius_of_min_le_six h (by omega)
  suffices hU : overlapSuperRadius n m = 4 * Real.sin (π / m) from ⟨hU, he.symm.trans hU⟩
  refine le_antisymm ((allInfinite_overlap_iff h).mp ⟨overlap_nonempty hm hm', ?_⟩)
    ((four_mul_sin_le_superRadius h).2.trans_eq he.symm)
  intro p hp
  exact infinite_orbit hm hm' hn (c := -1) (t := 0) (by simp)
    (permA_mem_GG _ _ _ _) (by rw [neg_neg]; exact permB_mem_GG _ _ _ _)
    (by norm_num) le_rfl (by simp) dist_nonneg (mem_closedBall.mp hp.1)

end TDCSG.Supercritical

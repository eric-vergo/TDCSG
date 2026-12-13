/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PentagridTiling
import all TDCSG.Walls.DeepCover

/-!
# A covering bound for all vertices of a unit rhomb tiling

Split each rhomb along its shorter diagonal. The resulting isosceles triangles
have circumradius at most the inverse golden ratio.
-/

@[expose] public section

open Complex Metric
open scoped goldenRatio ComplexConjugate

namespace TDCSG.Five.Label

private theorem center_sq {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {t : ℝ}
    (ht : t * (2 + 2 * (u * conj v).re) = 1) :
    let c := t • (u + v)
    ‖c‖ ^ 2 = t ∧ ‖u - c‖ ^ 2 = t ∧ ‖v - c‖ ^ 2 = t := by
  intro c
  have hc : ‖c‖ ^ 2 = t := by
    unfold c
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Complex.sq_norm, normSq_add,
      ← Complex.sq_norm, ← Complex.sq_norm, hu, hv]
    linear_combination t * ht
  have he (a b : ℂ) (ha : ‖a‖ = 1) (he : c = t • (a + b))
      (hd : (a * conj b).re = (u * conj v).re) : ‖a - c‖ ^ 2 = t := by
    rw [Complex.sq_norm, normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm, ha, hc,
      he, real_smul, map_mul, conj_ofReal, map_add, mul_left_comm, mul_re, ofReal_re,
      ofReal_im, zero_mul, sub_zero, mul_add, add_re, mul_conj, ofReal_re, ← Complex.sq_norm,
      ha, hd]
    linarith
  exact ⟨hc, he u v hu rfl rfl, he v u hv (by rw [add_comm])
    (by simp only [mul_re, conj_re, conj_im]; ring)⟩

private theorem inv_phi_sq : (φ - 1) ^ 2 = (φ + 1)⁻¹ := by
  rw [← Real.goldenRatio_sq, ← inv_pow]
  have h : φ - 1 = φ⁻¹ := by
    apply (mul_right_cancel₀ Real.goldenRatio_pos.ne' : ∀ {a b : ℝ}, a * φ = b * φ → a = b)
    rw [inv_mul_cancel₀ Real.goldenRatio_pos.ne']
    nlinarith [Real.goldenRatio_sq]
  rw [h]

/-- Distances to the circumcentre for the triangle at a thick rhomb's acute corner. -/
theorem circumcenter_dist {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hd : (u * conj v).re = (φ - 1) / 2) :
    let c := ((φ + 1 : ℝ)⁻¹) • (u + v)
    ‖c‖ = φ - 1 ∧ ‖u - c‖ = φ - 1 ∧ ‖v - c‖ = φ - 1 := by
  have ht : (φ + 1)⁻¹ * (2 + 2 * (u * conj v).re) = 1 := by
    rw [hd, show 2 + 2 * ((φ - 1) / 2) = φ + 1 by ring]
    exact inv_mul_cancel₀ (by linarith [Real.one_lt_goldenRatio])
  obtain ⟨hc, ha, hb⟩ := center_sq hu hv ht
  rw [← inv_phi_sq] at hc ha hb ⊢
  have h (z : ℂ) := (sq_eq_sq₀ (norm_nonneg z) (sub_pos.mpr Real.one_lt_goldenRatio).le).mp
  exact ⟨h _ hc, h _ ha, h _ hb⟩

private theorem nearest_of_hull {S : Set ℂ} {x c : ℂ} {r : ℝ}
    (hx : x ∈ convexHull ℝ (S ∩ closedBall c r)) : ∃ p ∈ S, ‖x - p‖ ≤ r := by
  by_contra! hn
  let L (p : ℂ) := 2 * ((x - c) * conj p).re
  have hl : IsLinearMap ℝ L := by
    constructor
    · intro p q
      unfold L
      rw [map_add, mul_add, add_re, mul_add]
    · intro a p
      unfold L
      rw [real_smul, map_mul, conj_ofReal, mul_left_comm (x - c), mul_re, ofReal_re,
        ofReal_im, zero_mul, sub_zero, smul_eq_mul, mul_left_comm]
  have he (p : ℂ) : ‖x - p‖ ^ 2 - ‖c - p‖ ^ 2 = ‖x‖ ^ 2 - ‖c‖ ^ 2 - L p := by
    unfold L
    simp only [Complex.sq_norm, normSq_sub, sub_mul, sub_re]
    ring
  have hs : S ∩ closedBall c r ⊆ {p | L p < ‖x‖ ^ 2 - ‖c‖ ^ 2} := by
    rintro p ⟨hp, h⟩
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at h
    have h' := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (h.trans_lt (hn _ hp))
    change L p < _
    linarith [he p]
  have h : L x < ‖x‖ ^ 2 - ‖c‖ ^ 2 := convexHull_min hs (convex_halfSpace_lt hl _) hx
  have hh := he x
  rw [sub_self, norm_zero] at hh
  nlinarith [sq_nonneg ‖c - x‖]

private theorem triangle_cover {S : Set ℂ} {z u v : ℂ} (hz : z ∈ S) (h₁ : z + u ∈ S)
    (h₂ : z + v ∈ S) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hd : (φ - 1) / 2 ≤ (u * conj v).re)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    ∃ p ∈ S, ‖z + a • u + b • v - p‖ ≤ φ - 1 := by
  let t := (2 + 2 * (u * conj v).re)⁻¹
  let c := t • (u + v)
  have hp : 0 < φ + 1 := by linarith [Real.one_lt_goldenRatio]
  have hd' : φ + 1 ≤ 2 + 2 * (u * conj v).re := by linarith
  have ht : t ≤ (φ - 1) ^ 2 := by
    rw [inv_phi_sq]
    simpa [t, one_div] using one_div_le_one_div_of_le hp hd'
  obtain ⟨hc, hu', hv'⟩ := center_sq hu hv (show t * (2 + 2 * (u * conj v).re) = 1 from
    inv_mul_cancel₀ (hp.trans_le hd').ne')
  have hn (w : ℂ) (hw : ‖w‖ ^ 2 = t) : ‖w‖ ≤ φ - 1 :=
    (sq_le_sq₀ (norm_nonneg _) (sub_pos.mpr Real.one_lt_goldenRatio).le).mp (hw.trans_le ht)
  let T := S ∩ closedBall (z + c) (φ - 1)
  have hz' : z ∈ T := ⟨hz, by simpa [mem_closedBall, dist_eq_norm] using hn c hc⟩
  have h₁' : z + u ∈ T := ⟨h₁, by simpa [mem_closedBall, dist_eq_norm] using hn (u - c) hu'⟩
  have h₂' : z + v ∈ T := ⟨h₂, by simpa [mem_closedBall, dist_eq_norm] using hn (v - c) hv'⟩
  have h := (convex_convexHull ℝ T).sum_mem
    (t := Finset.univ) (w := ![1 - (a + b), a, b]) (z := ![z, z + u, z + v])
    (by
      intro i _
      fin_cases i
      · exact sub_nonneg.mpr hab
      · exact ha
      · exact hb)
    (by rw [Fin.sum_univ_three]; simp; ring)
    (by
      intro i _
      apply subset_convexHull
      fin_cases i
      · exact hz'
      · exact h₁'
      · exact h₂')
  rw [Fin.sum_univ_three] at h
  change (1 - (a + b)) • z + a • (z + u) + b • (z + v) ∈ convexHull ℝ T at h
  rw [show (1 - (a + b)) • z + a • (z + u) + b • (z + v) = z + a • u + b • v by
    simp only [real_smul, ofReal_sub, ofReal_one, ofReal_add]; ring] at h
  exact nearest_of_hull h

private theorem acute_cover {S : Set ℂ} {z u v : ℂ} (hz : z ∈ S) (h₁ : z + u ∈ S)
    (h₂ : z + v ∈ S) (h₃ : z + u + v ∈ S) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hd : (φ - 1) / 2 ≤ (u * conj v).re) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : ∃ p ∈ S, ‖z + a • u + b • v - p‖ ≤ φ - 1 := by
  rcases le_total (a + b) 1 with h | h
  · exact triangle_cover hz h₁ h₂ hu hv hd ha.1 hb.1 h
  rw [show z + a • u + b • v = z + u + v + (1 - a) • (-u) + (1 - b) • (-v) by
    rw [sub_smul, sub_smul, one_smul, one_smul, smul_neg, smul_neg]; abel]
  exact triangle_cover h₃ (by rwa [show z + u + v + -u = z + v by abel])
    (by rwa [show z + u + v + -v = z + u by abel]) (by simpa) (by simpa)
    (by simpa only [map_neg, neg_mul_neg] using hd) (sub_nonneg.mpr ha.2)
    (sub_nonneg.mpr hb.2) (by linarith)

private theorem dir_dot (i j : Fin 5) :
    (φ - 1) / 2 ≤ (dir i * conj (dir j)).re ∨ (φ - 1) / 2 ≤ -(dir i * conj (dir j)).re := by
  rw [dir_mul_conj_dir]
  generalize i - j = k
  fin_cases k
  · left; change _ ≤ (zeta ^ 0).re; rw [pow_zero, one_re]; linarith [Real.goldenRatio_lt_two]
  · left; change _ ≤ (zeta ^ 1).re; rw [pow_one, re_zeta]
  · right; change _ ≤ -(zeta ^ 2).re; rw [re_zeta_sq]; linarith
  · right; change _ ≤ -(zeta ^ 3).re; rw [re_zeta_pow_three]; linarith
  · left; change _ ≤ (zeta ^ 4).re; rw [re_zeta_pow_four]

/-- A unit rhomb is covered by inverse-golden-radius disks about its corners. -/
theorem gridRhomb_cover {S : Set ℂ} {z x : ℂ} {i j : Fin 5} (hs : rhombVertices z i j ⊆ S)
    (hx : x ∈ gridRhomb z i j) : ∃ p ∈ S, ‖x - p‖ ≤ φ - 1 := by
  obtain ⟨a, b, ha, hb, rfl⟩ := rhomb_coeffs hx
  have hz : z ∈ S := hs (by simp [rhombVertices])
  have h₁ : z + dir i ∈ S := hs (by simp [rhombVertices])
  have h₂ : z + dir j ∈ S := hs (by simp [rhombVertices])
  have h₃ : z + dir i + dir j ∈ S := hs (by simp [rhombVertices])
  rcases dir_dot i j with hd | hd
  · exact acute_cover hz h₁ h₂ h₃ (norm_dir _) (norm_dir _) hd ha hb
  rw [show z + a • dir i = z + dir i + (1 - a) • (-dir i) by
    rw [sub_smul, one_smul, smul_neg]; abel]
  have h : 1 - a ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ha.2, sub_le_self _ ha.1⟩
  exact acute_cover h₁ (by simpa using hz) h₃ (by simpa using h₂)
    (by simp) (norm_dir _) (by simpa only [neg_mul, neg_re] using hd) h hb

/-- Every detected rhomb tiling has covering radius at most the inverse golden ratio. -/
theorem RhombTiling.cover {S : Set ℂ} (h : RhombTiling S) (x : ℂ) : ∃ p ∈ S, ‖x - p‖ ≤ φ - 1 := by
  obtain ⟨_, ⟨_, _, _, -, hs, rfl⟩, hx⟩ := h.covers x
  exact gridRhomb_cover hs hx

theorem penroseSide_cover (k : ℕ) (x : ℂ) : ∃ p ∈ penroseSide k, ‖x - p‖ ≤ φ - 1 :=
  (penroseSide_rhombTiling k).cover x

theorem GenericShift.cover {u : ℂ} (hu : GenericShift u) (x : ℂ) :
    ∃ p ∈ penroseWindow u, ‖x - p‖ ≤ φ - 1 :=
  hu.rhombTiling.cover x

end TDCSG.Five.Label

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.EqualGap
public import TDCSG.Supercritical.OverlapMono
import TDCSG.Supercritical.SharpOverlapGeometry
import TDCSG.BoundaryContact
import TDCSG.CriticalRadius.FoldedWalk
import TDCSG.CriticalRadius.RadiusLens
import TDCSG.CriticalRadius.SeedThreshold
import TDCSG.CriticalRadius.UniformUpperBound
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exact overlap threshold at large equal orders

For every order `n ≥ 629`, the overlap threshold `overlapSuperRadius n n` equals
`necklaceRadius n`, and every overlap orbit is infinite exactly at and above this value.
-/

public section

open Complex Metric Set TDCSG.CriticalRadius.FoldedWalk
open scoped Real ComplexConjugate

namespace TDCSG.Supercritical

variable {n : ℕ} {r b : ℝ} {p : ℂ}

namespace SharpOverlap

private theorem quadrant_minimum (hn : n ≠ 0) (hp : p ∈ overlap r)
    (hf : (orbit n n r r p).Finite) :
    ∃ x ∈ overlap r, 0 ≤ x.re ∧ 0 ≤ x.im ∧ (orbit n n r r x).Finite ∧
      ∀ z ∈ orbit n n r r x, z ∈ overlap r → ‖x‖ ≤ ‖z‖ := by
  let S := symmetrizedOrbit n r p
  let K := S ∩ overlap r
  have hS : S.Finite := finite_symmetrizedOrbit hn hf
  have hpK : p ∈ K := ⟨mem_iUnion₂.mpr ⟨p, by simp, mem_orbit_self _ _ _ _ _⟩, hp⟩
  obtain ⟨x, hx, hmin⟩ := Set.exists_min_image K (‖·‖) (hS.inter_of_left _) ⟨p, hpK⟩
  have hx' : ∃ y ∈ K, 0 ≤ y.re ∧ ‖y‖ = ‖x‖ := by
    rcases le_total 0 x.re with h | h
    · exact ⟨x, hx, h, rfl⟩
    refine ⟨-x, ⟨neg_mem_symmetrizedOrbit hn hx.1, ?_, ?_⟩, neg_nonneg.mpr h, norm_neg _⟩
    · rw [leftDisk, mem_closedBall, leftCenter, dist_neg_neg]
      exact hx.2.2
    · rw [rightDisk, mem_closedBall, show rightCenter = -leftCenter by
        simp [leftCenter, rightCenter], dist_neg_neg]
      exact hx.2.1
  obtain ⟨y, hy, hre, he⟩ := hx'
  have hy' : ∃ z ∈ K, 0 ≤ z.re ∧ 0 ≤ z.im ∧ ‖z‖ = ‖x‖ := by
    rcases le_total 0 y.im with h | h
    · exact ⟨y, hy, hre, h, he⟩
    have hc (c : ℂ) (he : conj c = c) : dist (conj y) c = dist y c := by
      rw [← he, dist_eq_norm, ← map_sub, norm_conj, he, dist_eq_norm]
    refine ⟨conj y, ⟨conj_mem_symmetrizedOrbit hn hy.1, ?_, ?_⟩,
      hre, neg_nonneg.mpr h, (norm_conj y).trans he⟩
    · rw [leftDisk, mem_closedBall, hc _ (by simp [leftCenter])]
      exact hy.2.1
    · rw [rightDisk, mem_closedBall, hc _ (by simp [rightCenter])]
      exact hy.2.2
  obtain ⟨z, hz, hz₁, hz₂, hzx⟩ := hy'
  have hsub : orbit n n r r z ⊆ S := by
    obtain ⟨a, ha, hza⟩ := mem_iUnion₂.mp hz.1
    rw [CriticalRadius.orbit_eq_of_mem hza]
    exact fun _ h ↦ mem_iUnion₂.mpr ⟨a, ha, h⟩
  exact ⟨z, hz.2, hz₁, hz₂, hS.subset hsub, fun w hw hw' ↦
    hzx.trans_le (hmin w ⟨hsub hw, hw'⟩)⟩

private theorem chord_identities (n : ℕ) :
    let u := exp (-(2 * π * I / n))
    ‖1 - u‖ ^ 2 = 4 * Real.sin (π / n) ^ 2 ∧
    ‖2 - u‖ ^ 2 = 1 + 8 * Real.sin (π / n) ^ 2 := by
  intro u
  have hu : ‖u‖ = 1 := norm_exp_rotationAngle n
  have hre : u.re = 1 - 2 * Real.sin (π / n) ^ 2 := by
    rw [show u = exp (((-(2 * (π / n)) : ℝ) : ℂ) * I) by unfold u; push_cast; ring_nf,
      exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_two_mul_eq_one_sub]
  constructor <;>
    rw [norm_sub_rev, ← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, hu] <;>
    simp [hre] <;> ring

/-- The four-block bound for zero leaves room to move the seed by three quarters
of the squared chord at the polygon contact radius. -/
private theorem margin (hn : 25 ≤ n) (hb : b = 2 * Real.sin (π / n))
    (hs : b ^ 2 ≤ 1 / 10000) :
    let u := exp (-(2 * π * I / n))
    ‖2 - u‖ + 272 * ‖1 - u‖ ^ 4 + 3 / 4 * b ^ 2 ≤ necklaceRadius n := by
  intro u
  obtain ⟨h₁, h₂⟩ := chord_identities n
  have ht : ‖1 - u‖ ^ 2 = b ^ 2 := by rw [hb, h₁]; ring
  have hg : ‖2 - u‖ ≤ 1 + b ^ 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hb, h₂]
    nlinarith [sq_nonneg (Real.sin (π / n) ^ 2)]
  have hc : 1 ≤ (Real.cos (π / n))⁻¹ := by
    have hcos := CriticalRadius.three_quarters_le_cos_pi_div (show 5 ≤ n by omega)
    rw [← one_div, le_div_iff₀ (by linarith)]
    simpa using Real.cos_le_one (π / n)
  have hlow : 1 + 9 / 5 * b ^ 2 ≤ necklaceRadius n := by
    rw [necklaceRadius, Real.le_sqrt (by positivity) (by positivity)]
    have hsin : 16 * Real.sin (π / n) ^ 2 = 4 * b ^ 2 := by rw [hb]; ring
    rw [hsin]
    nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg b)]
  rw [show 4 = 2 * 2 by rfl, pow_mul, ht]
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg b)]

/-- The small-chord criterion gives infinitude even for seeds on a rim at contact. -/
theorem allInfinite_of_small_chord (hn : 25 ≤ n) (hb : b = 2 * Real.sin (π / n))
    (hsmall : b ≤ 1 / 100) :
    AllInfinite n n (necklaceRadius n) (overlap (necklaceRadius n)) := by
  have h₀ : 0 ≤ b := by
    have hn' : (25 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hb]
    exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (div_le_self Real.pi_pos.le (by linarith)))
  have hs : b ^ 2 ≤ 1 / 10000 := by
    exact (pow_le_pow_left₀ h₀ hsmall 2).trans (by norm_num)
  have h := margin hn hb hs
  have hi₀ := CriticalRadius.infinite_orbit_zero_norm_two_sub_exp_add hn
  have hr : 1 ≤ necklaceRadius n :=
    (one_lt_of_infinite hi₀).le.trans ((le_add_of_nonneg_right (by positivity)).trans h)
  refine ⟨⟨0, by simp [overlap, leftDisk, rightDisk, leftCenter, rightCenter, hr]⟩, ?_⟩
  intro p hp hf
  obtain ⟨x, hx, hx₁, hx₂, hfin, hmin⟩ := quadrant_minimum (by omega) hp hf
  have hnorm := norm_le_of_sharp_minimum hn hb hsmall rfl hx hx₁ hx₂ hmin
  have hi := CriticalRadius.infinite_orbit_add_dist hi₀ x
  have hd : dist 0 x ≤ 3 / 4 * b ^ 2 := by rwa [dist_zero_left]
  have hle := (add_le_add le_rfl hd).trans h
  exact hi (hfin.subset (orbit_mono n n hle hle x))

end SharpOverlap

/-- At every equal order at least 629, the first additional contact between
the two polygons is the exact threshold for universal infinitude in the overlap. -/
theorem overlapSuperRadius_eq_necklaceRadius (hn : 629 ≤ n) :
    overlapSuperRadius n n = necklaceRadius n := by
  have hn' : (629 : ℝ) ≤ n := by exact_mod_cast hn
  have hsmall : 2 * Real.sin (π / n) ≤ 1 / 100 := by
    have h := div_le_div₀ (by norm_num : (0 : ℝ) ≤ 3.1416) Real.pi_lt_d4.le
      (by norm_num) hn'
    linarith [Real.sin_lt (by positivity : 0 < π / n)]
  have ha : Admissible n n := admissible_of_seven_le (by omega) (by omega)
  exact le_antisymm ((allInfinite_overlap_iff ha).mp
    (SharpOverlap.allInfinite_of_small_chord (by omega) rfl hsmall))
    (necklaceRadius_le_overlapSuperRadius (by omega))

/-- The closed overlap includes the threshold for all sufficiently large equal orders. -/
theorem allInfinite_overlap_iff_necklaceRadius_le (hn : 629 ≤ n) :
    AllInfinite n n r (overlap r) ↔ necklaceRadius n ≤ r := by
  rw [allInfinite_overlap_iff (admissible_of_seven_le (by omega) (by omega)),
    overlapSuperRadius_eq_necklaceRadius hn]

/-- The polygon contact radius is algebraic at every order. -/
theorem isAlgebraic_necklaceRadius (n : ℕ) : IsAlgebraic ℚ (necklaceRadius n) := by
  have h := (isAlgebraic_norm_two_sub_exp n).pow 2
  rw [(SharpOverlap.chord_identities n).2] at h
  have hs : IsAlgebraic ℚ (Real.sin (π / n) ^ 2) := by
    rw [show Real.sin (π / n) ^ 2 =
      (1 + 8 * Real.sin (π / n) ^ 2 - 1) * (8 : ℝ)⁻¹ by ring]
    exact (h.sub isAlgebraic_one).mul (isAlgebraic_natCast 8).inv
  have hc : IsAlgebraic ℚ (Real.cos (π / n) ^ 2) := by
    rw [Real.cos_sq']
    exact isAlgebraic_one.sub hs
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [necklaceRadius, Real.sq_sqrt (by positivity), inv_pow]
  exact hc.inv.add ((isAlgebraic_natCast 16).mul hs)

/-- The overlap threshold is algebraic at every equal order at least 629. -/
theorem isAlgebraic_overlapSuperRadius_equal (hn : 629 ≤ n) :
    IsAlgebraic ℚ (overlapSuperRadius n n) := by
  rw [overlapSuperRadius_eq_necklaceRadius hn]
  exact isAlgebraic_necklaceRadius n

end TDCSG.Supercritical

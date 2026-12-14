/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.FoldedWalk
import TDCSG.CriticalRadius.Attainment
import TDCSG.CriticalRadius.Nonempty
import TDCSG.CriticalRadius.SeedThreshold
import TDCSG.CriticalRadius.SevenUpper
import TDCSG.SmallRadii
import TDCSG.Supercritical.DescentAngle

/-!
# A boundary-sector criterion below order-seven criticality

A finite switch trap lifts to a finite physical orbit by including all seven
rotations and both disk charts. At or above criticality, radial transport and the
equal-order symmetries put an infinite orbit in the tested sector.
-/

public section

open Complex Metric Set TDCSG.CriticalRadius TDCSG.CriticalRadius.FoldedWalk
open scoped ComplexConjugate Real

namespace TDCSG.Seven

local notation "ζ" => zeta 7

private theorem zeta_pow_mod_seven (j : ℕ) : ζ ^ (j % 7) = ζ ^ j := by
  conv_rhs => rw [← Nat.mod_add_div j 7, pow_add, pow_mul,
    zeta_pow_order (by decide : (7 : ℕ) ≠ 0), one_pow, mul_one]

/-- Lift the folded vertices to the two physical charts and all rotation frames. -/
private theorem finite_orbit_of_switch_trap {r : ℝ} {z : ℂ} {S : Set ℂ}
    (hfinite : S.Finite) (hz : z ∈ S)
    (htrap : ∀ x ∈ S, ∀ k : ℕ, k < 7 → ‖ζ ^ k - x‖ ≤ r / 2 → ζ ^ k - x ∈ S) :
    (orbit 7 7 r r (physical z)).Finite := by
  let T : Set ℂ := ⋃ j ∈ {j : ℕ | j < 7}, (fun x ↦ physical (ζ ^ j * x)) '' S
  let U := T ∪ Neg.neg '' T
  have hT : T.Finite := (finite_lt_nat 7).biUnion fun _ _ ↦ hfinite.image _
  have hU : U.Finite := hT.union (hT.image _)
  have hmem (j : ℕ) {x : ℂ} (hx : x ∈ S) : physical (ζ ^ j * x) ∈ T :=
    mem_iUnion₂.mpr ⟨j % 7, Nat.mod_lt j (by decide), x, hx, by rw [zeta_pow_mod_seven]⟩
  have hneg {p : ℂ} (hp : p ∈ U) : -p ∈ U := by
    rcases hp with hp | ⟨q, hq, rfl⟩
    · exact .inr ⟨p, hp, rfl⟩
    · exact .inl (by simpa only [neg_neg] using hq)
  have hApos (j : ℕ) {x : ℂ} (hx : x ∈ S) (hp : physical (ζ ^ j * x) ∈ leftDisk r) :
      permA 7 r (physical (ζ ^ j * x)) ∈ U := by
    have he := permA_pow_physical (n := 7) (k := 1) (physical_mem_leftDisk.mp hp)
    have hf : Letter.factor 7 .a = ζ ^ 6 := by
      rw [← Coeffs.conj_zeta, ← conj_factor_a 7, starRingEnd_self_apply]
    rw [pow_one, pow_one, hf, ← mul_assoc, ← pow_add] at he
    exact .inl (he.symm ▸ hmem (6 + j) hx)
  have hA : MapsTo (permA 7 r) U U := by
    intro p hp
    by_cases hpL : p ∈ leftDisk r
    · rcases hp with hp | ⟨q, hq, rfl⟩
      · obtain ⟨j, _, x, hx, rfl⟩ := mem_iUnion₂.mp hp
        exact hApos j hx hpL
      · obtain ⟨j, hj, x, hx, rfl⟩ := mem_iUnion₂.mp hq
        let k := (7 - j) % 7
        have hk : k < 7 := Nat.mod_lt _ (by decide)
        have hjk : ζ ^ j * ζ ^ k = 1 := by
          rw [show k = (7 - j) % 7 from rfl, zeta_pow_mod_seven, ← pow_add,
            Nat.add_sub_of_le hj.le, zeta_pow_order (by decide : (7 : ℕ) ≠ 0)]
        have he : physical (ζ ^ j * (ζ ^ k - x)) = -physical (ζ ^ j * x) := by
          rw [mul_sub, hjk, physical, physical]
          ring
        rw [← he] at hpL ⊢
        have hn := physical_mem_leftDisk.mp hpL
        rw [norm_mul, norm_pow, norm_eq_one_of_pow_eq_one
          (zeta_pow_order (by decide : (7 : ℕ) ≠ 0)) (by decide), one_pow, one_mul] at hn
        exact hApos j (htrap x hx k hk hn) hpL
    · rwa [permA_apply, genA, diskRotation_of_notMem hpL]
  have hB : MapsTo (permB 7 r) U U := by
    intro p hp
    have h := hneg (hA (hneg hp))
    have he := neg_diskPerm 7 r leftCenter (-p)
    rw [show -leftCenter = rightCenter by simp [leftCenter, rightCenter], neg_neg] at he
    rw [permA, he] at h
    exact h
  have hpU : physical z ∈ U := .inl (by simpa only [pow_zero, one_mul] using hmem 0 hz)
  exact hU.subset (orbit_subset hpU
    (mem_preserving_of_mapsTo (by decide) (iterate_genA_self (by decide) r) hA)
    (mem_preserving_of_mapsTo (by decide) (iterate_genB_self (by decide) r) hB))

private theorem exists_infinite_on_left_boundary (hn : (infiniteRadii 7).Nonempty) :
    ∃ p : ℂ, dist p leftCenter = criticalRadius 7 ∧
      (orbit 7 7 (criticalRadius 7) (criticalRadius 7) p).Infinite := by
  obtain ⟨p, hp, hleft | hright⟩ := exists_infinite_orbit_on_boundary_criticalRadius hn
  · exact ⟨p, hleft, hp⟩
  · refine ⟨-p, ?_, (hp.image neg_injective.injOn).mono ?_⟩
    · simpa only [leftCenter, rightCenter, dist_neg_neg] using hright
    · rintro _ ⟨x, hx, rfl⟩
      exact neg_mem_orbit (by decide) hx

/-- Radially move an infinite boundary seed outward by exactly the radius increment. -/
private theorem exists_infinite_on_larger_left_boundary {r : ℝ} (hr : 0 < r)
    (hcr : criticalRadius 7 ≤ r) :
    ∃ p : ℂ, dist p leftCenter = r ∧ (orbit 7 7 r r p).Infinite := by
  have hn : (infiniteRadii 7).Nonempty := ⟨29, twentyNine_mem_infiniteRadii_of_seven_le le_rfl⟩
  obtain ⟨p, hpd, hp⟩ := exists_infinite_on_left_boundary hn
  let c := criticalRadius 7
  have hc : 0 < c := zero_lt_one.trans (one_lt_criticalRadius hn)
  let q := leftCenter + ((r / c : ℝ) : ℂ) * (p - leftCenter)
  have hnorm : ‖p - leftCenter‖ = c := by rw [← dist_eq_norm]; exact hpd
  have hq : dist q leftCenter = r := by
    rw [dist_eq_norm, show q - leftCenter = ((r / c : ℝ) : ℂ) * (p - leftCenter) from
      add_sub_cancel_left _ _, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      hnorm, div_mul_cancel₀ _ hc.ne']
  have hdist : dist p q = r - c := by
    have hcoef : (1 : ℝ) ≤ r / c := (le_div_iff₀ hc).mpr (by simpa only [one_mul] using hcr)
    rw [dist_eq_norm, show p - q = ((1 - r / c : ℝ) : ℂ) * (p - leftCenter) by
      unfold q
      push_cast
      ring, norm_mul, Complex.norm_real, Real.norm_of_nonpos (sub_nonpos.mpr hcoef), hnorm]
    rw [neg_sub, sub_mul, div_mul_cancel₀ _ hc.ne', one_mul]
  have he : criticalRadius 7 + dist p q = r := by change c + dist p q = r; rw [hdist]; ring
  have hi := infinite_orbit_add_dist hp q
  rw [he] at hi
  exact ⟨q, hq, hi⟩

private theorem nine_tenths_lt_cos_pi_div_seven : 0.9 < Real.cos (π / 7) := by
  have h := Coeffs.theta_bounds.1
  change 1.246979603717467 < 2 * Real.cos (2 * π / 7) at h
  rw [show 2 * π / 7 = 2 * (π / 7) by ring, Real.cos_two_mul] at h
  have hc : 0 < Real.cos (π / 7) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact (sq_lt_sq₀ (by norm_num) hc.le).mp (by linarith only [h])

private theorem exists_sector_infinite {r : ℝ} (hr : 0 < r) (hcr : criticalRadius 7 ≤ r) :
    ∃ z : ℂ, ‖z‖ = r / 2 ∧ 0.9 * (r / 2) ≤ z.re ∧ 0 ≤ z.im ∧
      (orbit 7 7 r r (physical z)).Infinite := by
  obtain ⟨p, hpd, hp⟩ := exists_infinite_on_larger_left_boundary hr hcr
  obtain ⟨k, hk⟩ := Supercritical.exists_nearest_power_cos (n := 7) (by decide) 1 (p - leftCenter)
  let u := exp (-(2 * π * I / (7 : ℕ))) ^ k * (p - leftCenter)
  have hpn : ‖p - leftCenter‖ = r := by rw [← dist_eq_norm, hpd]
  have hun : ‖u‖ = r := by
    dsimp only [u]
    rw [norm_mul, norm_pow, norm_exp_rotationAngle, one_pow, one_mul, hpn]
  have hure : r * Real.cos (π / 7) ≤ u.re := by
    change ‖1 - u‖ ^ 2 ≤ _ at hk
    rw [norm_sub_rev, ← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, normSq_one,
      map_one, mul_one, norm_one, hun, hpn, Nat.cast_ofNat] at hk
    linarith only [hk]
  let z := ((1 / 2 : ℝ) : ℂ) * u
  have hzn : ‖z‖ = r / 2 := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), hun]
    ring
  have hzre : 0.9 * (r / 2) ≤ z.re := by
    have he : z.re = u.re / 2 := by
      simp only [z, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      ring
    rw [he]
    linarith only [hure, mul_le_mul_of_nonneg_left nine_tenths_lt_cos_pi_div_seven.le hr.le]
  have hpL : p ∈ leftDisk r := mem_closedBall.mpr hpd.le
  have hrot : physical z = (diskRotation 7 leftCenter r)^[k] p := by
    rw [iterate_diskRotation_of_mem hpL, iterate_rotation]
    change 2 * z - 1 = leftCenter + u
    unfold z leftCenter
    push_cast
    ring
  have hmap : MapsTo (diskRotation 7 leftCenter r) (orbit 7 7 r r p) (orbit 7 7 r r p) :=
    fun _ hq ↦ apply_mem_orbit (permA_mem_GG 7 7 r r) hq
  have hmem : physical z ∈ orbit 7 7 r r p :=
    hrot.symm ▸ hmap.iterate k (mem_orbit_self _ _ _ _ _)
  have hzi : (orbit 7 7 r r (physical z)).Infinite := (orbit_eq_of_mem hmem).symm ▸ hp
  rcases le_total 0 z.im with him | him
  · exact ⟨z, hzn, hzre, him, hzi⟩
  refine ⟨conj z, by simpa only [norm_conj] using hzn, hzre, neg_nonneg.mpr him, ?_⟩
  rw [show physical (conj z) = conj (physical z) by simp only [physical, map_sub, map_mul,
    map_ofNat, map_one]]
  have hinj : Function.Injective (conj : ℂ → ℂ) := (starRingEnd ℂ).injective
  apply (hzi.image hinj.injOn).mono
  rintro _ ⟨x, hx, rfl⟩
  exact conj_mem_orbit (by decide) hx

/-- Finite traps for the folded switches on the indicated boundary sector force the
common physical radius strictly below the order-seven critical radius. -/
theorem lt_criticalRadius_of_sector_traps {r : ℝ} (hr : 0 < r)
    (h : ∀ z : ℂ, ‖z‖ = r / 2 → 0.9 * (r / 2) ≤ z.re → 0 ≤ z.im →
      ∃ S : Set ℂ, S.Finite ∧ z ∈ S ∧ ∀ x ∈ S, ∀ k : ℕ, k < 7 →
        ‖zeta 7 ^ k - x‖ ≤ r / 2 → zeta 7 ^ k - x ∈ S) : r < criticalRadius 7 := by
  by_contra! hcr
  obtain ⟨z, hzn, hzre, hzim, hzinfinite⟩ := exists_sector_infinite hr hcr
  obtain ⟨S, hf, hz, hS⟩ := h z hzn hzre hzim
  exact hzinfinite (finite_orbit_of_switch_trap hf hz hS)

end TDCSG.Seven

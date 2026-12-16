/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.EdgeTranscriptAdaptive
public import TDCSG.Walls.Scan
import TDCSG.DiskUnion
import TDCSG.Physics.Boundary
import TDCSG.CriticalRadius.Five
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Finite certificates from fivefold membership records

On a domain of sites avoiding all rim contacts, at and above the necklace radius,
the sets admitting a positive certificate at each member are the relatively open sets.
At the first critical radius every infinite seed admits pointwise localization.
An arithmetic obstruction excludes both rims on the fivefold zero orbit at criticality
and at four.
-/

@[expose] public section

open Filter Metric Set TDCSG.CriticalRadius TDCSG.Supercritical
open scoped Topology ComplexConjugate goldenRatio

namespace TDCSG.Scan

variable {n : ℕ} {r : ℝ} {D : Set ℂ} {S : Set D} {x : D}

/-- One globally returning experiment whose record at `x` forces membership in `S`
among the allowed sites. Its word may depend on the site. -/
def Certificate (n : ℕ) (r : ℝ) {D : Set ℂ} (S : Set D) (x : D) : Prop :=
  ∃ w, (∀ p, applyWord n r w p = p) ∧ ∀ y : D, bits n r w x = bits n r w y → y ∈ S

/-- Arbitrarily fine localization certifies any neighborhood, including at contact sites. -/
theorem certificate_of_mem_nhds (hr : necklaceRadius 5 ≤ r) (hD : D ⊆ closedUnion r)
    (h : S ∈ 𝓝 x) : Certificate 5 r S x := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨w, hw, hs⟩ := finite_scan hr hε
  exact ⟨w, hw, fun y hy ↦ hb (mem_ball.mpr (hs y (hD y.property) x (hD x.property) hy.symm))⟩

/-- With no reachable rim, a positive certificate persists on a neighborhood. -/
theorem Certificate.mem_nhds (hx : ∀ N, OffRims n r N x) : Certificate n r S x → S ∈ 𝓝 x := by
  rintro ⟨w, -, hw⟩
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp (hx w.length).eventually_same
  exact Metric.mem_nhds_iff.mpr ⟨ε, hε, fun y hy ↦ hw y (hb (mem_ball.mp hy) w le_rfl)⟩

/-- At a site with no reachable rim, the finite certificate sets form a neighborhood basis. -/
theorem certificate_iff_mem_nhds (hr : necklaceRadius 5 ≤ r) (hD : D ⊆ closedUnion r)
    (hx : ∀ N, OffRims 5 r N x) : Certificate 5 r S x ↔ S ∈ 𝓝 x :=
  ⟨Certificate.mem_nhds hx, certificate_of_mem_nhds hr hD⟩

/-- At the first critical radius an infinite orbit suffices for pointwise localization,
even with competitors from the entire plane. -/
theorem certificate_critical_of_mem_nhds
    (hi : (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite)
    (h : S ∈ 𝓝 x) : Certificate n (criticalRadius n) S x := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨w, -, hw, hs⟩ := exists_returning_word_subset_ball hi hε
  refine ⟨schedule [w], apply_schedule _ _ _, fun y hy ↦ ?_⟩
  have he := bits_of_schedule hy (by simp : w ∈ [w])
  exact hb (hs _ ((wordValid_iff_of_bits_eq he he).mp hw))

/-- The topology at a critical infinite seed with no reachable rim, for any order. -/
theorem certificate_critical_iff_mem_nhds
    (hi : (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite)
    (hx : ∀ N, OffRims n (criticalRadius n) N x) :
    Certificate n (criticalRadius n) S x ↔ S ∈ 𝓝 x :=
  ⟨Certificate.mem_nhds hx, certificate_critical_of_mem_nhds hi⟩

/-- Relative openness exactly characterizes pointwise finite positive certification. -/
theorem certificates_iff_isOpen (hr : necklaceRadius 5 ≤ r) (hD : D ⊆ closedUnion r)
    (hreg : ∀ x : D, ∀ N, OffRims 5 r N x) :
    (∀ x ∈ S, Certificate 5 r S x) ↔ IsOpen S := by
  rw [isOpen_iff_mem_nhds]
  exact forall_congr' fun x ↦ forall_congr' fun _ ↦ certificate_iff_mem_nhds hr hD (hreg x)

end TDCSG.Scan

namespace TDCSG.Five.EdgeTranscript

open Cyc Scan

variable {r : ℝ} {x y : ℂ} {N : ℕ}

private theorem unit_offset (hx : x ∈ orbit 5 5 r r 0) (l : Letter) :
    ∃ u b : ℂ, IsIntegral ℤ u ∧ ‖u‖ = 1 ∧ IsIntegral ℤ b ∧ x - l.center = u + 2 * b := by
  obtain ⟨i, a, ha, rfl⟩ := exists_affine_of_mem_orbit_zero hx
  have hz : IsIntegral ℤ zeta :=
    IsIntegral.of_pow (n := 5) (by decide) (zeta_pow_five ▸ isIntegral_one)
  have hi : IsIntegral ℤ a := by
    apply (show Algebra.adjoin ℤ ({zeta} : Set ℂ) ≤ integralClosure ℤ ℂ from
      Algebra.adjoin_le ?_) ha
    rintro _ rfl
    exact hz
  have he : IsIntegral ℤ (embed pointE) := by
    rw [show embed pointE = zeta - zeta ^ 2 by simp [pointE, embed, sub_eq_add_neg]]
    exact hz.sub (hz.pow 2)
  have hc : ∃ c : ℂ, IsIntegral ℤ c ∧ l.center = -1 - 2 * c := by
    have h : l.center = -1 ∨ l.center = 1 := by
      cases l <;> simp [Letter.center, leftCenter, rightCenter]
    rcases h with h | h
    · exact ⟨0, isIntegral_zero, by rw [h]; ring⟩
    · exact ⟨-1, isIntegral_one.neg, by rw [h]; ring⟩
  obtain ⟨c, hc, hl⟩ := hc
  exact ⟨zeta ^ i.val, embed pointE * a + c, hz.pow _, by simp [norm_pow, norm_zeta],
    (he.mul hi).add hc, by rw [hl]; ring⟩

/-- Every squared distance from a zero-orbit site to a disk center lies in
`1 + 2 · integralClosure ℤ ℂ`, at every radius. -/
theorem dist_sq_eq_one_add_two_mul (hx : x ∈ orbit 5 5 r r 0) (l : Letter) :
    ∃ b : ℂ, IsIntegral ℤ b ∧ (dist x l.center : ℂ) ^ 2 = 1 + 2 * b := by
  obtain ⟨u, b, hu, hn, hb, he⟩ := unit_offset hx l
  have hc {z : ℂ} (hz : IsIntegral ℤ z) : IsIntegral ℤ (conj z) :=
    hz.map (Complex.conjAe.restrictScalars ℤ)
  have h₂ : IsIntegral ℤ (2 : ℂ) := by simpa using (isIntegral_intCast (B := ℂ) 2)
  have hunit : u * conj u = 1 := by rw [Complex.mul_conj', hn]; norm_num
  refine ⟨b * conj (u + 2 * b) + u * conj b,
    (hb.mul (hc (hu.add (h₂.mul hb)))).add (hu.mul (hc hb)), ?_⟩
  rw [dist_eq_norm, ← Complex.mul_conj', he, map_add, map_mul, map_ofNat]
  linear_combination hunit

/-- A necessary integrality test for any word to reach a rim from the zero orbit. -/
theorem offRims_of_not_isIntegral_half (hr : ¬ IsIntegral ℤ (((r : ℂ) ^ 2 - 1) / 2))
    (hx : x ∈ orbit 5 5 r r 0) : OffRims 5 r N x := by
  intro w _ l he
  obtain ⟨b, hb, h⟩ := dist_sq_eq_one_add_two_mul (applyWord_mem_orbit w hx) l
  apply hr
  rwa [← he, h, show (1 + 2 * b - 1) / 2 = b by ring]

private theorem not_isIntegral_half : ¬ IsIntegral ℤ ((1 : ℂ) / 2) := by
  rw [show (1 : ℂ) / 2 = ((1 / 2 : ℚ) : ℂ) by norm_num, isIntegral_ratCast_iff]
  intro h
  obtain ⟨n, hn⟩ := UniqueFactorizationMonoid.integer_of_integral h
  have hd : ((1 / 2 : ℚ)).den = 1 := hn ▸ Rat.den_intCast n
  norm_num at hd

local notation "R" => criticalRadius 5

/-- At the critical radius, integrality of `φ/2` would imply integrality of `1/2`. -/
theorem offRims_critical (hx : x ∈ orbit 5 5 R R 0) : OffRims 5 R N x := by
  apply offRims_of_not_isIntegral_half _ hx
  intro hi
  have hs : (R : ℂ) ^ 2 = 3 + (φ : ℂ) := by
    rw [← Complex.ofReal_pow, criticalRadius_five, Real.sq_sqrt (by
      linarith [Real.one_lt_goldenRatio])]
    norm_num
  have h : IsIntegral ℤ ((φ : ℂ) / 2) := by
    rw [hs] at hi
    convert hi.sub isIntegral_one using 1
    ring
  have hp : (φ : ℂ) ^ 2 = (φ : ℂ) + 1 := by
    rw [← Complex.ofReal_pow, Real.goldenRatio_sq, Complex.ofReal_add, Complex.ofReal_one]
  apply not_isIntegral_half
  convert h.mul ((h.add h).sub isIntegral_one) using 1
  linear_combination -hp / 2

/-- The critical zero orbit already has its relative topology detected by transcripts. -/
theorem certificates_critical_iff_isOpen {D : Set ℂ} (hD : D ⊆ orbit 5 5 R R 0) {S : Set D} :
    (∀ x ∈ S, Certificate 5 R S x) ↔ IsOpen S := by
  rw [isOpen_iff_mem_nhds]
  refine forall_congr' fun x ↦ forall_congr' fun _ ↦
    certificate_critical_iff_mem_nhds ?_ (fun _ ↦ offRims_critical (hD x.property))
  rw [orbit_eq_of_mem (hD x.property)]
  exact infinite_orbit_zero_five criticalRadius_five.ge

/-- At four the necessary algebraic integer would be `15/2`. -/
theorem offRims_four (hx : x ∈ orbit 5 5 4 4 0) : OffRims 5 4 N x := by
  apply offRims_of_not_isIntegral_half _ hx
  intro h
  apply not_isIntegral_half
  convert h.sub (isIntegral_intCast (B := ℂ) 7) using 1
  norm_num

theorem necklaceRadius_five_lt_four : necklaceRadius 5 < 4 := by
  rw [necklaceRadius_five]
  have h : √(4 - √5) < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)])
  linarith

theorem orbit_zero_four_subset : orbit 5 5 4 4 0 ⊆ closedUnion 4 := by
  rintro _ ⟨g, hg, rfl⟩
  exact apply_mem_diskUnion hg (.inl (by
    norm_num [leftDisk, mem_closedBall, dist_eq_norm, leftCenter]))

/-- The relative topology on any portion of the zero orbit at four is recovered
by the finite returning membership tests. -/
theorem certificates_four_iff_isOpen {D : Set ℂ} (hD : D ⊆ orbit 5 5 4 4 0) {S : Set D} :
    (∀ x ∈ S, Certificate 5 4 S x) ↔ IsOpen S :=
  certificates_iff_isOpen necklaceRadius_five_lt_four.le (hD.trans orbit_zero_four_subset)
    fun x _ ↦ offRims_four (hD x.property)

variable {S : Set ℂ}

/-- Even with fixed displacement, a halting decision at four survives all sufficiently
small golden shifts, with both endpoints outside the locally finite target. -/
theorem Halts.eventually_off_target_four {f : Rule} {out : Bool}
    (hrun : Halts 4 f x y [] out) (hS : ∀ L : ℝ, (S ∩ closedBall 0 L).Finite)
    (hx : x ∈ Central 4) (hy : y ∈ Central 4) :
    ∀ᶠ j : ℕ in atTop,
      let h := chordScale j
      x + h ∈ Central 4 \ S ∧ y + h ∈ Central 4 \ S ∧ Halts 4 f (x + h) (y + h) [] out := by
  obtain ⟨N, hN⟩ := hrun.exists_depth
  filter_upwards [eventually_collision (N := N) hS hx hy
    (offRims_four hx.1) (offRims_four hy.1)] with j hj
  exact ⟨hj.1, hj.2.1, hN _ _ hj.2.2.1 hj.2.2.2⟩

/-- At four no finite membership record on the central zero orbit can certify
membership in a locally finite set of sites. -/
theorem no_certificate_four (hS : ∀ L : ℝ, (S ∩ closedBall 0 L).Finite) (z : Central 4) :
    ¬ Certificate 5 4 {y : Central 4 | y.val ∈ S} z := by
  rintro ⟨w, -, hw⟩
  obtain ⟨k, hk⟩ := (eventually_collision (N := w.length) hS z.property z.property
    (offRims_four z.property.1) (offRims_four z.property.1)).exists
  exact hk.1.2 (hw ⟨_, hk.1.1⟩ (hk.2.2.1 w le_rfl))

end TDCSG.Five.EdgeTranscript

end

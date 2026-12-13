/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.LargeOverlap
import TDCSG.CriticalRadius.RadiusLens
import TDCSG.CriticalRadius.StrictOrbit
import TDCSG.SmallRadii
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A strict lower bound for the first infinite orbit

At the secant of half the larger turn, a nonidentity power of that turn can take a
point of the overlap back to the overlap only at the two corners. Starting from the
overlap, this leaves only finitely many possible cycles of the other generator.
Attainment of the first infinite radius makes the lower bound strict.
-/

public section

open Complex Metric Set
open scoped Real

namespace TDCSG.Supercritical

variable {m n k : ℕ} {r : ℝ} {c d p q : ℂ}

private theorem return_or_corner (hm : 5 ≤ m) (hr : r ≤ (Real.cos (π / m))⁻¹)
    (hcd : dist d c = 2) (hp : p ∈ closedBall c r) (hp' : p ∈ closedBall d r)
    (hq : q ∈ rotOrbit m c p) (hq' : q ∈ closedBall d r) :
    q = p ∨ q ∈ sphere c r ∩ sphere d r := by
  obtain ⟨i, rfl⟩ := hq
  simp only [iterate_rotation] at hq' ⊢
  let u := exp (-(2 * π * I / m)) ^ i
  by_cases he : u = 1
  · left
    change c + u * (p - c) = p
    rw [he, one_mul]
    abel
  have hu : u ^ m = 1 := by
    unfold u
    rw [← pow_mul, Nat.mul_comm, pow_mul, exp_rotationAngle_pow_self (by omega), one_pow]
  obtain ⟨hc, _, hd⟩ := CriticalRadius.dist_eq_of_lens_return hm hr hcd hu he hp hp' hq'
  refine .inr ⟨mem_sphere.mpr ?_, mem_sphere.mpr hd⟩
  rw [← iterate_rotation]
  exact (dist_of_mem_rotOrbit (n := m) (z := p) ⟨i, rfl⟩).trans hc

/-- Start a cycle of the second generator at the seed and at each corner. Attach one
cycle of the first generator at every point of these cycles lying in the overlap. -/
private theorem finite_cover (hm : 5 ≤ m) (hr : r ≤ (Real.cos (π / m))⁻¹)
    (hcd : dist d c = 2) (hf : (sphere c r ∩ sphere d r).Finite)
    (hp : p ∈ closedBall d r) (n : ℕ) :
    ∃ S : Set ℂ, S.Finite ∧ p ∈ S ∧ diskPerm m c r ∈ preserving S ∧
      diskPerm n d r ∈ preserving S := by
  let T := insert p (sphere c r ∩ sphere d r)
  let B := ⋃ y ∈ T, rotOrbit n d y
  let A := ⋃ y ∈ B ∩ closedBall c r, rotOrbit m c y
  have ht : T.Finite := hf.insert p
  have hb : B.Finite := ht.biUnion (fun _ _ ↦ finite_rotOrbit _ _ _)
  have ha : A.Finite := (hb.inter_of_left _).biUnion (fun _ _ ↦ finite_rotOrbit _ _ _)
  have hs := hb.union ha
  have htb : T ⊆ B := fun y hy ↦ mem_iUnion₂.mpr ⟨y, hy, mem_rotOrbit_self _ _ _⟩
  have hbd : B ⊆ closedBall d r := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp hy
    rw [mem_closedBall, dist_of_mem_rotOrbit hyz]
    rcases hz with rfl | hz
    · exact hp
    · exact (mem_sphere.mp hz.2).le
  refine ⟨B ∪ A, hs, .inl (htb (mem_insert _ _)), ?_, ?_⟩
  · apply diskPerm_mem_preserving_of_finite hs
    intro y hy hyc
    have hya : y ∈ A := hy.elim
      (fun hyb ↦ mem_iUnion₂.mpr ⟨y, ⟨hyb, hyc⟩, mem_rotOrbit_self _ _ _⟩) id
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp hya
    exact .inr (mem_iUnion₂.mpr ⟨z, hz, rotation_mem_rotOrbit hyz⟩)
  · apply diskPerm_mem_preserving_of_finite hs
    intro y hy hyd
    have hyb : y ∈ B := by
      rcases hy with hy | hy
      · exact hy
      obtain ⟨z, ⟨hz, hzc⟩, hyz⟩ := mem_iUnion₂.mp hy
      rcases return_or_corner hm hr hcd hzc (hbd hz) hyz hyd with rfl | h
      · exact hz
      · exact htb (.inr h)
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp hyb
    exact .inl (mem_iUnion₂.mpr ⟨z, hz, rotation_mem_rotOrbit hyz⟩)

/-- All closed-disk orbits are finite up to and including the secant of the larger
half-step. This only needs the smaller order to be at least five. -/
theorem finite_orbit_of_le_secant (hmn : 5 ≤ min m n)
    (hr : r ≤ (Real.cos (π / (min m n : ℕ)))⁻¹) (p : ℂ) :
    (orbit m n r r p).Finite := by
  by_contra hi
  obtain ⟨q, hq, hl, hb⟩ := (infinite_inter_overlap hi).nonempty
  rw [← CriticalRadius.orbit_eq_of_mem hq] at hi
  have hd : dist rightCenter leftCenter = 2 := by
    norm_num [dist_eq_norm, rightCenter, leftCenter, ← two_mul]
  rcases le_total m n with h | h
  · rw [min_eq_left h] at hmn hr
    obtain ⟨S, hf, hq', hA, hB⟩ := finite_cover hmn hr hd (finite_corners r) hb n
    exact hi (hf.subset (orbit_subset hq' hA hB))
  · rw [min_eq_right h] at hmn hr
    obtain ⟨S, hf, hq', hB, hA⟩ := finite_cover hmn hr ((dist_comm _ _).trans hd)
      (by rw [inter_comm]; exact finite_corners r) hl m
    exact hi (hf.subset (orbit_subset hq' hA hB))

/-- For admissible orders at least five the first infinite radius strictly exceeds
the secant bound, since the first radius is attained. -/
theorem secant_lt_firstRadius (h : Admissible m n) (hk : 5 ≤ min m n) :
    (Real.cos (π / (min m n : ℕ)))⁻¹ < firstRadius m n := by
  obtain ⟨p, _, hp⟩ := hasInfinite_firstRadius h
  exact lt_of_not_ge fun hr ↦ hp (finite_orbit_of_le_secant hk hr p)

/-- An explicit inverse-square lower bound for the secant of half a step. -/
theorem quadratic_le_secant (hk : 5 ≤ k) :
    1 + 2 / (k : ℝ) ^ 2 ≤ (Real.cos (π / k))⁻¹ := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 0 < (k : ℝ) := by linarith
  have hc : 0 < Real.cos (π / k) := by
    linarith [CriticalRadius.three_quarters_le_cos_pi_div hk]
  have ha : |π / k| ≤ π := by
    rw [abs_of_pos (by positivity : 0 < π / k)]
    exact div_le_self Real.pi_pos.le (by linarith)
  have hb := Real.cos_le_one_sub_mul_cos_sq ha
  rw [show 2 / π ^ 2 * (π / k) ^ 2 = 2 / (k : ℝ) ^ 2 by field_simp] at hb
  rw [← one_div, le_div_iff₀ hc]
  nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1 + 2 / (k : ℝ) ^ 2),
    sq_nonneg (2 / (k : ℝ) ^ 2)]

/-- A uniform strict inverse-square lower bound, valid for mixed orders. -/
theorem quadratic_lt_firstRadius (hm : 7 ≤ m) (hn : 7 ≤ n) :
    1 + 2 / (min m n : ℕ) ^ 2 < firstRadius m n :=
  (quadratic_le_secant (by omega)).trans_lt
    (secant_lt_firstRadius (admissible_of_seven_le hm hn) (by omega))

end TDCSG.Supercritical

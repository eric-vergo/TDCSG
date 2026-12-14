/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.OverlapMono
import TDCSG.CriticalRadius.QuarticCosets
import TDCSG.CriticalRadius.StrictOrbit

/-!
# Escape by increasing a height in two disk charts

The point with coordinate `y` in the chart at `c = ±1` is `c * (1 - y)`.
Rotating by `u⁻¹` about `c`, then by `u` about `-c`, changes the coordinate to
`2 * u - y` in the opposite chart. A finite orbit gives a finite invariant
set in these coordinates, on which every real height attains a maximum.
-/

public section

open Set Metric Equiv TDCSG.CriticalRadius

namespace TDCSG.Supercritical.Height

variable {n : ℕ} {p c y u : ℂ} {r : ℝ}

private theorem turn (hn : n ≠ 0) (hc : c = -1 ∨ c = 1) (hu : u ^ n = 1)
    (hy : y ∈ orbit n n r r p) (hd : ‖y - c‖ ≤ r) :
    c + u * (y - c) ∈ orbit n n r r p := by
  let : NeZero n := ⟨hn⟩
  obtain ⟨j, _, rfl⟩ := (isPrimitiveRoot_factor hn).eq_pow_of_pow_eq_one hu
  obtain ⟨g, hg, rfl⟩ := hy
  have hm : g p ∈ closedBall c r := mem_closedBall.mpr (by rwa [dist_eq_norm])
  refine ⟨diskPerm n c r ^ j * g,
    mul_mem (pow_mem (diskPerm_mem_GG_of_mem_centers hc) j) hg, ?_⟩
  rw [Perm.mul_apply, Perm.coe_pow, show ⇑(diskPerm n c r) = diskRotation n c r from rfl,
    iterate_diskRotation_of_mem hm, iterate_rotation]
  rfl

/-- Both disk tests in a chart switch depend only on the input and output norms. -/
theorem switch (hn : n ≠ 0) (hc : c = -1 ∨ c = 1) (hu : u ^ n = 1)
    (hy : c * (1 - y) ∈ orbit n n r r p) (hd : ‖y‖ ≤ r) (hd' : ‖2 * u - y‖ ≤ r) :
    -c * (1 - (2 * u - y)) ∈ orbit n n r r p := by
  have hc' : ‖c‖ = 1 := by rcases hc with rfl | rfl <;> simp
  have hu' := Complex.norm_eq_one_of_pow_eq_one hu hn
  have hu₀ := norm_ne_zero_iff.mp (hu'.trans_ne one_ne_zero)
  have h₁ := turn hn hc (show (u⁻¹) ^ n = 1 by rw [inv_pow, hu, inv_one]) hy (by
    rwa [show c * (1 - y) - c = -(c * y) by ring, norm_neg, norm_mul, hc', one_mul])
  have he : u * (c + u⁻¹ * (c * (1 - y) - c) - -c) = c * (2 * u - y) := by
    field_simp
    ring
  have h₂ := turn hn (c := -c) (by rcases hc with rfl | rfl <;> simp) hu h₁ (by
    rw [← one_mul ‖_‖, ← hu', ← norm_mul, he, norm_mul, hc', one_mul]
    exact hd')
  rwa [he, show -c + c * (2 * u - y) = -c * (1 - (2 * u - y)) by ring] at h₂

/-- A height that can always be increased on an invariant annulus excludes
every finite orbit from the closed overlap at radius `1.98`. -/
theorem overlap_le (hn : 7 ≤ n) (F : ℂ →+ ℝ)
    (escape : ∀ (S : Set ℂ), (∀ y ∈ S, ∀ u : ℂ, u ^ n = 1 →
      0.05 ≤ ‖2 * u - y‖ → ‖2 * u - y‖ ≤ 1.98 → 2 * u - y ∈ S) →
      ∀ y ∈ S, 0.05 ≤ ‖y‖ → ‖y‖ ≤ 1.98 → ∃ z ∈ S, |F y| < |F z|) :
    overlapSuperRadius n n ≤ 1.98 := by
  apply (allInfinite_overlap_iff (admissible_of_seven_le hn hn)).mp
  refine ⟨⟨0, by norm_num [overlap, leftDisk, rightDisk, leftCenter, rightCenter]⟩,
    fun p hp hfin ↦ ?_⟩
  let O := orbit n n 1.98 1.98 p
  let S := {y : ℂ | 0.05 ≤ ‖y‖ ∧ ‖y‖ ≤ 1.98 ∧
    ∃ c : ℂ, (c = -1 ∨ c = 1) ∧ c * (1 - y) ∈ O}
  have hS : S.Finite := by
    apply ((hfin.image fun x ↦ 1 + x).union (hfin.image fun x ↦ 1 - x)).subset
    rintro y ⟨-, -, c, rfl | rfl, hy⟩
    · exact Or.inl ⟨_, hy, by ring⟩
    · exact Or.inr ⟨_, hy, by ring⟩
  have hp' : p ∈ O := ⟨1, one_mem _, rfl⟩
  have hne : S.Nonempty := by
    have hL : ‖1 + p‖ ≤ 1.98 := by
      simpa [dist_eq_norm, leftCenter, add_comm] using mem_closedBall.mp hp.1
    have hR : ‖1 - p‖ ≤ 1.98 := by
      rw [norm_sub_rev]
      simpa [dist_eq_norm, rightCenter] using mem_closedBall.mp hp.2
    by_cases h : 0.05 ≤ ‖1 + p‖
    · exact ⟨1 + p, h, hL, -1, Or.inl rfl, by simpa using hp'⟩
    have ht := norm_add_le (1 + p) (1 - p)
    rw [show 1 + p + (1 - p) = 2 by ring, Complex.norm_two] at ht
    exact ⟨1 - p, by linarith, hR, 1, Or.inr rfl, by simpa using hp'⟩
  obtain ⟨y, hy, hmax⟩ := Set.exists_max_image S (fun y ↦ |F y|) hS hne
  obtain ⟨z, hz, hz'⟩ := escape S (by
    rintro x ⟨-, hx, c, hc, hxc⟩ u hu hl hh
    exact ⟨hl, hh, -c, by rcases hc with rfl | rfl <;> simp,
      switch (by omega) hc hu hxc hx hh⟩) y hy hy.1 hy.2.1
  exact hz'.not_ge (hmax z hz)

end TDCSG.Supercritical.Height

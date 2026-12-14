/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.OrbitDimensionStrict
import Mathlib.Algebra.AlgebraicCard

/-!
# Hausdorff measure of critical seeds

Every infinite closed orbit has quantitatively many boundary-free seeds
in its closure, already inside the open overlap. At the first radius
these seeds attain the minimum. If the square of the universal overlap
radius is outside the rotation field, the same estimate holds for a set
of local maxima. Both conclusions allow arbitrary extra circle exclusions.
-/

@[expose] public section

open MeasureTheory Metric Set TDCSG.Supercritical
open TDCSG.CriticalRadius.ProjectionHeight TDCSG.CriticalRadius.FixedLens
open scoped Topology

namespace TDCSG.CriticalRadius.OrbitDimension

variable {m n : ℕ} {p : ℂ} {r : ℝ} {V : Set ℂ} {ι : Type*} [Countable ι]

/-- Seeds strictly inside both disks at which every potential algebraic disk
test avoids equality and both orbits agree and are infinite. -/
def good (m n : ℕ) (r : ℝ) : Set ℂ :=
  {p | entry p < r ∧ Regular r p ∧ Disjoint (orbit m n r r p) (diskBoundary r) ∧
    openOrbit m n r r p = orbit m n r r p ∧ (openOrbit m n r r p).Infinite}

/-- Boundary-free, strictly infinite local maxima at the overlap threshold. -/
noncomputable def maxima (m n : ℕ) : Set ℂ :=
  good m n (overlapSuperRadius m n) ∩
    {p | value m n p = overlapSuperRadius m n ∧ IsLocalMax (value m n) p}

theorem Exhausted.good (h : Exhausted m n r r p V) (hN : m.lcm n ≠ 0) (hv : V.Infinite)
    (c : ι → ℂ) (t : ι → ℝ) :
    ENNReal.ofReal (1 / (2 * (m.lcm n : ℝ))) ≤ μH[exponent (m.lcm n)]
      ((closure V ∩ good m n r) \ ⋃ i, sphere (c i) (t i)) := by
  let A := {a : ℂ | IsAlgebraic ℚ a}
  let : Countable A := (Algebraic.countable ℚ ℂ).to_subtype
  let C := Sum.elim c (fun a : A ↦ a.val)
  let T := Sum.elim t (fun _ : A ↦ r)
  refine (h.hausdorff hN hv C T).trans (measure_mono ?_)
  rintro z ⟨⟨hz, hl, hr⟩, he⟩
  have hreg : Regular r z := fun a ha ha' ↦
    he (mem_iUnion.mpr ⟨.inr ⟨a, ha⟩, mem_sphere.mpr ha'⟩)
  have hi := infinite_orbit_of_mem_closure (hv.mono h.subset) (closure_mono h.subset hz)
  refine ⟨⟨hz, max_lt (mem_ball.mp hl) (mem_ball.mp hr), hreg, hreg.disjoint hN,
    hreg.orbit_eq hN, (hreg.orbit_eq hN).symm ▸ hi⟩, ?_⟩
  intro h
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  exact he (mem_iUnion.mpr ⟨.inl i, hi⟩)

/-- The bound at the attained first radius needs no arithmetic hypothesis
on the radius itself. All these seeds minimize the mixed seed threshold. -/
theorem first (h : Admissible m n) (c : ι → ℂ) (t : ι → ℝ) :
    ENNReal.ofReal (1 / (2 * (m.lcm n : ℝ))) ≤ μH[exponent (m.lcm n)]
      ((good m n (firstRadius m n) ∩ {q | value m n q = firstRadius m n}) \
        ⋃ i, sphere (c i) (t i)) := by
  have hN : m.lcm n ≠ 0 := by have := three_le_lcm h; omega
  obtain ⟨p, -, hp⟩ := hasInfinite_firstRadius h
  refine ((exhausted_orbit m n _ _ p).good hN hp c t).trans (measure_mono ?_)
  rintro z ⟨⟨hz, hg⟩, he⟩
  exact ⟨⟨hg, ((infinite_iff h).mp
    (infinite_orbit_of_mem_closure hp hz)).antisymm (firstRadius_le_value h z)⟩, he⟩

private theorem interior (h : Admissible m n) (hp : entry p < overlapSuperRadius m n) :
    ∀ᶠ q in 𝓝 p, (orbit m n (overlapSuperRadius m n) (overlapSuperRadius m n) q).Infinite := by
  filter_upwards [(isOpen_lt continuous_entry continuous_const).eventually_mem hp] with q hq
  exact ((allInfinite_overlap_iff h).mpr le_rfl).2 q (entry_le_iff.mp (le_of_lt hq))

/-- A maximum at an interior seed. The lower bound is local to the closure of
its own strict orbit and is independent of the distance to the rims. -/
theorem maximum_at (h : Admissible m n)
    (ht : (overlapSuperRadius m n : ℂ) ^ 2 ∉ cyclotomicField (m.lcm n))
    (hp : entry p < overlapSuperRadius m n) (he : value m n p = overlapSuperRadius m n)
    (c : ι → ℂ) (t : ι → ℝ) :
    let U := overlapSuperRadius m n
    ENNReal.ofReal (1 / (2 * (m.lcm n : ℝ))) ≤ μH[exponent (m.lcm n)]
      ((closure (openOrbit m n U U p) ∩ maxima m n) \ ⋃ i, sphere (c i) (t i)) := by
  intro U
  have hN : m.lcm n ≠ 0 := by have := three_le_lcm h; omega
  have hi : (openOrbit m n U U p).Infinite :=
    fun hf ↦ ht (sq_mem_of_finite hN hf (interior h hp))
  refine ((exhausted_openOrbit m n U U p).good hN hi c t).trans (measure_mono ?_)
  rintro z ⟨⟨hz, hg⟩, hne⟩
  have hze := value_eq h he hz
  refine ⟨⟨hz, hg, hze, ?_⟩, hne⟩
  change ∀ᶠ q in 𝓝 z, value m n q ≤ value m n z
  exact (interior h hg.1).mono fun q hq ↦ ((infinite_iff h).mp hq).trans_eq hze.symm

/-- If the square of the universal overlap threshold is outside the rotation
field, the strictly infinite local maxima have positive Hausdorff measure. -/
theorem maximum (h : Admissible m n)
    (ht : (overlapSuperRadius m n : ℂ) ^ 2 ∉ cyclotomicField (m.lcm n))
    (c : ι → ℂ) (t : ι → ℝ) :
    ENNReal.ofReal (1 / (2 * (m.lcm n : ℝ))) ≤ μH[exponent (m.lcm n)]
      (maxima m n \ ⋃ i, sphere (c i) (t i)) := by
  have hlt := (radius_le h).lt_of_ne (fun he ↦ ht (he ▸ radius_sq_mem h))
  obtain ⟨p, hp, he⟩ := (closure_extrema h).2.1
  have hs := closure_minimal (subset_lens h) (isCompact_overlap _).isClosed
  exact (maximum_at h ht ((entry_le_iff.mpr (hs hp)).trans_lt hlt) he c t).trans
    (measure_mono (sdiff_subset_sdiff inter_subset_right Subset.rfl))

/-- In particular this holds under the transcendence hypothesis, with no
extra assumption on the fixed lens. -/
theorem maximum_of_transcendental (h : Admissible m n)
    (ht : ¬ IsAlgebraic ℚ (overlapSuperRadius m n)) (c : ι → ℂ) (t : ι → ℝ) :
    ENNReal.ofReal (1 / (2 * (m.lcm n : ℝ))) ≤ μH[exponent (m.lcm n)]
      (maxima m n \ ⋃ i, sphere (c i) (t i)) := by
  apply maximum h _ c t
  intro hm
  apply ht
  apply (isAlgebraic_algebraMap_iff (R := ℚ) Complex.ofReal_injective).mp
  exact IsAlgebraic.of_pow (n := 2) (by decide) (isAlgebraic_of_mem_cyclotomicField hm)

/-- A test for membership of the square in the rotation field. -/
theorem sq_mem_of_small_maxima (h : Admissible m n) (c : ι → ℂ) (t : ι → ℝ)
    (hs : μH[exponent (m.lcm n)] (maxima m n \ ⋃ i, sphere (c i) (t i)) <
      ENNReal.ofReal (1 / (2 * (m.lcm n : ℝ)))) :
    (overlapSuperRadius m n : ℂ) ^ 2 ∈ cyclotomicField (m.lcm n) :=
  by_contra fun ht ↦ hs.not_ge (maximum h ht c t)

end TDCSG.CriticalRadius.OrbitDimension

end

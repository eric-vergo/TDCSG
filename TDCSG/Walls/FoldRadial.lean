/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.FoldCodeGeometry
public import TDCSG.Physics.PrimeModes
import all TDCSG.Physics.CloudGlobal

/-!
# Radial representatives for distinct fivefold disk orbits

The radius `(5b + c + 1) / 50` places two five-symbol registers on one ray of
the left disk. The lattice congruence distinguishes every pair even after
 passing to the full disk orbit.

Targets:

* `exists_phase_label_of_mem_orbit`: orbit membership implies
  `q + 1 = ζ ^ d * (p + 1) + 2 * proj h` for some `d : Fin 5` and integer label `h`.
* `folded_mem_orbit_iff`: `folded t ∈ orbit 5 5 r r (folded s)` iff `t = s`.
* `point_counts`: the bulk support has 125 points and the folded support has 25 points.
* `point_valid` and `fold_point`: each bulk point is realized by its weight-two address,
  and its chart folds to `-1 + (5b + c + 1) / 50`.
* `orbitEquiv`: the pair register is equivalent to the subtype of actual orbits it meets.
* `closure_orbitLabel` and `exists_close_of_necklaceRadius_le`: at the necklace radius
  and above these orbits have the same closure, with points arbitrarily close across labels.
-/

@[expose] public section

open Metric TDCSG.CriticalRadius TDCSG.Five.Label TDCSG.Supercritical

namespace TDCSG.Five.FoldCode.Radial

/-- The numerator of the radial coordinate for a pair of symbols. -/
def radiusIndex (s : Pair) : ℕ := 5 * s.1.val + s.2.val + 1

theorem radiusIndex_bounds (s : Pair) : 1 ≤ radiusIndex s ∧ radiusIndex s ≤ 25 := by
  have hb := s.1.isLt
  have hc := s.2.isLt
  unfold radiusIndex
  omega

theorem radiusIndex_injective : Function.Injective radiusIndex := by
  rintro ⟨b,c⟩ ⟨d,e⟩ h
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  have he := e.isLt
  change 5 * b.val + c.val + 1 = 5 * d.val + e.val + 1 at h
  exact Prod.ext (Fin.ext (show b.val = d.val by omega))
    (Fin.ext (show c.val = e.val by omega))

noncomputable section

/-- Both surviving symbols are stored in a single positive radius. -/
def radius (s : Pair) : ℝ := (radiusIndex s : ℝ) / 50

def point (t : Triple) : ℂ := 2 * proj (addressLabel t.1) + (radius t.2 : ℂ)

def folded (s : Pair) : ℂ := -1 + (radius s : ℂ)

theorem radius_bounds (s : Pair) : 0 < radius s ∧ radius s ≤ 1 / 2 := by
  have hlo : (1 : ℝ) ≤ radiusIndex s := by exact_mod_cast (radiusIndex_bounds s).1
  have hhi : (radiusIndex s : ℝ) ≤ 25 := by exact_mod_cast (radiusIndex_bounds s).2
  unfold radius
  constructor <;> linarith

@[simp] theorem norm_radius (s : Pair) : ‖(radius s : ℂ)‖ = radius s := by
  simp [abs_of_pos (radius_bounds s).1]

theorem point_valid (k : ℕ) {r : ℝ} (hr : 1 / 2 ≤ r) (t : Triple) :
    FoldValid k r (addressLabel t.1) (point t) := by
  refine ⟨(FoldCode.point_valid k hr t).1, (FoldCode.point_valid k hr t).2.1, ?_⟩
  rw [point, add_sub_cancel_left, norm_radius]
  exact (radius_bounds _).2.trans hr

theorem fold_point (t : Triple) : foldChart (addressLabel t.1) (point t) = folded t.2 := by
  rw [foldChart, point, add_sub_cancel_left, weight_addressLabel, folded]
  push_cast
  ring

theorem unfold_folded (a : Symbol) (s : Pair) :
    unfoldChart (addressLabel a) (folded s) = point (a, s) := by
  rw [← fold_point (a, s), unfoldChart_foldChart]

theorem folded_mem {r : ℝ} (hr : 1 / 2 ≤ r) (s : Pair) : folded s ∈ leftDisk r := by
  rw [leftDisk, mem_closedBall, dist_eq_norm, folded, leftCenter, add_sub_cancel_left, norm_radius]
  exact (radius_bounds _).2.trans hr

theorem radius_injective : Function.Injective radius := by
  intro s t h
  apply radiusIndex_injective
  unfold radius at h
  exact_mod_cast (show (radiusIndex s : ℝ) = radiusIndex t by linarith)

theorem folded_injective : Function.Injective folded :=
  fun _ _ h ↦ radius_injective (Complex.ofReal_injective (add_left_cancel h))

theorem point_injective : Function.Injective point := by
  rintro ⟨a, s⟩ ⟨b, t⟩ h
  by_cases hab : a = b
  · subst b
    exact Prod.ext rfl (folded_injective ((fold_point (a, s)).symm.trans
      ((congrArg (foldChart (addressLabel a)) h).trans (fold_point (a, t)))))
  simp only [point, proj_addressLabel] at h
  have he : 2 * (dir a - dir b) = (radius t : ℂ) - (radius s : ℂ) := by linear_combination h
  have hn := norm_sub_le (radius t : ℂ) (radius s : ℂ)
  rw [← he, norm_mul, Complex.norm_two, norm_radius, norm_radius] at hn
  linarith [dir_separation hab, (radius_bounds s).2, (radius_bounds t).2]

theorem point_counts : (Set.range point).ncard = 125 ∧ (Set.range folded).ncard = 25 := by
  rw [Set.ncard_range_of_injective point_injective, Set.ncard_range_of_injective folded_injective]
  simp [Nat.card_eq_fintype_card, Triple, Pair, Symbol]

/-- Any actual disk orbit satisfies an integral affine relation in the left-centred frame. -/
theorem exists_phase_label_of_mem_orbit {r : ℝ} {p q : ℂ} (hq : q ∈ orbit 5 5 r r p) :
    ∃ d : Fin 5, ∃ h : Label, q + 1 = zeta ^ d.val * (p + 1) + 2 * proj h := by
  obtain ⟨d, x, hx, h⟩ := global_bound hq
  obtain ⟨a, ⟨_, ha⟩, _⟩ := PrimeModes.unique_label ⟨x, hx⟩
  exact ⟨d, a, by rw [h, ha]; push_cast; ring⟩

private theorem eq_coord_of_proj_eq_zero {a : Label} (ha : proj a = 0) (i j : Fin 5) :
    a i = a j := by
  have hzero : proj (fun _ ↦ 1 : Label) = 0 := by
    simp only [proj_apply, Int.cast_one, one_mul, dir]
    rw [Fin.sum_univ_eq_sum_range, isPrimitiveRoot_zeta.geom_sum_eq_zero (by decide)]
  have h : (5 : ℤ) • a = weight a • (fun _ ↦ 1 : Label) := by
    apply eq_of_weight_proj
    · rw [map_zsmul, map_zsmul, weight_apply (fun _ ↦ 1 : Label)]
      simp [mul_comm]
    · rw [map_zsmul, map_zsmul, ha, hzero, smul_zero, smul_zero]
  have hi := congrFun h i
  have hj := congrFun h j
  change (5 : ℤ) • a i = weight a • (1 : ℤ) at hi
  change (5 : ℤ) • a j = weight a • (1 : ℤ) at hj
  simp only [Int.zsmul_eq_mul, mul_one] at hi hj
  omega

private theorem radial_affine_unique {m n : ℤ} (hm : 1 ≤ m) (hm' : m ≤ 25)
    (hn : 1 ≤ n) (hn' : n ≤ 25) {d : Fin 5} {h : Label}
    (he : (m : ℂ) / 50 = zeta ^ d.val * ((n : ℂ) / 50) + 2 * proj h) : d = 0 ∧ m = n := by
  let a := m • basis 0 - n • basis d - (100 : ℤ) • h
  have ha : proj a = 0 := by
    rw [show a = _ from rfl, map_sub, map_sub, map_zsmul, map_zsmul, map_zsmul,
      proj_basis, proj_basis, dir_zero, dir]
    simp only [zsmul_eq_mul, Int.cast_ofNat, mul_one]
    linear_combination 50 * he
  have hu : ∀ d : Fin 5, ∃ i : Fin 5, i ≠ 0 ∧ i ≠ d := by decide
  obtain ⟨i, hi, hi'⟩ := hu d
  have hcoord (j : Fin 5) : a j = m * basis 0 j - n * basis d j - 100 * h j := by
    change m • basis 0 j - n • basis d j - (100 : ℤ) • h j = _
    simp only [Int.zsmul_eq_mul]
  have h₀ := eq_coord_of_proj_eq_zero ha 0 i
  rw [hcoord, hcoord] at h₀
  by_cases hdz : d = 0
  · simp [basis_apply, hdz, hi] at h₀
    exact ⟨hdz, by omega⟩
  · simp [basis_apply, Ne.symm hdz, hi, hi'] at h₀
    omega

/-- The radial representatives lie in pairwise different actual disk orbits. -/
theorem folded_mem_orbit_iff (r : ℝ) (s t : Pair) :
    folded t ∈ orbit 5 5 r r (folded s) ↔ t = s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ mem_orbit_self ..⟩
  obtain ⟨d, a, he⟩ := exists_phase_label_of_mem_orbit h
  have hf (u : Pair) : folded u + 1 = (radius u : ℂ) := by unfold folded; ring
  rw [hf, hf] at he
  simp only [radius, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat] at he
  apply radiusIndex_injective
  have he' : ((radiusIndex t : ℤ) : ℂ) / 50 =
      zeta ^ d.val * (((radiusIndex s : ℤ) : ℂ) / 50) + 2 * proj a := by
    push_cast
    exact he
  exact_mod_cast (radial_affine_unique
    (show (1 : ℤ) ≤ radiusIndex t by exact_mod_cast (radiusIndex_bounds t).1)
    (show (radiusIndex t : ℤ) ≤ 25 by exact_mod_cast (radiusIndex_bounds t).2)
    (show (1 : ℤ) ≤ radiusIndex s by exact_mod_cast (radiusIndex_bounds s).1)
    (show (radiusIndex s : ℤ) ≤ 25 by exact_mod_cast (radiusIndex_bounds s).2)
    he').2

/-- The full actual orbit of a folded point under the disk permutations. -/
def orbitLabel (r : ℝ) (s : Pair) : Set ℂ := orbit 5 5 r r (folded s)

theorem orbitLabel_injective (r : ℝ) : Function.Injective (orbitLabel r) := by
  intro s t h
  apply (folded_mem_orbit_iff r t s).mp
  change folded s ∈ orbitLabel r t
  rw [← h]
  exact mem_orbit_self ..

/-- The finite register of actual orbits met by the code. -/
abbrev OrbitLabels (r : ℝ) := Set.range (orbitLabel r)

/-- A bijective relabelling of the retained register. -/
def orbitEquiv (r : ℝ) : Pair ≃ OrbitLabels r := Equiv.ofInjective _ (orbitLabel_injective r)

instance (r : ℝ) : Fintype (OrbitLabels r) := Fintype.ofEquiv Pair (orbitEquiv r)

theorem card_orbitLabels (r : ℝ) : Fintype.card (OrbitLabels r) = 25 := by
  rw [← Fintype.card_congr (orbitEquiv r)]
  simp [Pair, Symbol]

theorem closure_orbitLabel {r : ℝ} (hr : necklaceRadius 5 ≤ r) (s : Pair) :
    closure (orbitLabel r s) = closedUnion r := by
  have hs : folded s ∈ closedUnion r := Or.inl (folded_mem (by
    linarith [two_lt_necklaceRadius_five]) s)
  exact (denseOrbit_iff_closure_eq hs).mp ((allDense_five hr).2 _ hs)

/-- There is no positive distance separating two distinct retained orbit labels. -/
theorem exists_close_of_necklaceRadius_le {r : ℝ} (hr : necklaceRadius 5 ≤ r) (s t : Pair)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ orbitLabel r s, dist z (folded t) < ε := by
  have ht : folded t ∈ closure (orbitLabel r s) := by
    rw [closure_orbitLabel hr]
    exact Or.inl (folded_mem (by linarith [two_lt_necklaceRadius_five]) t)
  obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp ht ε hε
  exact ⟨z, hz, by simpa only [dist_comm] using hdist⟩

end

end TDCSG.Five.FoldCode.Radial

end

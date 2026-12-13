/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ObserverPenrose
public import TDCSG.Physics.CloudGlobal
import TDCSG.Walls.DeepPentagon
import TDCSG.CriticalRadius.IntervalOrbit

/-!
# Encoding Penrose vertices in a fivefold orbit

Write `I(a) = internal a`, `E = ζ - ζ²` and `τ = φ - 1`. The encoding satisfies

* `starVertex (proj a) = starCode a = 2 E τ^16 I(a)` for every integer label,
* `starCode a = starCode b ↔ proj a = proj b`,
* `Set.InjOn starVertex (penroseSide k)` for each side,
* `‖starVertex z‖ ≤ 1 / 100` for each vertex,
* `starVertex z ∈ orbit 5 5 r r 0` for each vertex when `necklaceRadius 5 ≤ r`.
-/

@[expose] public section

open Set Metric Filter Topology TDCSG.CriticalRadius TDCSG.Supercritical
open scoped goldenRatio Pointwise

namespace TDCSG.Five.Label

open Cyc

local notation "E" => embed pointE
local notation "O" => Algebra.adjoin ℤ (Singleton.singleton zeta : Set ℂ)

/-- Golden contraction of the internal projection by the sixteenth chord scale. -/
noncomputable def starCode : Label →+ ℂ where
  toFun a := chordScale 16 * internal a
  map_zero' := by simp [internal, Lattice.mode]
  map_add' a b := by rw [internal_add, mul_add]

/-- The code of a physical vertex, extended by zero off the projected module. -/
noncomputable def starVertex : ℂ → ℂ := Function.extend proj starCode 0

/-- The code written with its translation-module factor. -/
theorem starCode_apply (a : Label) :
    starCode a = 2 * E * (((φ - 1 : ℝ) : ℂ) ^ 16 * internal a) := by
  change chordScale 16 * internal a = _
  rw [chordScale, mul_comm _ (2 * E), mul_assoc]

private theorem proj_zero_iff_const (a : Label) :
    proj a = 0 ↔ ∃ m : ℤ, ∀ i, a i = m := by
  have hsum : ∑ i : Fin 5, dir i = 0 := by
    rw [Fin.sum_univ_five, dir_zero, show dir 1 = zeta by simp [dir]]
    exact one_add_zeta_add
  have hc (m : ℤ) : proj (fun _ ↦ m : Label) = 0 := by
    rw [proj_apply, ← Finset.mul_sum, hsum, mul_zero]
  constructor
  · intro h
    have he : (5 : ℤ) • a = (fun _ ↦ weight a : Label) := by
      apply eq_of_weight_proj
      · rw [map_zsmul]
        simp [weight_apply (fun _ ↦ weight a : Label)]
      · rw [map_zsmul, h, smul_zero, hc]
    have hx (i : Fin 5) : 5 * a i = weight a := by
      simpa only [Pi.smul_apply, Int.zsmul_eq_mul] using congrFun he i
    refine ⟨a 0, fun i ↦ ?_⟩
    have hi := hx i
    have h₀ := hx 0
    omega
  · rintro ⟨m, hm⟩
    rw [show a = (fun _ ↦ m : Label) from funext hm]
    exact hc _

private def doubleIndex : Fin 5 ≃ Fin 5 :=
  ⟨fun i ↦ i + i, fun i ↦ i + i + i, by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩

/-- Physical and internal coordinates have exactly the same kernel. -/
theorem internal_eq_zero_iff_proj_eq_zero (a : Label) : internal a = 0 ↔ proj a = 0 := by
  let b : Label := fun i ↦ a (doubleIndex.symm i)
  have h : internal a = proj b := by
    change (∑ i, (a i : ℂ) * dir i ^ 2) = ∑ i, (b i : ℂ) * dir i
    refine Fintype.sum_equiv doubleIndex _ _ fun i ↦ ?_
    rw [sq, ← dir_add, show b (doubleIndex i) = a i by simp [b]]
    rfl
  rw [h, proj_zero_iff_const, proj_zero_iff_const]
  refine exists_congr fun m ↦ ⟨fun hm i ↦ ?_, fun hm i ↦ hm _⟩
  simpa [b] using hm (doubleIndex i)

/-- Equality of codes detects exactly equality of physical vertices. -/
theorem starCode_eq_iff {a b : Label} : starCode a = starCode b ↔ proj a = proj b := by
  change chordScale 16 * internal a = chordScale 16 * internal b ↔ _
  rw [mul_right_inj' (chordScale_ne_zero _), ← sub_eq_zero, ← internal_sub,
    internal_eq_zero_iff_proj_eq_zero, map_sub, sub_eq_zero]

/-- The four levels have no repeated codes even before projection. -/
theorem starCode_injOn : InjOn starCode {a : Label | 0 < weight a ∧ weight a < 5} := by
  rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ he
  have hp := starCode_eq_iff.mp he
  have h : proj (a - b) = 0 := by rw [map_sub, hp, sub_self]
  obtain ⟨m, hm⟩ := (proj_zero_iff_const _).mp h
  have hw := congrArg weight (show a - b = (fun _ ↦ m : Label) from funext hm)
  simp [weight_apply (fun _ ↦ m : Label)] at hw
  exact eq_of_weight_proj (by omega) hp

@[simp] theorem starVertex_proj (a : Label) : starVertex (proj a) = starCode a :=
  Function.FactorsThrough.extend_apply (g := starCode) (f := proj)
    (fun _ _ h ↦ starCode_eq_iff.mpr h) 0 a

/-- The code is injective on the entire projected cyclotomic module. -/
theorem starVertex_injOn_range : InjOn starVertex (range proj) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [starVertex_proj, starVertex_proj, starCode_eq_iff]
  exact id

private theorem starCode_factor_mem (a : Label) :
    ((φ - 1 : ℝ) : ℂ) ^ 16 * internal a ∈ O := by
  have hz : zeta ∈ O := Algebra.subset_adjoin (mem_singleton _)
  have ht : ((φ - 1 : ℝ) : ℂ) ∈ O := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, ← zeta_add_zeta_pow_four]
    exact add_mem hz (pow_mem hz _)
  refine mul_mem (pow_mem ht _) ?_
  change (∑ i, (a i : ℂ) * dir i ^ 2) ∈ O
  exact sum_mem fun i _ ↦ mul_mem (intCast_mem _ _) (pow_mem (pow_mem hz _) _)

/-- Every code is an unrestricted translation vector. -/
theorem starCode_word (a : Label) : ∃ w, ∀ z, globalWord 5 w z = z + starCode a := by
  obtain ⟨w, hw⟩ := exists_globalWord_form 0 (starCode_factor_mem a)
  refine ⟨w, fun z ↦ ?_⟩
  rw [hw, pow_zero, one_mul, add_sub_cancel_right, starCode_apply]

/-- The chosen contraction leaves room for a small common offset. -/
theorem norm_starCode_le {a : Label} (ha : ‖internal a‖ ≤ 3) :
    ‖starCode a‖ ≤ 1 / 100 := by
  have hE : ‖E‖ ≤ 2 := by
    rw [show E = zeta - zeta ^ 2 by simp [pointE, embed, sub_eq_add_neg]]
    refine (norm_sub_le ..).trans ?_
    rw [norm_pow, norm_zeta]
    norm_num
  have ht : φ - 1 ≤ 5 / 8 := by
    nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  rw [starCode_apply, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr Real.one_lt_goldenRatio), Complex.norm_ofNat]
  calc
    _ ≤ 2 * 2 * ((5 / 8 : ℝ) ^ 16 * 3) := by
      gcongr
      exact sub_nonneg.mpr Real.one_lt_goldenRatio.le
    _ ≤ 1 / 100 := by norm_num

private theorem scaled_pentagon_bound {z c : ℂ} (hc : ‖c‖ ≤ 2)
    (hz : z ∈ c • convexHull ℝ (range dir)) : ‖z‖ ≤ 2 := by
  obtain ⟨v, hv, rfl⟩ := mem_smul_set.mp hz
  rw [smul_eq_mul, norm_mul]
  rw [← cubeSlice_one] at hv
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_cubeSlice_one hv)).trans hc

/-- A small internal shift gives a bounded lift on the four positive weight levels. -/
theorem exists_label_of_penroseWindow {u z : ℂ} (hu : ‖u‖ ≤ 1) (hz : z ∈ penroseWindow u) :
    ∃ a : Label, proj a = z ∧ 0 < weight a ∧ weight a < 5 ∧ ‖internal a‖ ≤ 3 := by
  obtain ⟨a, rfl, ha⟩ := hz
  have hφ : ‖(φ : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.goldenRatio_pos]
    exact Real.goldenRatio_lt_two.le
  have h : -2 ≤ weight a ∧ weight a ≤ 2 ∧ weight a ≠ 0 ∧ ‖internal a + u‖ ≤ 2 := by
    rcases ha with ⟨hw, h⟩ | ⟨hw, h⟩ | ⟨hw, h⟩ | ⟨hw, h⟩
    · rw [← cubeSlice_one] at h
      exact ⟨by omega, by omega, by omega, (norm_le_one_of_cubeSlice_one h).trans (by norm_num)⟩
    · exact ⟨by omega, by omega, by omega, scaled_pentagon_bound (by rwa [norm_neg]) h⟩
    · exact ⟨by omega, by omega, by omega, scaled_pentagon_bound hφ h⟩
    · exact ⟨by omega, by omega, by omega, scaled_pentagon_bound (by norm_num) h⟩
  have hi : ‖internal a‖ ≤ 3 := by
    have hv := norm_sub_le (internal a + u) u
    rw [add_sub_cancel_right] at hv
    linarith
  rcases lt_or_ge 0 (weight a) with hw | hw
  · exact ⟨a, rfl, hw, by omega, hi⟩
  let e : Label := fun _ ↦ 1
  have hp : proj e = 0 := (proj_zero_iff_const _).mpr ⟨1, fun _ ↦ rfl⟩
  have he : weight e = 5 := by simp [e, weight_apply]
  refine ⟨a + e, by rw [map_add, hp, add_zero], ?_, ?_, ?_⟩
  · rw [map_add]; omega
  · rw [map_add]; omega
  · rwa [internal_add, (internal_eq_zero_iff_proj_eq_zero _).mpr hp, add_zero]

/-- Every one-sided vertex has a bounded lift. The lift is independent of the displacement
used to witness membership. -/
theorem exists_label_of_penroseSide {k : ℕ} {z : ℂ} (hz : z ∈ penroseSide k) :
    ∃ a : Label, proj a = z ∧ 0 < weight a ∧ weight a < 5 ∧ ‖internal a‖ ≤ 3 := by
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖(-1 : ℂ) ^ k * ε‖ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with ε hε hε'
    change 0 < ε at hε
    simpa [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos hε] using hε'.le
  obtain ⟨ε, hε, hw⟩ := (he.and hz).exists
  exact exists_label_of_penroseWindow hε hw

theorem starVertex_injOn (k : ℕ) : InjOn starVertex (penroseSide k) := by
  refine starVertex_injOn_range.mono fun z hz ↦ ?_
  obtain ⟨a, hp, -⟩ := exists_label_of_penroseSide hz
  exact ⟨a, hp⟩

theorem norm_starVertex_le {k : ℕ} {z : ℂ} (hz : z ∈ penroseSide k) :
    ‖starVertex z‖ ≤ 1 / 100 := by
  obtain ⟨a, rfl, -, -, hi⟩ := exists_label_of_penroseSide hz
  rw [starVertex_proj]
  exact norm_starCode_le hi

/-- At every small common offset the translated codes all belong to the orbit of that offset. -/
theorem starVertex_add_mem_orbit {k : ℕ} {z u : ℂ} {r : ℝ} (hr : necklaceRadius 5 ≤ r)
    (hz : z ∈ penroseSide k) (hu : ‖u‖ ≤ 1 / 100) :
    starVertex z + u ∈ orbit 5 5 r r u := by
  have hm {x : ℂ} (hx : ‖x‖ ≤ 1 / 50) : x ∈ closedUnion r := by
    left
    rw [leftDisk, mem_closedBall, leftCenter, dist_eq_norm, sub_neg_eq_add]
    linarith [norm_add_le x 1, norm_one (α := ℂ), two_lt_necklaceRadius_five]
  have hv := norm_starVertex_le hz
  obtain ⟨a, rfl, -⟩ := exists_label_of_penroseSide hz
  obtain ⟨w, hw⟩ := starCode_word a
  rw [starVertex_proj] at hv ⊢
  rw [add_comm, ← hw]
  obtain ⟨v, hs, he⟩ := valid_word_of_mem_closedUnion hr (hm (x := u) (by linarith)) w
    (by rw [hw]; exact hm (by linarith [norm_add_le u (starCode a)]))
  rw [← he, ← IntervalWalk.applyWord_eq_globalWord_of_valid hs]
  exact applyWord_mem_orbit _ (mem_orbit_self ..)

/-- The entire one-sided vertex set is encoded inside the orbit of zero. -/
theorem starVertex_mem_orbit {k : ℕ} {z : ℂ} {r : ℝ} (hr : necklaceRadius 5 ≤ r)
    (hz : z ∈ penroseSide k) : starVertex z ∈ orbit 5 5 r r 0 := by
  simpa only [add_zero] using starVertex_add_mem_orbit hr hz (u := 0) (by norm_num)

end TDCSG.Five.Label

end

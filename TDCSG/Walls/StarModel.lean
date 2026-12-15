/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.OrbitMeter
public import TDCSG.Walls.DepthRounding
public import TDCSG.Walls.ModelSet
public import TDCSG.Walls.StarCode
import Mathlib.Topology.Algebra.Module.PerfectSpace

/-!
# Internal coordinates of complete fivefold orbits

For each rotation index, test the physical endpoint of a weight-zero label
against the closed seed sublevel. Plot the accepted labels in the internal
plane. The five charts retain their indices even when their physical cosets
overlap.
-/

@[expose] public section

open Filter Metric Set
open TDCSG.CriticalRadius TDCSG.Supercritical TDCSG.Continuation
open TDCSG.Five TDCSG.Five.Label TDCSG.Walls.FiniteCut TDCSG.Walls.OrbitMeter
open scoped Topology Pointwise

namespace TDCSG.Walls.StarModel

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

/-- Physical position after rotation about the left centre and a translation. -/
noncomputable def endpoint (x : ℂ) (i : Fin 5) (a : Label) : ℂ :=
  dir i * (x + 1) - 1 + 2 * proj a

/-- The internal coordinates selected by actual orbit membership in chart `i`. -/
def sample (x : ℂ) (i : Fin 5) (r : ℝ) : Set ℂ :=
  {u | ∃ a : Label, weight a = 0 ∧ u = internal a ∧ endpoint x i a ∈ orbit 5 5 r r x}

/-- Physical endpoints in one fixed chart. -/
def physical (x : ℂ) (i : Fin 5) (r : ℝ) : Set ℂ :=
  {y | ∃ a : Label, weight a = 0 ∧ endpoint x i a = y ∧ y ∈ orbit 5 5 r r x}

/-- Arbitrarily small common physical displacements make every contact strict. -/
def Joint (r : ℝ) (x : ℂ) (i : Fin 5) : Prop :=
  ∀ ε > (0 : ℝ), ∃ v : ℂ, ‖v‖ < ε ∧
    ∀ a : Label, weight a = 0 → T (endpoint x i a) = r → T (endpoint x i a + v) < r

variable {r : ℝ} {x y : ℂ} {i : Fin 5} {a b : Label}

theorem endpoint_add (x : ℂ) (i : Fin 5) (a b : Label) :
    endpoint x i (a + b) = endpoint x i a + 2 * proj b := by
  rw [endpoint, endpoint, map_add, mul_add 2, add_assoc]

@[simp] theorem endpoint_zero (x : ℂ) (i : Fin 5) :
    endpoint x i 0 = dir i * (x + 1) - 1 := by simp [endpoint]

@[simp] theorem endpoint_zero_index (x : ℂ) (a : Label) :
    endpoint x 0 a = x + 2 * proj a := by simp [endpoint]

theorem eq_of_weight_internal (hw : weight a = weight b) (he : internal a = internal b) :
    a = b := by
  apply eq_of_weight_proj hw
  rwa [← sub_eq_zero, ← map_sub, ← internal_eq_zero_iff_proj_eq_zero, internal_sub, sub_eq_zero]

theorem five_radii : (infiniteRadii 5).Nonempty :=
  ⟨_, infinite_GG_of_infinite_orbit five_critical_coexistence.1⟩

theorem continuous_threshold : Continuous T :=
  (lipschitzWith_seedThreshold five_radii).continuous

theorem norm_le_add_one (hy : T y ≤ r) : ‖y‖ ≤ r + 1 :=
  norm_le_radius_add_one_of_mem_closedUnion (closedSublevel_subset_closedUnion r hy)

/-- The parity and weight restrictions on the translation hold for every global word. -/
theorem globalWord_endpoint (w : List Letter) :
    ∃ (i : Fin 5) (a : Label), weight a = 0 ∧ ∀ x, globalWord 5 w x = endpoint x i a := by
  induction w with
  | nil => exact ⟨0, 0, map_zero _, by simp [endpoint, globalWord]⟩
  | cons l w ih =>
    obtain ⟨i, a, ha, he⟩ := ih
    have hj : ∃ j, dir j = dir i * l.factor 5 := by
      have hf : l.factor 5 = zeta ^ 4 ∨ l.factor 5 = zeta := by
        cases l <;> simp [Letter.factor, exp_rotationAngle_five, exp_two_pi_I_div_five]
      rcases hf with hf | hf
      · exact ⟨i - 1, by simpa only [hf, sub_add_cancel] using
          (dir_add_one_mul_zeta_pow_four (i - 1)).symm⟩
      · exact ⟨i + 1, by rw [hf, dir_add_one, mul_comm]⟩
    obtain ⟨j, hj⟩ := hj
    have hc : l.center = -1 ∨ l.center = 1 := by cases l <;> first | left; rfl | right; rfl
    rcases hc with hc | hc
    · refine ⟨j, a, ha, fun x ↦ ?_⟩
      rw [globalWord, he, endpoint, endpoint, Letter.glob, hc, hj]
      ring
    · refine ⟨j, a + (basis i - basis j), by simp [ha], fun x ↦ ?_⟩
      rw [globalWord, he, endpoint, endpoint, Letter.glob, hc, map_add, map_sub, proj_basis,
        proj_basis, hj]
      ring

/-- All weight-zero labels give global words, at every rotation index. -/
theorem exists_globalWord_endpoint (i : Fin 5) (ha : weight a = 0) :
    ∃ w, ∀ x, globalWord 5 w x = endpoint x i a := by
  obtain ⟨u, hu, he⟩ := proj_eq_pointE_mul ha
  obtain ⟨w, hw⟩ := exists_globalWord_form i.val hu
  exact ⟨w, fun x ↦ by rw [hw, endpoint, he, ← mul_assoc, dir]⟩

/-- Exact membership throughout the closed orbit, including the boundary. -/
theorem mem_orbit_iff (hr : R < r) (hx : T x ≤ r) (y : ℂ) :
    y ∈ orbit 5 5 r r x ↔ T y ≤ r ∧ ∃ i a, weight a = 0 ∧ endpoint x i a = y := by
  have hi := (infinite_orbit_iff_seedThreshold_le five_radii).mpr hx
  constructor
  · intro hy
    refine ⟨closure_orbit_subset_closedSublevel hi (subset_closure hy), ?_⟩
    obtain ⟨_, ⟨w, rfl, -⟩, rfl⟩ := (mem_orbit_iff_active (by decide)).mp hy
    obtain ⟨i, a, ha, he⟩ := globalWord_endpoint w
    exact ⟨i, a, ha, (he x).symm⟩
  · rintro ⟨hy, i, a, ha, rfl⟩
    obtain ⟨w, hw⟩ := exists_globalWord_endpoint i ha
    rw [← hw] at hy ⊢
    exact (active_of_infinite_orbits_five hr ⟨w, rfl⟩ hi
      ((infinite_orbit_iff_seedThreshold_le five_radii).mpr hy)).mem_orbit

theorem endpoint_mem_orbit_iff (hr : R < r) (hx : T x ≤ r) (i : Fin 5) (ha : weight a = 0) :
    endpoint x i a ∈ orbit 5 5 r r x ↔ T (endpoint x i a) ≤ r := by
  rw [mem_orbit_iff hr hx]
  exact and_iff_left ⟨i, a, ha, rfl⟩

/-- Membership in the internal sample is exactly the physical window test. -/
theorem internal_mem_sample_iff (hr : R < r) (hx : T x ≤ r) (i : Fin 5) (ha : weight a = 0) :
    internal a ∈ sample x i r ↔ T (endpoint x i a) ≤ r := by
  rw [← endpoint_mem_orbit_iff hr hx i ha]
  constructor
  · rintro ⟨b, hb, he, hm⟩
    rwa [eq_of_weight_internal (ha.trans hb.symm) he]
  · exact fun hm ↦ ⟨a, ha, rfl, hm⟩

/-- The unique infinite strict component consists of all points of strictly lower price. -/
theorem strict_component (hr : R < r) (hx : T x ≤ r) :
    ∃ y ∈ orbit 5 5 r r x, (strictOrbit 5 r y).Infinite ∧
      strictOrbit 5 r y = orbit 5 5 r r x ∩ {z | T z < r} ∧
      (orbit 5 5 r r x \ strictOrbit 5 r y).Finite := by
  obtain ⟨y, hy, hi, hf⟩ := cofinite_strict hr
    ((infinite_orbit_iff_seedThreshold_le five_radii).mpr hx)
  refine ⟨y, hy, hi, ?_, hf⟩
  rw [← orbit_eq_of_mem hy]
  ext z
  constructor
  · intro hz
    exact ⟨strictOrbit_subset_orbit 5 r y hz, (infinite_strictOrbit_five_iff hr).mp
      (by rw [strictOrbit_eq_of_mem hz]; exact hi)⟩
  · rintro ⟨hz, htz⟩
    have hty := (infinite_strictOrbit_five_iff hr).mp hi
    obtain ⟨s, hs, hsr⟩ := exists_between (max_lt hr (max_lt hty (show T z < r from htz)))
    obtain ⟨hRs, hs'⟩ := max_lt_iff.mp hs
    obtain ⟨hys, hzs⟩ := max_lt_iff.mp hs'
    exact ⟨s, hsr, (mem_orbit_iff hRs hys.le z).mpr
      ⟨hzs.le, ((mem_orbit_iff hr hty.le z).mp hz).2⟩⟩

/-- Each chart encounters the threshold at only finitely many labels. -/
theorem finite_contacts (hr : R < r) (hx : T x ≤ r) (i : Fin 5) :
    {a : Label | weight a = 0 ∧ T (endpoint x i a) = r}.Finite := by
  obtain ⟨y, -, -, he, hf⟩ := strict_component hr hx
  rw [he] at hf
  apply Set.Finite.of_finite_image (f := endpoint x i)
  · apply hf.subset
    rintro _ ⟨a, ⟨ha, h⟩, rfl⟩
    exact ⟨(endpoint_mem_orbit_iff hr hx i ha).mpr h.le, fun hm ↦ h.not_lt hm.2⟩
  · intro a ha b hb h
    apply eq_of_weight_proj (ha.1.trans hb.1.symm)
    rwa [endpoint, endpoint, add_right_inj, mul_right_inj' (by norm_num : (2 : ℂ) ≠ 0)] at h

/-- Every nonempty open physical window gives bounded gaps in the internal plane. -/
theorem relativelyDense_internal {U : Set ℂ} (ho : IsOpen U) (hn : U.Nonempty) :
    RelativelyDense {u | ∃ a : Label, weight a = 0 ∧ u = internal a ∧ 2 * proj a ∈ U} := by
  obtain ⟨z, hz⟩ := hn
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ho z hz
  obtain ⟨B, hB, h⟩ := depth_rounding_pair (half_pos hε)
  refine ⟨B / 2, half_pos hB, fun u ↦ ?_⟩
  obtain ⟨a, ha, hp, hi⟩ := h z (2 * u)
  refine ⟨internal a, ⟨a, ha, rfl, hsub ?_⟩, ?_⟩
  · rw [mem_ball, dist_comm, dist_eq_norm]
    exact hp.trans_lt (half_lt_self hε)
  · rw [← mul_sub, norm_mul, Complex.norm_two] at hi
    linarith

/-- A nonempty open region is visited in each translated chart. -/
theorem relativelyDense_chart (x : ℂ) (i : Fin 5) {U : Set ℂ} (ho : IsOpen U)
    (hn : U.Nonempty) :
    RelativelyDense {u | ∃ a : Label, weight a = 0 ∧ u = internal a ∧ endpoint x i a ∈ U} := by
  let p := dir i * (x + 1) - 1
  obtain ⟨z, hz⟩ := hn
  have hc : Continuous (fun v : ℂ ↦ p + v) := continuous_const.add continuous_id
  exact relativelyDense_internal (ho.preimage hc) ⟨z - p, by simpa using hz⟩

theorem relativelyDense_sample (hr : R < r) (hx : T x ≤ r) (i : Fin 5) :
    RelativelyDense (sample x i r) := by
  have h₀ : T 0 ≤ R := zero_mem_closedSublevel le_rfl
  apply (relativelyDense_chart x i (U := {z | T z < r})
    (isOpen_lt continuous_threshold continuous_const) ⟨0, h₀.trans_lt hr⟩).mono
  rintro _ ⟨a, ha, rfl, ht⟩
  exact (internal_mem_sample_iff hr hx i ha).mpr (show T _ < r from ht).le

/-- The chart alone has the same accumulation set as the full orbit. -/
theorem derivedSet_physical (hr : R < r) (hx : T x ≤ r) (i : Fin 5) :
    derivedSet (physical x i r) = strictSublevelClosure r := by
  have hi := (infinite_orbit_iff_seedThreshold_le five_radii).mpr hx
  have hsub : physical x i r ⊆ orbit 5 5 r r x := by
    rintro _ ⟨_, -, -, h⟩
    exact h
  refine Subset.antisymm ((derivedSet_mono _ _ hsub).trans (common_limits hr hi).subset) ?_
  let U := {z | T z < r}
  have hu : IsOpen U := isOpen_lt continuous_threshold continuous_const
  have hc : U ⊆ closure (physical x i r) := by
    intro z hz
    refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    obtain ⟨_, _, h⟩ := relativelyDense_chart x i (hu.inter isOpen_ball)
      ⟨z, hz, mem_ball_self hε⟩
    obtain ⟨_, ⟨a, ha, -, hm, hd⟩, -⟩ := h 0
    exact ⟨_, ⟨a, ha, rfl, (endpoint_mem_orbit_iff hr hx i ha).mpr
      (show T _ < r from hm).le⟩, by rwa [dist_comm]⟩
  rw [← derivedSet_closure]
  exact closure_minimal ((preperfect_iff_subset_derivedSet.mp hu.preperfect).trans
    (derivedSet_mono _ _ hc)) (isClosed_derivedSet _)

/-- For shifts of norm at most one, possible hits lie in a fixed physical disk. -/
theorem proj_bound {v : ℂ} (hv : ‖v‖ ≤ 1) (ht : T (endpoint x i a + v) ≤ r) :
    ‖proj a‖ ≤ r + 2 + ‖endpoint x i 0‖ := by
  have h := (norm_sub_le (endpoint x i a + v) v).trans (add_le_add (norm_le_add_one ht) hv)
  rw [add_sub_cancel_right] at h
  have h' := norm_sub_le (endpoint x i a) (endpoint x i 0)
  rw [show endpoint x i a - endpoint x i 0 = 2 * proj a by simp [endpoint],
    norm_mul, Complex.norm_two] at h'
  linarith [norm_nonneg (proj a)]

private def Lift (S : Set ℂ) (B : ℝ) : Prop :=
  ∀ z ∈ S, ∃ a : Label, weight a = 0 ∧ z = internal a ∧ ‖proj a‖ ≤ B

private theorem Lift.sub {S : Set ℂ} {B : ℝ} (h : Lift S B) : Lift (S - S) (B + B) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨a, ha, rfl, hp⟩ := h _ hx
  obtain ⟨b, hb, rfl, hq⟩ := h _ hy
  exact ⟨a - b, by rw [map_sub, ha, hb, sub_zero], (internal_sub ..).symm,
    by rw [map_sub]; exact (norm_sub_le ..).trans (add_le_add hp hq)⟩

private theorem Lift.discrete {S : Set ℂ} {B : ℝ} (h : Lift S B) : UniformlyDiscrete S := by
  let F := internal '' {a : Label | weight a = 0 ∧ ‖proj a‖ ≤ B + B ∧ ‖internal a‖ ≤ 1}
  have hf : F.Finite := (finite_window 0 (B + B) 1).image _
  have ho := (hf.sdiff (t := {0})).isClosed.isOpen_compl
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ho 0 (by simp)
  refine ⟨min ε 1, lt_min hε zero_lt_one, fun u hu v hv hne ↦ ?_⟩
  by_contra! hd
  obtain ⟨a, ha, he, hp⟩ := h.sub _ ⟨u, hu, v, hv, rfl⟩
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hd
  exact hsub (show u - v ∈ ball 0 ε by simpa using h₁)
    ⟨⟨a, ⟨ha, hp, he ▸ h₂.le⟩, he.symm⟩, sub_ne_zero.mpr hne⟩

/-- No nonzero shift can send a bounded nonempty set into itself. -/
theorem shift_eq_zero {S : Set ℂ} (hs : S.Nonempty) (hb : Bornology.IsBounded S)
    {v : ℂ} (h : ∀ z ∈ S, z + v ∈ S) : v = 0 := by
  obtain ⟨z, hz⟩ := hs
  obtain ⟨B, hB⟩ := hb.exists_norm_le
  have hm (n : ℕ) : z + n • v ∈ S := by
    induction n with
    | zero => simpa
    | succ n ih => rw [succ_nsmul, ← add_assoc]; exact h _ ih
  by_contra hn
  obtain ⟨n, hn'⟩ := exists_nat_gt ((B + ‖z‖) / ‖v‖)
  have hle := (norm_sub_le (z + n • v) z).trans (add_le_add_left (hB _ (hm n)) _)
  rw [add_sub_cancel_left, nsmul_eq_mul, norm_mul, Complex.norm_natCast] at hle
  exact ((div_lt_iff₀ (norm_pos_iff.mpr hn)).mp hn').not_ge hle

private theorem lift_sample (hr : R < r) (hx : T x ≤ r) (i : Fin 5) :
    Lift (sample x i r) (r + 2 + ‖endpoint x i 0‖) := by
  rintro _ ⟨a, ha, rfl, hm⟩
  exact ⟨a, ha, rfl, proj_bound (v := 0) (by simp) (by
    rw [add_zero]; exact (endpoint_mem_orbit_iff hr hx i ha).mp hm)⟩

theorem physical_nonempty (hr : R < r) (hx : T x ≤ r) (i : Fin 5) :
    (physical x i r).Nonempty := by
  obtain ⟨_, _, h⟩ := relativelyDense_sample hr hx i
  obtain ⟨_, ⟨a, ha, -, hm⟩, -⟩ := h 0
  exact ⟨_, a, ha, rfl, hm⟩

theorem isBounded_physical (hr : R < r) (hx : T x ≤ r) (i : Fin 5) :
    Bornology.IsBounded (physical x i r) := by
  apply (isBounded_closedSublevel r).subset
  rintro _ ⟨a, ha, rfl, hm⟩
  exact (endpoint_mem_orbit_iff hr hx i ha).mp hm

theorem sample_aperiodic (hr : R < r) (hx : T x ≤ r) (i : Fin 5) :
    IsAperiodic (sample x i r) := by
  intro t ht
  obtain ⟨_, a, ha, rfl, hm⟩ := physical_nonempty hr hx i
  obtain ⟨c, hc, he, -⟩ := (ht _).mp (show internal a ∈ sample x i r from ⟨a, ha, rfl, hm⟩)
  let b := c - a
  have hb : weight b = 0 := by rw [show b = _ from rfl, map_sub, hc, ha, sub_zero]
  have ht' : internal b = t := by rw [show b = _ from rfl, internal_sub, ← he, add_sub_cancel_left]
  have hp : 2 * proj b = 0 := by
    apply shift_eq_zero (physical_nonempty hr hx i) (isBounded_physical hr hx i)
    rintro _ ⟨d, hd, rfl, hm⟩
    have hw : weight (d + b) = 0 := by rw [map_add, hd, hb, add_zero]
    have hs : internal (d + b) ∈ sample x i r := by
      rw [internal_add, ht', ← ht]
      exact ⟨d, hd, rfl, hm⟩
    rw [← endpoint_add]
    exact ⟨_, hw, rfl, (endpoint_mem_orbit_iff hr hx i hw).mpr
      ((internal_mem_sample_iff hr hx i hw).mp hs)⟩
  rw [← ht', internal_eq_zero_iff_proj_eq_zero]
  exact (mul_eq_zero.mp hp).resolve_left (by norm_num)

/-- Each internal chart of an infinite orbit is an aperiodic Meyer set. -/
theorem modelSet (hr : R < r) (hx : T x ≤ r) (i : Fin 5) :
    IsMeyer (sample x i r) ∧ IsDelone (sample x i r) ∧ IsAperiodic (sample x i r) := by
  have hd := relativelyDense_sample hr hx i
  have h := lift_sample hr hx i
  exact ⟨⟨hd, h.sub.discrete⟩, ⟨hd, h.discrete⟩, sample_aperiodic hr hx i⟩

end TDCSG.Walls.StarModel

end

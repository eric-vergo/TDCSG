/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tensor.CapacitySynthesisBasic
public import TDCSG.Tensor.CapacitySynthesisMixed
public import TDCSG.Tensor.OrbitSweep
public import TDCSG.CriticalRadius.OrbitDimension
import TDCSG.CriticalRadius.LineDegree
import TDCSG.Monotonicity
import TDCSG.BoundaryContact

/-! # Infinite orbits and unbounded one-erasure capacity -/

@[expose] public section

open Set TDCSG.Supercritical

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

variable {a b k m : ℕ} {S D : Set ℂ} {r s : ℝ} {x : ℂ}

/-- Arbitrarily large logical dimensions with no restriction on the width. -/
def Unlimited (S : Set ℂ) : Prop :=
  ∀ N : ℕ, ∃ k ≥ N, Carries S k

/-- The nonempty domain convention agrees with `AllInfinite`. -/
def Everywhere (a b : ℕ) (r : ℝ) (D : Set ℂ) : Prop :=
  D.Nonempty ∧ ∀ x ∈ D, Unlimited (orbit a b r r x)

/-- One infinite set with a nonreal rotated copy suffices. The same bank of
links supports all double occurrence walks of the given width. -/
theorem bank_of_copy {T : Set ℂ} {u c : ℂ} (hi : T.Infinite) (hu : u.im ≠ 0)
    (h : T ⊆ S) (hf : ∀ z ∈ T, c + u * (z - c) ∈ S) (hm : 0 < m) : Bank S m := by
  obtain ⟨p, _, _, hs, hp⟩ := OrbitSweep.exists_sweep (c := c) hi hu (2 * m)
  exact ⟨p, fun i ↦ union_subset h (image_subset_iff.mpr hf) (hp i), hs.movable hm⟩

theorem plane_iff (hk : 2 ≤ k) : Fits univ m k ↔ 2 * k ≤ m := by
  refine ⟨fun h ↦ h.width hk, fun hm ↦ ?_⟩
  have hb : Bank univ m := bank_of_copy (c := 0) (u := Complex.I) infinite_univ
    (by simp) Subset.rfl (fun _ _ ↦ mem_univ _) (by omega)
  exact hb.fits (by omega) hm

theorem Unlimited.infinite (h : Unlimited S) : S.Infinite := by
  intro hf
  obtain ⟨k, hk, _, hs⟩ := h (S.ncard + 2)
  have := ENat.natCast_le_natCast.mp ((hs.sites (by omega)).trans hf.cast_ncard_eq.ge)
  omega

/-- No infinite planar input is assumed to be in general position.
The overlap supplies one legal nonreal turn, even for mixed orders. -/
theorem orbit_bank (hi : (orbit a b r s x).Infinite) (hm : 0 < m) :
    Bank (orbit a b r s x) m := by
  have ht : (orbit a b r s x ∩ (leftDisk r ∩ rightDisk s)).Infinite := by
    by_cases he : r = s
    · subst s
      exact infinite_inter_overlap hi
    obtain ⟨_, hinj, hsub, _⟩ :=
      (CriticalRadius.OrbitDimension.exhausted_orbit a b r s x).ray hi
    exact (infinite_range_of_injective hinj).mono hsub
  rcases large_order (hi.mono (orbit_mono a b (le_max_left r s) (le_max_right r s) x)) with ha | hb
  · refine bank_of_copy (c := leftCenter) ht (CriticalRadius.im_factor_a_ne_zero ha)
      inter_subset_left ?_ hm
    rintro z ⟨hz, hl, _⟩
    have h := apply_mem_orbit (permA_mem_GG a b r s) hz
    rwa [permA_apply, genA, diskRotation_of_mem hl] at h
  · refine bank_of_copy (c := rightCenter) ht (CriticalRadius.im_factor_a_ne_zero hb)
      inter_subset_left ?_ hm
    rintro z ⟨hz, _, hr⟩
    have h := apply_mem_orbit (permB_mem_GG a b r s) hz
    rwa [permB_apply, genB, diskRotation_of_mem hr] at h

/-- On one prescribed infinite orbit the planar cost is attained at every width. -/
theorem fits_iff (hi : (orbit a b r s x).Infinite) (hk : 2 ≤ k) :
    Fits (orbit a b r s x) m k ↔ 2 * k ≤ m :=
  ⟨fun h ↦ h.width hk, fun hm ↦ (orbit_bank hi (by omega)).fits (by omega) hm⟩

theorem unlimited_of_banks (h : ∀ m, 0 < m → Bank S m) : Unlimited S :=
  fun N ↦ ⟨N + 2, by omega, 2 * (N + 2), (h _ (by omega)).fits (by omega) le_rfl⟩

theorem banks_iff : (∀ m, 0 < m → Bank (orbit a b r s x) m) ↔
    (orbit a b r s x).Infinite :=
  ⟨fun h ↦ (unlimited_of_banks h).infinite, fun hi _ ↦ orbit_bank hi⟩

theorem unlimited_iff : Unlimited (orbit a b r s x) ↔ (orbit a b r s x).Infinite :=
  ⟨Unlimited.infinite, fun hi ↦ unlimited_of_banks (banks_iff.mpr hi)⟩

/-- Allowing the seed to change with the requested dimension gives no more
power. If the group were finite its order would bound all orbit sizes. -/
theorem varying_iff_group :
    (∀ N : ℕ, ∃ k ≥ N, ∃ x, Carries (orbit a b r r x) k) ↔ Infinite (GG a b r r) := by
  constructor
  · intro h
    apply not_finite_iff_infinite.mp
    intro hf
    obtain ⟨k, hk, x, _, hs⟩ := h (Nat.card (GG a b r r) + 2)
    have := ENat.natCast_le_natCast.mp
      ((hs.sites (by omega)).trans (encard_orbit_le_card a b r r x))
    omega
  · intro hg N
    obtain ⟨x, hi⟩ := Supercritical.infinite_GG_iff_exists_infinite_orbit.mp hg
    obtain ⟨k, hk, h⟩ := unlimited_iff.mpr hi N
    exact ⟨k, hk, x, h⟩

/-- The simultaneous witness can be taken strictly inside the union and in
the overlap, even when the original witnesses were arbitrary seeds. -/
theorem common_iff_group (hD : overlap r ∩ openUnion r ⊆ D) :
    (∃ x ∈ D, Unlimited (orbit a b r r x)) ↔ Infinite (GG a b r r) := by
  constructor
  · rintro ⟨_, _, h⟩
    exact infinite_GG_of_infinite_orbit h.infinite
  · intro hg
    obtain ⟨x, hi⟩ := Supercritical.infinite_GG_iff_exists_infinite_orbit.mp hg
    obtain ⟨y, hy, hd⟩ := exists_mem_overlap_openUnion hi
    exact ⟨y, hD hd, unlimited_iff.mpr (by rwa [CriticalRadius.orbit_eq_of_mem hy])⟩

/-- For orders at least two this includes both half-turn placements. -/
theorem common_iff (ha : 2 ≤ a) (hb : 2 ≤ b) (hD : overlap r ∩ openUnion r ⊆ D) :
    (∃ x ∈ D, Unlimited (orbit a b r r x)) ↔
      a.lcm b ∉ ({1, 2, 3, 4, 6} : Finset ℕ) ∧ firstRadius a b ≤ r :=
  (common_iff_group hD).trans (infinite_group_iff ha hb)

/-- The exact first radius on any of the three standard seed domains. -/
theorem first_iff (h : Supercritical.Admissible a b)
    (hD : D = closedUnion r ∨ D = openUnion r ∨ D = overlap r) :
    (∃ x ∈ D, Unlimited (orbit a b r r x)) ↔ firstRadius a b ≤ r := by
  simp only [unlimited_iff]
  exact hasInfinite_domains_iff h D hD

theorem seed_iff (h : Supercritical.Admissible a b) :
    Unlimited (orbit a b r r x) ↔ CriticalRadius.FixedLens.value a b x ≤ r :=
  unlimited_iff.trans (CriticalRadius.FixedLens.infinite_iff h)

theorem everywhere_iff : Everywhere a b r D ↔ AllInfinite a b r D := by
  simp only [Everywhere, AllInfinite, unlimited_iff]

theorem union_iff (h : Supercritical.Admissible a b) (hD : D = closedUnion r ∨ D = openUnion r) :
    Everywhere a b r D ↔ superRadius a b ≤ r := by
  rw [everywhere_iff]
  rcases hD with rfl | rfl
  · exact allInfinite_closedUnion_iff h
  · exact allInfinite_openUnion_iff h

theorem overlap_iff (h : Supercritical.Admissible a b) :
    Everywhere a b r (overlap r) ↔ overlapSuperRadius a b ≤ r :=
  everywhere_iff.trans (allInfinite_overlap_iff h)

theorem not_everywhere_halfTurn (hr : 0 < r) (h : a = 2 ∨ b = 2)
    (hD : openUnion r ⊆ D) : ¬ Everywhere a b r D :=
  fun he ↦ not_allInfinite_of_halfTurn hr h hD (everywhere_iff.mp he)

open MeasureTheory Metric CriticalRadius.OrbitDimension

/-- One fixed seed works arbitrarily close *below* the threshold. Each
width can use a different smaller common radius. -/
def Below (a b : ℕ) (r : ℝ) (x : ℂ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ s ∈ Ioo 0 r, Bank (orbit a b s s x) m

theorem below_of_good (hr : 0 < r) (hg : x ∈ good a b r) : Below a b r x := by
  obtain ⟨_, _, _, he, hi⟩ := hg
  intro m hm
  rw [he] at hi
  obtain ⟨p, hp, ht⟩ := orbit_bank hi hm
  choose t hlt hmem using fun i ↦ mem_openOrbit_iff.mp (he.symm ▸ hp i :
    p i ∈ openOrbit a b r r x)
  have : Nonempty (Fin (2 * m) × Bool) := ⟨⟨0, by omega⟩, false⟩
  obtain ⟨i, _, hu⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
  obtain ⟨s, hs, hs'⟩ := exists_between (max_lt hr (hlt i))
  refine ⟨s, ⟨(le_max_left ..).trans_lt hs, hs'⟩,
    p, fun j ↦ orbit_mono a b ?_ ?_ x (hmem j), ht⟩
  · exact (hu j (Finset.mem_univ _)).trans ((le_max_right ..).trans hs.le)
  · exact (hu j (Finset.mem_univ _)).trans ((le_max_right ..).trans hs.le)

/-- At onset there are quantitatively many seeds admitting all the finite
banks below onset, even after deleting any countable family of circles. -/
theorem first_measure {ι : Type*} [Countable ι] (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hl : a.lcm b ∉ ({1, 2, 3, 4, 6} : Finset ℕ)) (c : ι → ℂ) (t : ι → ℝ) :
    let R := firstRadius a b
    ENNReal.ofReal (1 / (2 * (a.lcm b : ℝ))) ≤ μH[exponent (a.lcm b)]
      ({x | Below a b R x ∧ Unlimited (openOrbit a b R R x)} \ ⋃ i, sphere (c i) (t i)) := by
  intro R
  have hn := Nat.lcm_pos (show 0 < a by omega) (show 0 < b by omega)
  have hi : Infinite (GG a b R R) := (infinite_group_iff ha hb).mpr ⟨hl, le_rfl⟩
  obtain ⟨x, hx⟩ := Supercritical.infinite_GG_iff_exists_infinite_orbit.mp hi
  have hr := zero_lt_one.trans (one_lt_of_infinite hx)
  refine ((exhausted_orbit a b R R x).good hn.ne' hx c t).trans (measure_mono ?_)
  rintro y ⟨⟨_, hy⟩, hne⟩
  refine ⟨⟨below_of_good hr hy, ?_⟩, hne⟩
  obtain ⟨_, _, _, he, hu⟩ := hy
  rw [he] at hu ⊢
  exact unlimited_iff.mpr hu

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.FixedLensRim
public import TDCSG.Supercritical.OverlapMono
import TDCSG.Supercritical.OverlapReplay
import TDCSG.CriticalRadius.StrictOrbit
import TDCSG.BoundaryContact

/-!
# Three infinitude thresholds on one fixed lens

For admissible pairs the first and universal overlap thresholds are
the two extrema of the mixed seed threshold on a compact lens.
-/

@[expose] public section

open Metric Set TDCSG.Supercritical

namespace TDCSG.CriticalRadius.FixedLens

/-- First common radius giving an infinite orbit at the specified seed. -/
noncomputable def value (m n : ℕ) (p : ℂ) : ℝ :=
  sInf {r : ℝ | (orbit m n r r p).Infinite}

/-- Radius of a fixed lens determined by the finite rim test. -/
noncomputable def radius (m n : ℕ) : ℝ := sSup (entry '' rimSeeds m n)

variable {m n : ℕ} {p : ℂ} {r : ℝ}

theorem continuous_entry : Continuous entry :=
  (continuous_id.dist continuous_const).max (continuous_id.dist continuous_const)

theorem isCompact_overlap (r : ℝ) : IsCompact (overlap r) :=
  (isCompact_closedBall leftCenter r).inter_right isClosed_closedBall

private theorem orders (h : Admissible m n) : 0 < m ∧ 0 < n :=
  ⟨lt_of_lt_of_le (by decide : 0 < 3) h.left_le, lt_of_lt_of_le (by decide : 0 < 3) h.right_le⟩

/-- Every mixed seed threshold is finite and attained, including outside both disks. -/
theorem infinite_iff (h : Admissible m n) :
    (orbit m n r r p).Infinite ↔ value m n p ≤ r := by
  let s := max (overlapSuperRadius m n) (entry p)
  have hi : (orbit m n s s p).Infinite :=
    ((allInfinite_overlap_iff h).mpr (le_max_left ..)).2 p (entry_le_iff.mp (le_max_right ..))
  obtain ⟨t, -, he⟩ := (infinite_orbit_radii m n p).resolve_left
    (Set.Nonempty.ne_empty ⟨s, hi⟩)
  change r ∈ {u : ℝ | (orbit m n u u p).Infinite} ↔ _
  rw [value, he, csInf_Ici, mem_Ici]

theorem lipschitz_value (h : Admissible m n) : LipschitzWith 1 (value m n) := by
  have aux (x y : ℂ) : value m n y ≤ value m n x + dist x y := by
    apply (infinite_iff h).mp
    exact infinite_orbit_of_dist_le_radius_sub (orders h).1 (orders h).2
      (by rw [add_sub_cancel_left, dist_comm]) ((infinite_iff h).mpr le_rfl)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  constructor
  · rw [dist_comm]
    exact sub_le_iff_le_add'.mpr (aux y x)
  · exact sub_le_iff_le_add'.mpr (aux x y)

theorem firstRadius_le_value (h : Admissible m n) (p : ℂ) :
    firstRadius m n ≤ value m n p :=
  (hasInfinite_iff_firstRadius_le h).mp (hasInfinite_closedUnion_iff.mpr
    (infinite_GG_of_infinite_orbit ((infinite_iff h (p := p)).mpr le_rfl)))

theorem entry_lt_value (h : Admissible m n) (hp : p ∈ rimSeeds m n) :
    entry p < value m n p :=
  lt_of_not_ge fun he ↦ (infinite_iff h).mpr he (finite_orbit_entry (orders h).1 (orders h).2 hp)

theorem entry_lt_overlapSuperRadius (h : Admissible m n) (hp : p ∈ rimSeeds m n) :
    entry p < overlapSuperRadius m n :=
  lt_of_not_ge fun he ↦ ((allInfinite_overlap_iff h).mpr he).2 p (mem_overlap_entry _)
    (finite_orbit_entry (orders h).1 (orders h).2 hp)

theorem value_le_overlapSuperRadius (h : Admissible m n)
    (hp : p ∈ overlap (overlapSuperRadius m n)) : value m n p ≤ overlapSuperRadius m n :=
  (infinite_iff h).mp (((allInfinite_overlap_iff h).mpr le_rfl).2 p hp)

/-- An entry-minimizing infinite seed at the first radius passes the rim test. -/
theorem isLeast_firstRadius (h : Admissible m n) :
    IsLeast (value m n '' rimSeeds m n) (firstRadius m n) := by
  let F := firstRadius m n
  let S := overlap F ∩ {x | (orbit m n F F x).Infinite}
  have hc : IsCompact S := (isCompact_overlap F).inter_right
    (Supercritical.isClosed_setOf_infinite_orbit m n F)
  obtain ⟨p, hp, hi⟩ := hasInfinite_overlap_iff_closedUnion.mpr (hasInfinite_firstRadius h)
  obtain ⟨q, hq, hmin⟩ := hc.exists_isMinOn ⟨p, hp, hi⟩ continuous_entry.continuousOn
  have he := entry_le_iff.mpr hq.1
  have hq' : q ∈ rimSeeds m n := by
    intro x hx
    by_contra! hlt
    apply hlt.not_ge
    refine hmin ⟨entry_le_iff.mp (hlt.le.trans he), ?_⟩
    change (orbit m n F F x).Infinite
    rw [orbit_eq_of_mem (orbit_mono m n he he q hx)]
    exact hq.2
  refine ⟨⟨q, hq', ((infinite_iff h).mp hq.2).antisymm (firstRadius_le_value h q)⟩, ?_⟩
  rintro _ ⟨x, -, rfl⟩
  exact firstRadius_le_value h x

/-- Each radius below the universal overlap threshold admits a rim seed
whose threshold is still higher. -/
theorem exists_value_gt (h : Admissible m n) (hr : r < overlapSuperRadius m n) :
    ∃ q ∈ rimSeeds m n, r < value m n q := by
  by_cases hr' : r < firstRadius m n
  · obtain ⟨q, hq, hq'⟩ := (isLeast_firstRadius h).1
    exact ⟨q, hq, hr'.trans_eq hq'.symm⟩
  have hne : (overlap r).Nonempty := by
    obtain ⟨p, hp, -⟩ := hasInfinite_overlap_iff_closedUnion.mpr
      ((hasInfinite_iff_firstRadius_le h).mpr (not_lt.mp hr'))
    exact ⟨p, hp⟩
  have hf : ∃ p ∈ overlap r, (orbit m n r r p).Finite := by
    by_contra! he
    exact hr.not_ge ((allInfinite_overlap_iff h).mp ⟨hne, he⟩)
  obtain ⟨p, hp, hfin⟩ := hf
  obtain ⟨q, hq, hm⟩ := exists_min_image _ entry hfin ⟨p, mem_orbit_self ..⟩
  have hle := (hm p (mem_orbit_self ..)).trans (entry_le_iff.mpr hp)
  refine ⟨q, fun x hx ↦ hm x ?_, lt_of_not_ge fun he ↦ ?_⟩
  · rw [← orbit_eq_of_mem hq]
    exact orbit_mono m n hle hle q hx
  · have hi := (infinite_iff h).mpr he
    rw [orbit_eq_of_mem hq] at hi
    exact hi hfin

/-- A supremum here does not require the rim seed set to be closed. -/
theorem isLUB_overlapSuperRadius (h : Admissible m n) :
    IsLUB (value m n '' rimSeeds m n) (overlapSuperRadius m n) := by
  constructor
  · rintro _ ⟨p, hp, rfl⟩
    exact value_le_overlapSuperRadius h (entry_le_iff.mp (entry_lt_overlapSuperRadius h hp).le)
  · intro r hr
    by_contra! hlt
    obtain ⟨q, hq, hq'⟩ := exists_value_gt h hlt
    exact hq'.not_ge (hr (mem_image_of_mem _ hq))

private theorem upper (h : Admissible m n) : overlapSuperRadius m n ∈
    upperBounds (entry '' rimSeeds m n) := by
  rintro _ ⟨p, hp, rfl⟩
  exact (entry_lt_overlapSuperRadius h hp).le

theorem radius_le (h : Admissible m n) : radius m n ≤ overlapSuperRadius m n := by
  obtain ⟨p, hp, -⟩ := (isLeast_firstRadius h).1
  exact csSup_le ⟨_, mem_image_of_mem _ hp⟩ (upper h)

theorem subset_lens (h : Admissible m n) : rimSeeds m n ⊆ overlap (radius m n) :=
  fun _ hp ↦ entry_le_iff.mp (le_csSup ⟨_, upper h⟩ (mem_image_of_mem _ hp))

/-- Any compact domain containing the rim seeds and contained in the overlap
at the universal threshold realizes both extrema. -/
theorem extrema (h : Admissible m n) {K : Set ℂ} (hc : IsCompact K)
    (hlo : rimSeeds m n ⊆ K) (hhi : K ⊆ overlap (overlapSuperRadius m n)) :
    IsLeast (value m n '' K) (firstRadius m n) ∧
      IsGreatest (value m n '' K) (overlapSuperRadius m n) := by
  obtain ⟨p, hp, he⟩ := (isLeast_firstRadius h).1
  obtain ⟨q, hq, hm⟩ := hc.exists_isMaxOn ⟨p, hlo hp⟩ (lipschitz_value h).continuous.continuousOn
  have hle : overlapSuperRadius m n ≤ value m n q := by
    apply (isLUB_overlapSuperRadius h).2
    rintro _ ⟨x, hx, rfl⟩
    exact hm (hlo hx)
  refine ⟨⟨⟨p, hlo hp, he⟩, ?_⟩, ⟨⟨q, hq, (value_le_overlapSuperRadius h (hhi hq)).antisymm hle⟩,
    ?_⟩⟩
  · rintro _ ⟨x, -, rfl⟩
    exact firstRadius_le_value h x
  · rintro _ ⟨x, hx, rfl⟩
    exact value_le_overlapSuperRadius h (hhi hx)

/-- The two extrema on a single fixed lens determine all three thresholds. -/
theorem thresholds (h : Admissible m n) :
    let V := value m n '' overlap (radius m n)
    IsLeast V (firstRadius m n) ∧ IsGreatest V (overlapSuperRadius m n) ∧
      superRadius m n = max 2 (overlapSuperRadius m n) := by
  have he := extrema h (isCompact_overlap _) (subset_lens h)
    (fun _ hp ↦ entry_le_iff.mp ((entry_le_iff.mpr hp).trans (radius_le h)))
  exact ⟨he.1, he.2, superRadius_eq_max_two_overlapSuperRadius h⟩

theorem closure_extrema (h : Admissible m n) :
    IsLeast (value m n '' closure (rimSeeds m n)) (firstRadius m n) ∧
      IsGreatest (value m n '' closure (rimSeeds m n)) (overlapSuperRadius m n) := by
  have hs := closure_minimal (subset_lens h) (isCompact_overlap _).isClosed
  exact extrema h ((isCompact_overlap _).of_isClosed_subset isClosed_closure hs) subset_closure
    (fun _ hp ↦ entry_le_iff.mp ((entry_le_iff.mpr (hs hp)).trans (radius_le h)))

end TDCSG.CriticalRadius.FixedLens

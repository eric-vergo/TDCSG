/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.MandatoryDetours
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Bases

/-!
# Localizing a critical switch ray near its split contacts

For a transcendental critical radius, any open cover of the split contacts of a given
switch ray has a finite subfamily through which another ray approaches the boundary.
The new ray uses only original centres near the boundary. Detours through a smaller
disk can introduce other centres, but preserve finiteness of the set of slice heights.
-/

public section

namespace TDCSG.CriticalRadius

open Complex Filter Metric Relation Set
open scoped Real Topology

/-- Choose subcritical radii tending to the critical radius so that the corresponding
disks contain progressively longer prefixes of a strict ray. -/
private theorem exists_prefix_radii {r : ℝ} {p : ℂ} {a : ℕ → ℂ} (ha : ∀ i, dist p (a i) < r) :
    ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 r) ∧ (∀ j, s j < r) ∧
      ∀ j i, i < j + 1 → dist p (a i) ≤ s j := by
  have h (j : ℕ) : ∃ t, r - 1 / (j + 1 : ℝ) ≤ t ∧ t < r ∧
      ∀ i, i < j + 1 → dist p (a i) ≤ t := by
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image (Finset.range (j + 1)) (fun i ↦ dist p (a i))
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    exact ⟨max (r - 1 / (j + 1 : ℝ)) (dist p (a k)), le_max_left _ _,
      max_lt (sub_lt_self _ (by positivity)) (ha _),
      fun i hi ↦ (hk i (Finset.mem_range.mpr hi)).trans (le_max_right _ _)⟩
  choose s hlo hhi hprefix using h
  refine ⟨s, ?_, hhi, hprefix⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlo (fun j ↦ (hhi j).le)
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := r)).sub tendsto_one_div_add_atTop_nhds_zero_nat

/-- For an increasing open cover of the split contacts of a strict ray, some detour
component is infinite. Otherwise the components give finite cuts with a split limit
outside the cover. -/
private theorem IsSwitchRay.exists_infinite_detour_reach {n : ℕ} {p : ℂ} {a c : ℕ → ℂ}
    (h : IsSwitchRay n (criticalRadius n) p a c) (ha : ∀ i, dist p (a i) < criticalRadius n)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n))
    {U : ℕ → Set ℂ} (hU : ∀ j, IsOpen (U j)) (hmono : Monotone U)
    (hsub : raySplitContacts n (criticalRadius n) p a c ⊆ ⋃ j, U j) :
    ∃ j, ∃ s < criticalRadius n,
      {v | ReflTransGen (detourStep n p s a (U j)) (a 0, c 0) v}.Infinite := by
  obtain ⟨s, hs, hlt, hprefix⟩ := exists_prefix_radii ha
  by_contra! hfin
  let P (j i : ℕ) := ReflTransGen (detourStep n p (s j) a (U j)) (a 0, c 0) (a i, c i)
  have hP (j : ℕ) : {i | P j i}.Finite :=
    (hfin j (s j) (hlt j)).preimage h.injective.injOn
  have hstart (j i : ℕ) (hi : i < j + 1) : P j i := by
    induction i with
    | zero => exact .refl
    | succ i ih =>
      have hi' := Nat.lt_trans (Nat.lt_succ_self _) hi
      exact (ih hi').tail ⟨⟨h.center i, Or.inl (hprefix j i hi')⟩,
        ⟨h.center (i + 1), Or.inl (hprefix j _ hi)⟩, h.step i⟩
  have hnext (j i : ℕ) (hi : P j i) (hv : detourVertex p (s j) a (U j) (a (i + 1), c (i + 1))) :
      P j (i + 1) := by
    refine hi.tail ⟨?_, hv, h.step i⟩
    rcases hi.cases_tail with he | ⟨_, -, he⟩
    · rw [he]
      exact ⟨h.center 0, Or.inl (hprefix j 0 (Nat.succ_pos _))⟩
    · exact he.2.1
  have hr : criticalRadius n ∉ TDCSG.Family.infiniteIsolationRadii n :=
    fun hr ↦ htr (TDCSG.Family.isAlgebraic_of_mem_infiniteIsolationRadii hr)
  refine (h.exists_raySplitContact_of_finite_cuts_of_monotone hr hs hP hstart
    ?_ hU hmono ?_).elim fun z hz ↦ hz.2 (hsub hz.1)
  · intro j i l hi hsi hsl hf
    exact hi.trans (detour_reach_of_reachableFrame (h.center i) (h.center l) hsi hsl hf)
  · intro j k hk hprev hnot
    have hbad : ¬ detourVertex p (s j) a (U j) (a k, c k) := by
      intro hv
      have he : k - 1 + 1 = k := by omega
      exact hnot (he ▸ hnext j (k - 1) hprev (he.symm ▸ hv))
    exact ⟨lt_of_not_ge fun hd ↦ hbad ⟨h.center k, Or.inl hd⟩,
      fun hu ↦ hbad ⟨h.center k, Or.inr ⟨mem_range_self k, hu⟩⟩⟩

/-- Some finite part of any open cover of the original split contacts suffices to
contain the offsets of another critical ray outside a smaller disk. In this region
each pulled-back centre also belongs to the original range. -/
theorem IsSwitchRay.exists_detour_ray_of_open_cover {n : ℕ} (hn : n ≠ 0) {p : ℂ}
    {a c : ℕ → ℂ} (h : IsSwitchRay n (criticalRadius n) p a c)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) {ι : Type*} {U : ι → Set ℂ}
    (hU : ∀ i, IsOpen (U i)) (hsub : raySplitContacts n (criticalRadius n) p a c ⊆ ⋃ i, U i) :
    ∃ (F : Set ι), F.Finite ∧ ∃ s < criticalRadius n, ∃ a' c' : ℕ → ℂ,
      IsSwitchRay n (criticalRadius n) p a' c' ∧ a' 0 ∈ range a ∧ (range a').Infinite ∧
      ∀ i, dist p (a' i) ≤ s ∨ a' i ∈ range a ∧ p - a' i ∈ ⋃ j ∈ F, U j := by
  -- Exhaust a countable subcover by finite open unions.
  obtain ⟨T, hT, he⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  let : Countable T := hT.to_subtype
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat T
  let F (j : ℕ) : Set ι := Subtype.val '' (g ⁻¹' Iic j)
  have hF (j : ℕ) : (F j).Finite := ((finite_Iic j).preimage hg.injOn).image _
  let W (j : ℕ) := ⋃ i ∈ F j, U i
  have hW (j : ℕ) : IsOpen (W j) := isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ hU i
  have hmono : Monotone W := by
    intro j k hjk z hz
    obtain ⟨i, ⟨t, ht, rfl⟩, hi⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨_, ⟨t, (show g t ≤ j from ht).trans hjk, rfl⟩, hi⟩
  have hWsub : raySplitContacts n (criticalRadius n) p a c ⊆ ⋃ j, W j := by
    rw [← he] at hsub
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hsub hz)
    let t : T := ⟨i, hi⟩
    exact mem_iUnion.mpr ⟨g t, mem_iUnion₂.mpr ⟨i, ⟨t, (show g t ≤ g t from le_rfl), rfl⟩, hzi⟩⟩
  -- Start on the strict tail, whose split contacts are also split contacts of the ray.
  obtain ⟨m, hm⟩ := h.exists_strict_tail
  let b (i : ℕ) := a (m + i)
  let d (i : ℕ) := c (m + i)
  have hb : IsSwitchRay n (criticalRadius n) p b d :=
    ⟨fun _ _ he ↦ Nat.add_left_cancel (h.injective he), fun i ↦ h.center (m + i),
      fun i ↦ h.active (m + i), fun i ↦ h.step (m + i)⟩
  have htail : raySplitContacts n (criticalRadius n) p b d ⊆ ⋃ j, W j := by
    refine Subset.trans ?_ hWsub
    rintro z ⟨hz, e, hlim, hsplit⟩
    refine ⟨hz, e, fun l ↦ closure_mono ?_ (hlim l), hsplit⟩
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨m + i, (show l ≤ i from hi).trans (Nat.le_add_left i m), rfl⟩
  obtain ⟨j, s, hs, hu⟩ := hb.exists_infinite_detour_reach
    (fun i ↦ hm _ (Nat.le_add_right _ _)) htr hW hmono htail
  obtain ⟨a', c', h', hzero, hinf, hkeep⟩ := hb.exists_detour_ray hn hs hu
  have hrange : range b ⊆ range a := by
    rintro _ ⟨i, rfl⟩
    exact mem_range_self (m + i)
  refine ⟨F j, hF j, s, hs, a', c', h', ?_, hinf, fun i ↦
    (hkeep i).imp_right fun hi ↦ ⟨hrange hi.1, hi.2⟩⟩
  exact hrange ⟨0, (congrArg Prod.fst hzero).symm⟩

/-- Near the boundary, a critical ray on finitely many parallel slices can be confined
to any open neighbourhood of its split contacts while retaining finitely many heights. -/
theorem IsSwitchRay.exists_switch_ray_of_isOpen_superset_raySplitContacts {n : ℕ} (hn : n ≠ 0)
    {p V : ℂ} {a c : ℕ → ℂ} (h : IsSwitchRay n (criticalRadius n) p a c)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite) (htr : ¬ IsAlgebraic ℚ (criticalRadius n))
    {U : Set ℂ} (hU : IsOpen U) (hsub : raySplitContacts n (criticalRadius n) p a c ⊆ U) :
    ∃ s < criticalRadius n, ∃ a' c' : ℕ → ℂ, IsSwitchRay n (criticalRadius n) p a' c' ∧
      a' 0 ∈ range a ∧ (range a').Infinite ∧ (range fun i ↦ ((a' i - p) / V).im).Finite ∧
      ∀ i, dist p (a' i) ≤ s ∨ a' i ∈ range a ∧ p - a' i ∈ U := by
  obtain ⟨F, -, s, hs, a', c', h', hzero, hinf, hkeep⟩ := h.exists_detour_ray_of_open_cover hn
    htr (U := fun _ : Unit ↦ U) (fun _ ↦ hU) (hsub.trans (subset_iUnion (fun _ : Unit ↦ U) ()))
  refine ⟨s, hs, a', c', h', hzero, hinf, h'.finite_heights_of_finite_heights_outside hn hs hf ?_,
    fun i ↦ (hkeep i).imp_right fun hi ↦ ⟨hi.1, iUnion₂_subset_iff.mpr (fun _ _ ↦ Subset.rfl) hi.2⟩⟩
  intro i hi
  obtain ⟨⟨j, hj⟩, -⟩ := (hkeep i).resolve_left hi.not_ge
  exact ⟨j, congrArg (fun z ↦ ((z - p) / V).im) hj⟩

end TDCSG.CriticalRadius

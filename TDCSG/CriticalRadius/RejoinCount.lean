/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.RayRejoin
public import TDCSG.CriticalRadius.UniqueBoundary
import TDCSG.CriticalRadius.CyclotomicSize

/-!
# Counting paths between two states in limits of a preferred switch ray

Every limiting block between fixed labelled states is determined by the set of
pulled-back boundary centers it visits. Their differences from the first center are
cyclotomic integers on a fixed circle. This gives finiteness at every radius, at
most four blocks at a transcendental radius and at most two under a width support
condition on parallel slices.
-/

@[expose] public section

open Complex Metric Set

namespace TDCSG.CriticalRadius

/-- Two limiting rays from one labelled state whose positive tails never
share a labelled state. -/
def HasDisjointSwitchLimits (a c : ℕ → ℂ) : Prop :=
  ∃ b d e : ℕ → ℂ, IsSwitchRayLimit a c b d ∧ IsSwitchRayLimit a c e d ∧ b 0 = e 0 ∧
    Disjoint (range fun i : ℕ ↦ (b (i + 1), d (i + 1)))
      (range fun i : ℕ ↦ (e (i + 1), d (i + 1)))

/-- All labelled paths from `u` to `v` occurring in limits of arbitrarily late shifts.
The lists include both endpoints. -/
def rejoinHistories (a c : ℕ → ℂ) (u v : ℂ × ℂ) : Set (List (ℂ × ℂ)) :=
  {w | ∃ (b d : ℕ → ℂ) (i m : ℕ), IsSwitchRayLimit a c b d ∧ (b i, d i) = u ∧
    (b (i + m), d (i + m)) = v ∧
    w = List.ofFn fun j : Fin (m + 1) ↦ (b (i + j), d (i + j))}

/-- The pulled-back centers on the boundary that occur in any limiting ray
containing `u`, regardless of the other endpoint. -/
def limitBoundaryCenters (a c : ℕ → ℂ) (p : ℂ) (r : ℝ) (u : ℂ × ℂ) : Set ℂ :=
  {z | dist p z = r ∧ ∃ (b d : ℕ → ℂ) (i j : ℕ),
    IsSwitchRayLimit a c b d ∧ (b i, d i) = u ∧ b j = z}

/-- The pulled-back boundary centers in a finite list of states. -/
def historyBoundary (p : ℂ) (r : ℝ) (w : List (ℂ × ℂ)) : Set ℂ :=
  {z | dist p z = r ∧ ∃ y ∈ w, y.1 = z}

variable {n : ℕ} {r : ℝ} {p V : ℂ} {a c : ℕ → ℂ} {u v : ℂ × ℂ}

private theorem IsSwitchRay.sub_of_mem_limitBoundaryCenters (h : IsSwitchRay n r p a c)
    (hn : n ≠ 0) {z : ℂ} (hz : z ∈ limitBoundaryCenters a c p r u) :
    z - u.1 ∈ {x | x ∈ cyclotomicField n ∧ IsIntegral ℤ x} ∩ sphere (p - u.1) r := by
  obtain ⟨hz, b, d, i, j, hl, rfl, rfl⟩ := hz
  have hb := hl.isSwitchRay hn h
  obtain ⟨w, hw, hi, -⟩ := cyclotomicSize_sub_of_switch hn hb.center hb.step
    (s := 0) (L := i + j) (Nat.zero_le j) (by omega) (Nat.zero_le i) (by omega)
  refine ⟨⟨hw ▸ w.property, hw ▸ hi.map ((cyclotomicField n).val.restrictScalars ℤ)⟩, ?_⟩
  rw [mem_sphere, dist_sub_right, dist_comm, hz]

/-- At any radius only finitely many boundary centers occur in limits through `u`. -/
theorem IsSwitchRay.finite_limitBoundaryCenters (h : IsSwitchRay n r p a c) (hn : n ≠ 0)
    (u : ℂ × ℂ) : (limitBoundaryCenters a c p r u).Finite := by
  exact Set.Finite.of_injOn (f := fun z ↦ z - u.1)
    (fun _ hz ↦ h.sub_of_mem_limitBoundaryCenters hn hz)
    (fun _ _ _ _ he ↦ sub_left_inj.mp he)
    (finite_cyclotomicIntegers_inter_sphere n (p - u.1) r)

/-- Three distinct boundary centers in limits through a shared state determine
the initial offset and the squared radius in the rotation field. -/
theorem IsSwitchRay.mem_cyclotomicField_of_two_lt_limitBoundaryCenters
    (h : IsSwitchRay n r p a c) (hn : n ≠ 0)
    (hcard : 2 < (limitBoundaryCenters a c p r u).ncard) :
    p - u.1 ∈ cyclotomicField n ∧ (r : ℂ) ^ 2 ∈ cyclotomicField n := by
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ :=
    (two_lt_ncard_iff (h.finite_limitBoundaryCenters hn u)).mp hcard
  have ha := h.sub_of_mem_limitBoundaryCenters hn hx
  have hb := h.sub_of_mem_limitBoundaryCenters hn hy
  have hc := h.sub_of_mem_limitBoundaryCenters hn hz
  have hp := center_mem_of_three_points (fun _ hu ↦ conj_mem_cyclotomicField hu)
    ha.1.1 hb.1.1 hc.1.1 (mt sub_left_inj.mp hxy) (mt sub_left_inj.mp hxz)
    (mt sub_left_inj.mp hyz) ha.2 hb.2 hc.2
  refine ⟨hp, ?_⟩
  have hsub := sub_mem ha.1.1 hp
  have hmul := mul_mem hsub (conj_mem_cyclotomicField hsub)
  rwa [Complex.mul_conj', ← dist_eq_norm, mem_sphere.mp ha.2] at hmul

/-- In a height class with at least three supported heights, limiting rays through
the same state have at most one pulled-back boundary center between them. -/
theorem IsSwitchRay.subsingleton_limitBoundaryCenters
    (h : IsSwitchRay n (criticalRadius n) p a c) (hn : n ≠ 0) (hV : ‖V‖ = 1)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
    {Y : ℝ} {S : Finset ℝ} {q : ℝ → ℚ} (hs : IsNormalizedWidthSupport (criticalRadius n) Y S q)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) (j : ℕ)
    (hY : IsAlgebraic ℚ (((a j - p) / V).im - Y)) (hcard : 3 ≤ S.card)
    (u : ℂ × ℂ) : (limitBoundaryCenters a c p (criticalRadius n) u).Subsingleton := by
  intro z hz w hw
  have hδ : IsAlgebraic ℚ (z - w) := by
    have hz' := (h.sub_of_mem_limitBoundaryCenters hn hz).1.1
    have hw' := (h.sub_of_mem_limitBoundaryCenters hn hw).1.1
    simpa only [sub_sub_sub_cancel_right] using isAlgebraic_of_mem_cyclotomicField (sub_mem hz' hw')
  obtain ⟨hz, b, d, _, l, hl, _, rfl⟩ := hz
  obtain ⟨k, hk⟩ := hl.heights_subset hf (mem_range_self l)
  have hVa := isAlgebraic_direction_of_parallel_slices hn hV h.infinite_range_pulledBack
    h.center h.step hf
  have hy : IsAlgebraic ℚ ((-(p - b l) / V).im - Y) := by
    rw [neg_sub, ← hk]
    simpa only [sub_add_sub_cancel] using
      (isAlgebraic_sub_slice_heights (p := p) hn hVa h.center h.step k j).add hY
  rw [dist_eq_norm] at hz
  apply sub_eq_zero.mp
  apply (IsNormalizedWidthSupport.norm_add_eq_iff_of_three_le_card hn h hV hf hs htr j hY
    hcard hz hy hδ).mp
  rw [sub_add_sub_cancel, ← dist_eq_norm, hw.1]

private theorem mem_historyBoundary_iff {b d : ℕ → ℂ} {i m : ℕ} {z : ℂ} :
    z ∈ historyBoundary p r (List.ofFn fun j : Fin (m + 1) ↦ (b (i + j), d (i + j))) ↔
      dist p z = r ∧ ∃ j ≤ m, b (i + j) = z := by
  unfold historyBoundary
  simp only [mem_ofPred_eq, List.mem_ofFn]
  constructor
  · rintro ⟨hz, y, ⟨j, rfl⟩, rfl⟩
    exact ⟨hz, j, Nat.le_of_lt_succ j.isLt, rfl⟩
  · rintro ⟨hz, j, hj, rfl⟩
    exact ⟨hz, _, ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩, rfl⟩

private theorem historyBoundary_mapsTo (a c : ℕ → ℂ) (p : ℂ) (r : ℝ) (u v : ℂ × ℂ) :
    MapsTo (historyBoundary p r) (rejoinHistories a c u v)
      (𝒫 (limitBoundaryCenters a c p r u)) := by
  rintro _ ⟨b, d, i, m, hl, hstart, _, rfl⟩
  rw [mem_powerset_iff]
  intro z hz
  obtain ⟨hz, j, _, hj⟩ := mem_historyBoundary_iff.mp hz
  exact ⟨hz, b, d, i, i + j, hl, hstart, hj⟩

namespace IsPreferredSwitchRay

variable {T : Set ℂ} {order : LinearOrder ℂ}

/-- For fixed endpoints the set of boundary centers determines the entire list of states. -/
theorem injOn_historyBoundary (h : IsPreferredSwitchRay n r p T order a c)
    (hn : n ≠ 0) (hT : IsSwitchRayRestriction T) (u v : ℂ × ℂ) :
    InjOn (historyBoundary p r) (rejoinHistories a c u v) := by
  rintro _ ⟨b, d, i, m, hb, hb₀, hb₁, rfl⟩ _ ⟨e, f, j, k, he, he₀, he₁, rfl⟩ heq
  have hbe (l : ℕ) (hl : l ≤ k) (hr : dist p (e (j + l)) = r) :
      ∃ t ≤ m, e (j + l) = b (i + t) := by
    have hz := (mem_historyBoundary_iff (d := f)).mpr ⟨hr, l, hl, rfl⟩
    rw [← heq, mem_historyBoundary_iff] at hz
    obtain ⟨t, ht, ht'⟩ := hz.2
    exact ⟨t, ht, ht'.symm⟩
  have heb (l : ℕ) (hl : l ≤ m) (hr : dist p (b (i + l)) = r) :
      ∃ t ≤ k, b (i + l) = e (j + t) := by
    have hz := (mem_historyBoundary_iff (d := d)).mpr ⟨hr, l, hl, rfl⟩
    rw [heq, mem_historyBoundary_iff] at hz
    obtain ⟨t, ht, ht'⟩ := hz.2
    exact ⟨t, ht, ht'.symm⟩
  obtain ⟨rfl, hsame⟩ := h.eq_of_rejoin_of_boundary_eq hn hT hb he (hb₀.trans he₀.symm)
    (hb₁.trans he₁.symm) hbe heb
  exact List.ofFn_inj.mpr (funext fun l ↦ hsame l (Nat.le_of_lt_succ l.isLt))

/-- A uniform bound on all rejoining histories from `u`, independent of the final state. -/
theorem encard_rejoinHistories_le (h : IsPreferredSwitchRay n r p T order a c)
    (hn : n ≠ 0) (hT : IsSwitchRayRestriction T) (u v : ℂ × ℂ) :
    (rejoinHistories a c u v).encard ≤ 2 ^ (limitBoundaryCenters a c p r u).ncard := by
  have hfin := h.toIsSwitchRay.finite_limitBoundaryCenters hn u
  have hle := encard_le_encard_of_injOn (historyBoundary_mapsTo a c p r u v)
    (h.injOn_historyBoundary hn hT u v)
  rwa [← hfin.powerset.cast_ncard_eq, ncard_powerset _ hfin, Nat.cast_pow, Nat.cast_ofNat] at hle

/-- At every radius the set of limiting paths between two fixed states is finite. -/
theorem finite_rejoinHistories (h : IsPreferredSwitchRay n r p T order a c)
    (hn : n ≠ 0) (hT : IsSwitchRayRestriction T) (u v : ℂ × ℂ) :
    (rejoinHistories a c u v).Finite := by
  exact Set.Finite.of_injOn (historyBoundary_mapsTo a c p r u v)
    (h.injOn_historyBoundary hn hT u v) (h.toIsSwitchRay.finite_limitBoundaryCenters hn u).powerset

/-- Five distinct histories force both the initial offset and the squared radius
to belong to the rotation field. -/
theorem mem_cyclotomicField_of_four_lt_encard_rejoinHistories
    (h : IsPreferredSwitchRay n r p T order a c) (hn : n ≠ 0) (hT : IsSwitchRayRestriction T)
    (hcard : 4 < (rejoinHistories a c u v).encard) :
    p - u.1 ∈ cyclotomicField n ∧ (r : ℂ) ^ 2 ∈ cyclotomicField n := by
  apply h.toIsSwitchRay.mem_cyclotomicField_of_two_lt_limitBoundaryCenters hn
  by_contra! hle
  apply hcard.not_ge
  calc
    _ ≤ 2 ^ (limitBoundaryCenters a c p r u).ncard := h.encard_rejoinHistories_le hn hT u v
    _ ≤ 2 ^ 2 := by gcongr; norm_num
    _ = 4 := by norm_num

/-- At a transcendental radius there are at most four histories. -/
theorem encard_rejoinHistories_le_four (h : IsPreferredSwitchRay n r p T order a c)
    (hn : n ≠ 0) (hT : IsSwitchRayRestriction T) (htr : Transcendental ℚ r) (u v : ℂ × ℂ) :
    (rejoinHistories a c u v).encard ≤ 4 := by
  by_contra! hcard
  have hsq := (h.mem_cyclotomicField_of_four_lt_encard_rejoinHistories hn hT hcard).2
  apply htr
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  apply (isAlgebraic_algebraMap_iff (R := ℚ) ofReal_injective).mp
  change IsAlgebraic ℚ ((r ^ 2 : ℝ) : ℂ)
  rw [Complex.ofReal_pow]
  exact isAlgebraic_of_mem_cyclotomicField hsq

/-- A normalized support of at least three heights leaves at most two histories. -/
theorem encard_rejoinHistories_le_two (h : IsPreferredSwitchRay n (criticalRadius n) p T order a c)
    (hn : n ≠ 0) (hT : IsSwitchRayRestriction T) (hV : ‖V‖ = 1)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
    {Y : ℝ} {S : Finset ℝ} {q : ℝ → ℚ} (hs : IsNormalizedWidthSupport (criticalRadius n) Y S q)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) (j : ℕ)
    (hY : IsAlgebraic ℚ (((a j - p) / V).im - Y)) (hcard : 3 ≤ S.card)
    (u v : ℂ × ℂ) : (rejoinHistories a c u v).encard ≤ 2 := by
  have hsub := h.toIsSwitchRay.subsingleton_limitBoundaryCenters hn hV hf hs htr j hY hcard u
  have hle := (ncard_le_one_iff hsub.finite).mpr (fun hx hy ↦ hsub hx hy)
  calc
    _ ≤ 2 ^ (limitBoundaryCenters a c p (criticalRadius n) u).ncard :=
      h.encard_rejoinHistories_le hn hT u v
    _ ≤ 2 ^ 1 := by gcongr; norm_num
    _ = 2 := by rw [pow_one]

private theorem strict_of_historyBoundary_eq_empty (h : IsPreferredSwitchRay n r p T order a c)
    (hn : n ≠ 0) {w : List (ℂ × ℂ)} (hw : w ∈ rejoinHistories a c u v)
    (hempty : historyBoundary p r w = ∅) :
    ∀ y ∈ w, dist p y.1 < r := by
  intro y hy
  have hle : dist p y.1 ≤ r := by
    obtain ⟨b, d, i, m, hl, _, _, rfl⟩ := hw
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    exact (hl.isSwitchRay hn h.toIsSwitchRay).active (i + j)
  exact lt_of_le_of_ne hle fun he ↦
    notMem_empty y.1 (hempty ▸ (show y.1 ∈ historyBoundary p r w from ⟨he, y, hy, rfl⟩))

/-- If two histories differ, exactly one visits the unique boundary center
and the other stays strictly inside the disk at every step. -/
theorem exists_strict_bypass_of_three_le_card
    (h : IsPreferredSwitchRay n (criticalRadius n) p T order a c)
    (hn : n ≠ 0) (hT : IsSwitchRayRestriction T) (hV : ‖V‖ = 1)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
    {Y : ℝ} {S : Finset ℝ} {q : ℝ → ℚ} (hs : IsNormalizedWidthSupport (criticalRadius n) Y S q)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) (j : ℕ)
    (hY : IsAlgebraic ℚ (((a j - p) / V).im - Y)) (hcard : 3 ≤ S.card)
    {w w' : List (ℂ × ℂ)} (hw : w ∈ rejoinHistories a c u v)
    (hw' : w' ∈ rejoinHistories a c u v) (hne : w ≠ w') :
    ∃ z, limitBoundaryCenters a c p (criticalRadius n) u = {z} ∧
      ((historyBoundary p (criticalRadius n) w = {z} ∧ ∀ y ∈ w', dist p y.1 < criticalRadius n) ∨
        (historyBoundary p (criticalRadius n) w' = {z} ∧
          ∀ y ∈ w, dist p y.1 < criticalRadius n)) := by
  have hsub := h.toIsSwitchRay.subsingleton_limitBoundaryCenters hn hV hf hs htr j hY hcard u
  have hmap := historyBoundary_mapsTo a c p (criticalRadius n) u v
  have hbw := (mem_powerset_iff _ _).mp (hmap hw)
  have hbw' := (mem_powerset_iff _ _).mp (hmap hw')
  have hdiff : historyBoundary p (criticalRadius n) w ≠ historyBoundary p (criticalRadius n) w' :=
    fun he ↦ hne (h.injOn_historyBoundary hn hT u v hw hw' he)
  rcases (historyBoundary p (criticalRadius n) w).eq_empty_or_nonempty with he | ⟨z, hz⟩
  · obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr (Ne.symm (he ▸ hdiff))
    exact ⟨z, hsub.eq_singleton_of_mem (hbw' hz), Or.inr
      ⟨(hsub.anti hbw').eq_singleton_of_mem hz, h.strict_of_historyBoundary_eq_empty hn hw he⟩⟩
  have he : historyBoundary p (criticalRadius n) w' = ∅ := by
    by_contra hne'
    obtain ⟨t, ht⟩ := nonempty_iff_ne_empty.mpr hne'
    apply hdiff
    rw [(hsub.anti hbw).eq_singleton_of_mem hz, (hsub.anti hbw').eq_singleton_of_mem ht,
      hsub (hbw hz) (hbw' ht)]
  exact ⟨z, hsub.eq_singleton_of_mem (hbw hz), Or.inl
    ⟨(hsub.anti hbw).eq_singleton_of_mem hz, h.strict_of_historyBoundary_eq_empty hn hw' he⟩⟩

end IsPreferredSwitchRay

end TDCSG.CriticalRadius

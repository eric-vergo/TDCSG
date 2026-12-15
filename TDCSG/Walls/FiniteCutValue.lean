/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.FiniteCutBasic

/-!
# The supremum of finite lower bounds

The one-sided value is the endpoint price capped by the source's infinitude threshold.
Allowing either side raises the cap to the larger of the two thresholds.
-/

@[expose] public section

open Set TDCSG.CriticalRadius TDCSG.Continuation
open scoped ENNReal

namespace TDCSG.Walls.FiniteCut

variable {n : ℕ} {r : ℝ} {x y : ℂ}

theorem Fence.le_seedThreshold (h : Fence n r x y) (hn : (infiniteRadii n).Nonempty) :
    r ≤ seedThreshold n x := by
  by_contra! hs
  have hp := (zero_lt_one.trans_le (one_le_criticalRadius hn)).trans_le
    ((isLeast_seedThreshold hn).2 (mem_range_self x))
  have hf := ((fence_iff (order_ne_zero_of_nonempty hn) (hp.trans hs)).mp h).1
  exact infinite_orbit_seedThreshold hn x (hf.subset fun _ hz ↦ ⟨_, hs, hz⟩)

theorem fence_of_lt_seedThreshold (hn : (infiniteRadii n).Nonempty) (hr : 0 < r)
    (hs : r < seedThreshold n x) (he : ENNReal.ofReal r ≤ (disks n).endpoint x y) :
    Fence n r x y := by
  refine (fence_iff_endpoint (order_ne_zero_of_nonempty hn) hr).mpr ⟨?_, he⟩
  exact (not_infinite.mp (mt (infinite_orbit_iff_seedThreshold_le hn).mp hs.not_ge)).subset
    (strictOrbit_subset_orbit _ _ _)

/-- The only possible exception to including the upper bound is at the seed threshold. -/
theorem fence_iff_threshold (hn : (infiniteRadii n).Nonempty) (hr : 0 < r) :
    Fence n r x y ↔ ENNReal.ofReal r ≤ (disks n).endpoint x y ∧ r ≤ seedThreshold n x ∧
      (r = seedThreshold n x → (strictOrbit n r x).Finite) := by
  have hn' := order_ne_zero_of_nonempty hn
  refine ⟨fun h ↦ ⟨h.le_endpoint, h.le_seedThreshold hn, fun _ ↦ ((fence_iff hn' hr).mp h).1⟩, ?_⟩
  rintro ⟨he, hs, hf⟩
  rcases hs.eq_or_lt with h | h
  · exact (fence_iff_endpoint hn' hr).mpr ⟨hf h, he⟩
  · exact fence_of_lt_seedThreshold hn hr h he

/-- Every positive radius strictly below a proposed extended value suffices for
a supremum lower bound, even for an infinite value. -/
private theorem le_iSup_radius {P : ℝ → Prop} {a : ℝ≥0∞}
    (h : ∀ r : ℝ, 0 < r → ENNReal.ofReal r < a → P r) :
    a ≤ ⨆ r : ℝ, ⨆ _ : P r, ENNReal.ofReal r := by
  apply le_of_forall_lt
  intro b hb
  obtain ⟨t, ht, ht'⟩ := exists_between hb
  have hfin := ht'.ne_top
  have hp := ENNReal.toReal_pos (zero_le.trans_lt ht).ne' hfin
  have he := ENNReal.ofReal_toReal hfin
  have hh := h t.toReal hp (he.trans_lt ht')
  exact ht.trans_le (he.ge.trans (le_iSup₂_of_le t.toReal hh le_rfl))

/-- One endpoint is designated as the root of the finite barrier. -/
theorem iSup_fence (hn : (infiniteRadii n).Nonempty) (x y : ℂ) :
    (⨆ r : ℝ, ⨆ _ : Fence n r x y, ENNReal.ofReal r) =
      min ((disks n).endpoint x y) (ENNReal.ofReal (seedThreshold n x)) := by
  refine le_antisymm (iSup₂_le fun _ h ↦ le_min h.le_endpoint
    (ENNReal.ofReal_le_ofReal (h.le_seedThreshold hn))) ?_
  apply le_iSup_radius
  intro r hr h
  obtain ⟨he, hs⟩ := lt_min_iff.mp h
  have hp := ENNReal.ofReal_pos.mp (zero_le.trans_lt hs)
  exact fence_of_lt_seedThreshold hn hr ((ENNReal.ofReal_lt_ofReal_iff hp).mp hs) he.le

/-- Taking the better of the two orientations caps the price at the larger threshold. -/
theorem iSup_either (hn : (infiniteRadii n).Nonempty) (x y : ℂ) :
    (⨆ r : ℝ, ⨆ _ : Fence n r x y ∨ Fence n r y x, ENNReal.ofReal r) =
      min ((disks n).endpoint x y)
        (ENNReal.ofReal (max (seedThreshold n x) (seedThreshold n y))) := by
  simp only [iSup_or, iSup_sup_eq, iSup_fence hn, (disks n).endpoint_comm y x,
    ENNReal.ofReal_max, min_max_distrib_left]

/-- When every group is finite there is no cap. This also covers unrelated endpoints. -/
theorem iSup_fence_of_empty (hn : n ≠ 0) (h : infiniteRadii n = ∅) (x y : ℂ) :
    (⨆ r : ℝ, ⨆ _ : Fence n r x y, ENNReal.ofReal r) = (disks n).endpoint x y := by
  refine le_antisymm (iSup₂_le fun _ hf ↦ hf.le_endpoint) ?_
  apply le_iSup_radius
  intro r hr he
  refine (fence_iff_endpoint hn hr).mpr ⟨?_, he.le⟩
  by_contra hf
  have hi := Infinite.mono (strictOrbit_subset_orbit _ _ _) hf
  exact Nonempty.ne_empty (show (infiniteRadii n).Nonempty from
    ⟨r, infinite_GG_of_infinite_orbit hi⟩) h

/-- A strict deficit needs two infinite closed components which remain separate
at a strictly larger radius. Conversely, any such interval forces a deficit. -/
theorem gap_iff (hn : (infiniteRadii n).Nonempty) :
    (⨆ s : ℝ, ⨆ _ : Fence n s x y ∨ Fence n s y x, ENNReal.ofReal s) <
      (disks n).endpoint x y ↔
    ∃ r s : ℝ, r < s ∧ (orbit n n r r x).Infinite ∧ (orbit n n r r y).Infinite ∧
      y ∉ orbit n n s s x := by
  let a := max (seedThreshold n x) (seedThreshold n y)
  have ha : 0 < a := (zero_lt_one.trans_le (one_le_criticalRadius hn)).trans_le
    (((isLeast_seedThreshold hn).2 (mem_range_self x)).trans (le_max_left _ _))
  rw [iSup_either hn, min_lt_iff, lt_self_iff_false, false_or]
  constructor
  · intro he
    have h := mt (endpoint_le_iff (x := x) (y := y) (order_ne_zero_of_nonempty hn) ha.le).mpr
      he.not_ge
    push Not at h
    obtain ⟨s, hs, hy⟩ := h
    exact ⟨a, s, hs, (infinite_orbit_iff_seedThreshold_le hn).mpr (le_max_left _ _),
      (infinite_orbit_iff_seedThreshold_le hn).mpr (le_max_right _ _), hy⟩
  · rintro ⟨r, s, hs, hx, hy, h⟩
    have hle : a ≤ r := max_le ((infinite_orbit_iff_seedThreshold_le hn).mp hx)
      ((infinite_orbit_iff_seedThreshold_le hn).mp hy)
    exact lt_of_not_ge fun he ↦ h
      ((endpoint_le_iff (order_ne_zero_of_nonempty hn) ha.le).mp he s (hle.trans_lt hs))

end TDCSG.Walls.FiniteCut

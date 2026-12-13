/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.Radius
public import TDCSG.CriticalRadius.SeedThreshold
import TDCSG.BoundaryContact
import TDCSG.Family.RepeatWord

/-!
# Attainment at a closed radius

A finite orbit has a uniform positive gap to every inactive letter. Therefore every
word active slightly above the radius is already active on the orbit at that radius.
A missed infimum can occur only at or above the seed threshold.
-/

@[expose] public section

open scoped ENNReal
open Metric TDCSG.CriticalRadius TDCSG.Family

namespace TDCSG.Continuation

variable {n : ℕ} {r s : ℝ} {x y : ℂ} {g f : ℂ → ℂ}

theorem Active.mono (ha : Active n r g x) (hrs : r ≤ s) : Active n s g x := by
  obtain ⟨w, he, hw⟩ := ha
  exact ⟨w, he, hw.mono hrs⟩

theorem Active.comp (hg : Active n r g x) (hf : Active n r f (g x)) :
    Active n r (f ∘ g) x := by
  obtain ⟨u, rfl, hu⟩ := hg
  obtain ⟨v, rfl, hv⟩ := hf
  exact ⟨u ++ v, funext (globalWord_append n u v), (wordValid_append_iff u v x).mpr ⟨hu, hv⟩⟩

theorem Active.exists_inverse (hg : Active n r g x) :
    ∃ f, Active n r f (g x) ∧ Function.LeftInverse f g ∧ Function.RightInverse f g := by
  obtain ⟨u, rfl, hu⟩ := hg
  refine ⟨_, ⟨_, rfl, wordValid_reverse_inverse hu⟩, globalWord_reverse_inverse n u, ?_⟩
  have hi := (disks n).isometry_run (u.reverse.map inverseLetter)
  rw [run_disks] at hi
  exact Function.LeftInverse.rightInverse_of_injective (globalWord_reverse_inverse n u) hi.injective

theorem Active.mem_orbit (hg : Active n r g x) : g x ∈ orbit n n r r x := by
  obtain ⟨w, rfl, hw⟩ := hg
  have he := applyWord_segment hw (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
  simp only [sub_self, mul_zero, add_zero] at he
  rw [← he]
  exact applyWord_mem_orbit _ (mem_orbit_self _ _ _ _ _)

theorem mem_orbit_iff_active (hn : n ≠ 0) :
    y ∈ orbit n n r r x ↔ ∃ g, Active n r g x ∧ g x = y := by
  constructor
  · rw [← image_reachableFrames_eq_orbit hn]
    rintro ⟨⟨u, b⟩, hf, he⟩
    exact ⟨_, (active_iff_reachableFrame hn).mpr hf, he⟩
  · rintro ⟨g, hg, rfl⟩
    exact hg.mem_orbit

theorem mem_strictOrbit_iff_radius_lt (hn : n ≠ 0) (hr : 0 < r) :
    y ∈ strictOrbit n r x ↔ ∃ g, radius n g x < ENNReal.ofReal r ∧ g x = y := by
  constructor
  · rintro ⟨s, hs, hy⟩
    obtain ⟨g, hg, he⟩ := (mem_orbit_iff_active hn).mp hy
    exact ⟨g, (radius_lt_iff hr).mpr ⟨s, hs, hg⟩, he⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨s, hs, ha⟩ := (radius_lt_iff hr).mp hg
    exact ⟨s, hs, ha.mem_orbit⟩

theorem active_of_radius_lt (hr : 0 < r) (h : radius n g x < ENNReal.ofReal r) :
    Active n r g x := by
  obtain ⟨s, hs, ha⟩ := (radius_lt_iff hr).mp h
  exact ha.mono hs.le

/-- Non-strict comparison with the infimum is equivalent to activity at every larger radius. -/
theorem radius_le_iff (hr : 0 ≤ r) :
    radius n g x ≤ ENNReal.ofReal r ↔ ∀ s > r, Active n s g x := by
  constructor
  · intro h s hs
    exact active_of_radius_lt (hr.trans_lt hs)
      (h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hr.trans_lt hs)).mpr hs))
  · intro h
    have ht := (h (r + 1) (by linarith)).radius_le.trans_lt ENNReal.ofReal_lt_top
    rw [← ENNReal.ofReal_toReal ht.ne, ENNReal.ofReal_le_ofReal_iff hr]
    apply le_of_forall_gt
    intro s hs
    obtain ⟨t, ht₁, ht₂⟩ := exists_between hs
    rw [← ENNReal.ofReal_lt_ofReal_iff (hr.trans_lt hs), ENNReal.ofReal_toReal ht.ne]
    exact (radius_lt_iff (hr.trans_lt hs)).mpr ⟨t, ht₂, h t ht₁⟩

/-- At equality, a closed witness exists exactly when some word achieves the cost. -/
theorem active_iff_attained (hr : 0 ≤ r) (he : radius n g x = ENNReal.ofReal r) :
    Active n r g x ↔ ∃ w, globalWord n w = g ∧ wordCost n w x = r := by
  constructor
  · rintro ⟨w, rfl, hw⟩
    refine ⟨w, rfl, ((wordCost_le_iff hr).mpr hw).antisymm ?_⟩
    exact (ENNReal.ofReal_le_ofReal_iff (wordCost_nonneg n w x)).mp
      (he.ge.trans (radius_le_wordCost n w x))
  · rintro ⟨w, rfl, hw⟩
    exact ⟨w, rfl, (wordCost_le_iff hr).mp hw.le⟩

/-- Stability holds simultaneously for all word lengths and all starting points in the orbit. -/
theorem exists_wordValid_gap_of_finite (hf : (orbit n n r r x).Finite) :
    ∃ δ > 0, ∀ s < r + δ, ∀ y ∈ orbit n n r r x, ∀ w,
      WordValid n s w y y → WordValid n r w y y := by
  obtain ⟨δ, hδ, hgap⟩ := exists_radius_add_le_dist_of_finite (r := r) hf
  refine ⟨δ, hδ, fun s hs y hy w ↦ ?_⟩
  induction w generalizing y with
  | nil => exact id
  | cons l w ih =>
    intro hw
    have hm : y ∈ closedBall l.center r := by
      rw [mem_closedBall]
      by_contra! h
      have hc : l.center ∈ ({leftCenter, rightCenter} : Set ℂ) := by
        cases l <;> simp [Letter.center]
      exact (hgap y hy l.center hc h).not_gt ((mem_closedBall.mp hw.1).trans_lt hs)
    refine ⟨hm, hm, ih _ ?_ hw.2.2⟩
    rw [← Letter.perm_apply_of_mem hm]
    exact apply_mem_orbit (l.perm_mem_GG n r) hy

theorem active_of_radius_le_of_finite (hr : 0 ≤ r) (hf : (orbit n n r r x).Finite)
    (h : radius n g x ≤ ENNReal.ofReal r) : Active n r g x := by
  obtain ⟨δ, hδ, hgap⟩ := exists_wordValid_gap_of_finite hf
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_add_of_pos_right r hδ)
  obtain ⟨w, he, hw⟩ := (radius_le_iff hr).mp h s hs
  exact ⟨w, he, hgap s hs' x (mem_orbit_self _ _ _ _ _) w hw⟩

theorem active_of_lt_seedThreshold (hn : (infiniteRadii n).Nonempty) (hr : 0 ≤ r)
    (hs : r < seedThreshold n x) (h : radius n g x ≤ ENNReal.ofReal r) : Active n r g x := by
  apply active_of_radius_le_of_finite hr _ h
  by_contra hf
  exact hs.not_ge ((infinite_orbit_iff_seedThreshold_le hn).mp hf)

theorem seedThreshold_eq_of_radius_lt (hn : (infiniteRadii n).Nonempty)
    (h : radius n g x < ENNReal.ofReal (seedThreshold n x)) :
    seedThreshold n (g x) = seedThreshold n x := by
  have hp := ENNReal.ofReal_pos.mp (zero_le.trans_lt h)
  exact seedThreshold_eq_of_mem_strictOrbit hn
    ((mem_strictOrbit_iff_radius_lt (order_ne_zero_of_nonempty hn) hp).mpr ⟨g, h, rfl⟩)

end TDCSG.Continuation

end

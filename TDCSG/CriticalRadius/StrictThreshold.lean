/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.BoundaryFreeOrbit

/-!
# Frame thresholds are strictly subcritical

Choose an infinite orbit disjoint from the boundary circles at the critical radius.
Every finite family of reachable affine frames at this seed persists at a smaller
radius. Thus the algebraic frame thresholds approach the critical radius strictly
from below, with arbitrarily late increases.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r : ℝ} {p : ℂ}

/-- If the orbit misses both boundary circles, every reachable frame persists at nearby
radii with the same seed. -/
theorem ReachableFrame.eventually_of_disjoint_diskBoundary {f : ℂ × ℂ}
    (hf : ReachableFrame n r p f) (hp : Disjoint (orbit n n r r p) (diskBoundary r)) :
    ∀ᶠ s in 𝓝 r, ReachableFrame n s p f := by
  induction hf with
  | one => exact Eventually.of_forall fun _ ↦ .one
  | @step u b c hf hc hmem ih =>
    have hlt : dist (u * p + b) c < r := by
      refine (mem_closedBall.1 hmem).lt_of_ne fun he ↦ ?_
      exact disjoint_left.1 hp hf.eval_mem_orbit (mem_diskBoundary_iff.2 ⟨c, hc, mem_sphere.2 he⟩)
    filter_upwards [ih, eventually_gt_nhds hlt] with s hs hs'
    exact hs.step hc (mem_closedBall.2 hs'.le)

/-- A finite family of frames of a boundary-free orbit persists at a common smaller radius. -/
theorem exists_lt_subset_reachableFrames_of_disjoint_diskBoundary
    (hp : Disjoint (orbit n n r r p) (diskBoundary r))
    {F : Set (ℂ × ℂ)} (hfin : F.Finite) (hF : F ⊆ reachableFrames n r p) :
    ∃ s < r, F ⊆ reachableFrames n s p := by
  have hevent : ∀ᶠ s in 𝓝 r, ∀ f ∈ F, ReachableFrame n s p f :=
    hfin.eventually_all.2 fun _ hf ↦ ReachableFrame.eventually_of_disjoint_diskBoundary (hF hf) hp
  have hlt : ∀ᶠ s in 𝓝[<] r, s < r := self_mem_nhdsWithin
  obtain ⟨s, hs, hsub⟩ := (hlt.and (hevent.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨s, hs, fun f hf ↦ hsub f hf⟩

/-- A seed with at least `k + 2` reachable frames gives an upper bound on the threshold. -/
theorem frameThreshold_le_of_mem {k : ℕ} (hr : r ∈ frameThresholdRadii n k) :
    frameThreshold n k ≤ r := by
  refine csInf_le ⟨0, ?_⟩ hr
  rintro s ⟨x, hx⟩
  by_contra! hs
  have hsub : reachableFrames n s x ⊆ {(1, 0)} := by
    intro f hf
    cases (show ReachableFrame n s x f from hf) with
    | one => rfl
    | step _ _ hm => exact (hs.not_ge (dist_nonneg.trans (mem_closedBall.1 hm))).elim
  exact hx.not_ge ((encard_le_encard hsub).trans (by simp))

/-- Every frame threshold is strictly less than the matching critical radius. -/
theorem frameThreshold_lt_criticalRadius (hn : (infiniteRadii n).Nonempty) (k : ℕ) :
    frameThreshold n k < criticalRadius n := by
  have hunc := uncountable_infinite_orbit_disjoint_diskBoundary
    (mem_infiniteRadii.1 (criticalRadius_mem_infiniteRadii hn))
  obtain ⟨x, hinf, hdisj⟩ := Set.Infinite.nonempty (mt Set.Finite.countable hunc)
  have hframes : (reachableFrames n (criticalRadius n) x).Infinite := by
    intro hfin
    apply hinf
    rw [← image_reachableFrames_eq_orbit (order_ne_zero_of_nonempty hn)]
    exact hfin.image _
  obtain ⟨F, hF, hcard⟩ := hframes.exists_subset_card_eq (k + 2)
  obtain ⟨s, hs, hsub⟩ :=
    exists_lt_subset_reachableFrames_of_disjoint_diskBoundary hdisj F.finite_toSet hF
  refine lt_of_le_of_lt (frameThreshold_le_of_mem ⟨x, ?_⟩) hs
  apply lt_of_lt_of_le _ (encard_le_encard hsub)
  rw [encard_coe_eq_coe_finsetCard, hcard]
  exact ENat.natCast_lt_natCast.2 (Nat.lt_succ_self (k + 1))

/-- After every index a strictly larger frame threshold occurs. -/
theorem exists_gt_frameThreshold (hn : (infiniteRadii n).Nonempty) (k : ℕ) :
    ∃ j > k, frameThreshold n k < frameThreshold n j := by
  have hlt := frameThreshold_lt_criticalRadius hn k
  rw [criticalRadius_eq_iSup_frameThreshold hn] at hlt
  obtain ⟨j, hj⟩ := exists_lt_of_lt_ciSup hlt
  exact ⟨j, lt_of_not_ge fun h ↦ hj.not_ge (monotone_frameThreshold hn h), hj⟩

end TDCSG.CriticalRadius

end

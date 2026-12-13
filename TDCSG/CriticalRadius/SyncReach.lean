/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.PreferredSwitch
public import TDCSG.CriticalRadius.SyncGenerators
import TDCSG.CriticalRadius.FrameThreshold
import TDCSG.CriticalRadius.LineWalk
import TDCSG.CriticalRadius.SplitTriangle
import TDCSG.ForMathlib.BoundedSteps
import TDCSG.ForMathlib.PreferredRay

/-!
# Switch paths realizing small block translations

Suppose small translations between matching blocks act on a patch by switch paths. For
each translation, assume that the paths use only finitely many offsets from their starts.
Choosing three short translations and their negatives gives infinitely many reachable
states in finitely many cosets of a subgroup with a proper integer height. A ray in this
restricted graph forces algebraicity at the critical radius.
-/

public section

open Relation Set

namespace TDCSG.CriticalRadius

variable {n L : ℕ} {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}

/-- An injective switch ray has nonzero order. -/
theorem IsSwitchRay.order_ne_zero (h : IsSwitchRay n r p a c) : n ≠ 0 :=
  order_ne_zero_of_nonempty ⟨r, infinite_GG_of_infinite_orbit h.infinite_orbit⟩

/-- Exchanging the copies of a block reverses their translation. -/
theorem IsSwitchBlockTranslation.neg {z : ℂ} (hz : IsSwitchBlockTranslation a c L z) :
    IsSwitchBlockTranslation a c L (-z) := by
  obtain ⟨i, j, h⟩ := hz
  exact ⟨j, i, fun t ht ↦ ⟨(h t ht).1.symm, by rw [← (h t ht).2, neg_sub]⟩⟩

private theorem SwitchWalk.restrictedAdj_mono {S T : Set ℂ} (h : S ⊆ T) :
    restrictedAdj n r p S ≤ restrictedAdj n r p T := by
  rintro u v ⟨⟨hu, hu'⟩, ⟨hv, hv'⟩, he⟩
  exact ⟨⟨h hu, hu'⟩, ⟨h hv, hv'⟩, he⟩

/-- Infinitely many states reachable inside finitely many cosets of a subgroup with
a proper integer height suffice to force algebraicity. -/
theorem isAlgebraic_criticalRadius_of_infinite_coset_component (hn : n ≠ 0)
    {H : AddSubgroup ℂ} (f : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |f z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {F : Set ℂ} (hF : F.Finite) {u : ℂ × ℂ}
    (hinf : {v | ReflTransGen (SwitchWalk.restrictedAdj n (criticalRadius n) p
      {s | ∃ b ∈ F, ∃ z : H, s = b + (z : ℂ)}) u v}.Infinite) :
    IsAlgebraic ℚ (criticalRadius n) := by
  obtain ⟨y, -, hinj, hy, -⟩ := Relation.exists_preferred_ray (fun _ _ ↦ (0 : ℕ))
    (fun v ↦ (SwitchWalk.finite_targets hn v).subset fun _ hw ↦ ⟨hw.2.1.2.2, hw.2.2⟩)
    hinf
  have h : IsSwitchRay n (criticalRadius n) p (fun i ↦ (y i).1) (fun i ↦ (y i).2) :=
    ⟨hinj, fun i ↦ (hy i).1.2.2, fun i ↦ (hy i).1.2.1, fun i ↦ (hy i).2.2⟩
  refine isAlgebraic_criticalRadius_of_finite_coset_cover hn hF.toFinset H f hproper
    h.infinite_range_pulledBack ?_ h.center h.active h.step
  intro i
  obtain ⟨b, hb, hz⟩ := (hy i).1.1
  exact ⟨b, hF.mem_toFinset.mpr hb, hz⟩

/-- Suppose every sufficiently small translation of a matching block of a fixed length
can be followed from each point of a patch, preserving membership in the underlying set.
If each translation uses a finite set of path offsets independent of the starting point,
the critical radius is algebraic. -/
theorem IsSwitchRay.isAlgebraic_of_local_block_paths
    (h : IsSwitchRay n (criticalRadius n) p a c) {K : Set ℂ} {x : ℂ} {η : ℝ}
    (hx : x ∈ K) (hη : 0 < η)
    (hpaths : ∀ z : ℂ, ‖z‖ < η → IsSwitchBlockTranslation a c L z →
      ∃ F : Set ℂ, F.Finite ∧ ∀ y ∈ K, dist y x < η → y + z ∈ K ∧
        ReflTransGen (SwitchWalk.restrictedAdj n (criticalRadius n) p ((fun d ↦ y + d) '' F))
          (y, c 0) (y + z, c 0)) :
    IsAlgebraic ℚ (criticalRadius n) := by
  classical
  obtain ⟨v, w, d, α, β, hcoord, horder, hsmall, hblock, H, f, hp, hv, hw, hd⟩ :=
    h.exists_small_sync_generators_of_block h.order_ne_zero L hη
  let D := ⋃ u ∈ ({v, w, d} : Set ℂ), ({u, -u} : Set ℂ)
  have hD : D.Finite :=
    (((finite_singleton d).insert w).insert v).biUnion fun u _ ↦
      (finite_singleton (-u)).insert u
  have hsteps (z : ℂ) (hz : z ∈ D) : z ∈ H ∧ ‖z‖ < η ∧ IsSwitchBlockTranslation a c L z := by
    obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.mp hz
    have hmem : u ∈ H := insert_subset hv (pair_subset_iff.mpr ⟨hw, hd⟩) hu
    have hnorm : ‖u‖ < η := by
      rcases hu with he | he | he <;> rw [he] <;>
        linarith only [hsmall, norm_nonneg v, norm_nonneg w, norm_nonneg d]
    rcases hzu with he | he <;> rw [he]
    · exact ⟨hmem, hnorm, hblock u hu⟩
    · exact ⟨H.neg_mem hmem, by rwa [norm_neg], (hblock u hu).neg⟩
  choose! F hF hmove using fun z hz ↦ hpaths z (hsteps z hz).2.1 (hsteps z hz).2.2
  -- The intermediate centres of every path belong to the same finite union of cosets.
  let A := (fun b ↦ x + b) '' (⋃ z ∈ D, F z)
  have hA : A.Finite := (hD.biUnion hF).image _
  let S := {s | ∃ b ∈ A, ∃ z : H, s = b + (z : ℂ)}
  let E := SwitchWalk.restrictedAdj n (criticalRadius n) p S
  let P := {u : ℂ | u ∈ H ∧ x + u ∈ K ∧ ReflTransGen E (x, c 0) (x + u, c 0)}
  have hzero : 0 ∈ P := by
    simp only [P, mem_ofPred_eq, add_zero]
    exact ⟨H.zero_mem, hx, .refl⟩
  have hclosed (z : ℂ) (hz : z ∈ D) (u : ℂ) (hu : ‖u‖ ≤ ‖v‖ + ‖w‖ + ‖d‖)
      (hm : u ∈ P) : u + z ∈ P := by
    have hdist : dist (x + u) x < η := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact hu.trans_lt hsmall
    obtain ⟨hK, hpath⟩ := hmove z hz _ hm.2.1 hdist
    have hsub : (fun b ↦ x + u + b) '' F z ⊆ S := by
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨x + b, mem_image_of_mem _ (mem_iUnion₂.mpr ⟨z, hz, hb⟩), ⟨u, hm.1⟩,
        add_right_comm x u b⟩
    rw [add_assoc] at hK hpath
    exact ⟨H.add_mem hm.1 (hsteps z hz).1, hK, hm.2.2.trans
      (ReflTransGen.mono (SwitchWalk.restrictedAdj_mono hsub) _ _ hpath)⟩
  have hinf := infinite_of_bounded_steps hcoord horder hzero (by
    intro u hu y hy hyu
    refine ⟨hclosed u (mem_iUnion₂.mpr ⟨u, hu, by simp⟩) y hy, fun hm ↦ ?_⟩
    simpa only [add_neg_cancel_right] using
      hclosed (-u) (mem_iUnion₂.mpr ⟨u, hu, by simp⟩) _ hyu hm)
  refine isAlgebraic_criticalRadius_of_infinite_coset_component (p := p) (u := (x, c 0))
    h.order_ne_zero f hp hA ?_
  have hinj : Function.Injective (fun u : ℂ ↦ (x + u, c 0)) :=
    fun _ _ he ↦ add_left_cancel (Prod.mk.inj he).1
  refine (hinf.image hinj.injOn).mono ?_
  rintro _ ⟨u, hu, rfl⟩
  exact hu.1.2.2

end TDCSG.CriticalRadius

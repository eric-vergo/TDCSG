/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.MinimalStrict
public import TDCSG.Family.FrameReturnTube

/-!
# Strict orbit closures from small frame shifts

A seed and any limit of its orbit have the same strict orbit closure at every larger radius.
If arbitrarily short independent shifts are available at every larger radius, this equality
holds throughout the open tube about the orbit limits.
-/

public section

open Complex Metric Set TDCSG.Family

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r s : ℝ} {x y p : ℂ}

/-- A path to a nearby endpoint can be traversed backwards from its limit at any
larger radius, with no increase in the approximation error. -/
theorem mem_closure_orbit_symm_of_lt (hn : n ≠ 0) (hrs : r < s)
    (hx : x ∈ closure (orbit n n r r p)) : p ∈ closure (orbit n n s s x) := by
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp hx _ (lt_min hε (sub_pos.mpr hrs))
  obtain ⟨hε', hs⟩ := lt_min_iff.mp hd
  have hp : p ∈ orbit n n r r z := (orbit_eq_of_mem hz).symm ▸ mem_orbit_self _ _ _ _ _
  rw [← image_reachableFrames_eq_orbit hn] at hp
  obtain ⟨⟨α, b⟩, hf, rfl⟩ := hp
  change ReachableFrame n r z (α, b) at hf
  refine ⟨α * x + b, (hf.of_dist_le hs.le).eval_mem_orbit, ?_⟩
  change dist (α * z + b) (α * x + b) < ε
  rwa [dist_comm, dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub, norm_mul,
    norm_eq_one_of_pow_eq_one (hf.pow_fst_eq_one hn) hn, one_mul, ← dist_eq_norm]

/-- A limit of the full orbit has the same strict orbit closure as the original seed
at every larger radius. -/
theorem closure_strictOrbit_eq_of_mem_closure_orbit (hn : n ≠ 0) (hrs : r < s)
    (hx : x ∈ closure (orbit n n r r p)) :
    closure (strictOrbit n s x) = closure (strictOrbit n s p) := by
  have hsub {u v : ℂ} {t : ℝ} (ht : t < s) (hu : u ∈ closure (orbit n n t t v)) :
      closure (strictOrbit n s u) ⊆ closure (strictOrbit n s v) :=
    closure_minimal (strictOrbit_subset_of_mem_closure (K := strictOrbit n s v) hn
      (fun _ hz ↦ (strictOrbit_eq_of_mem hz).subset)
      (closure_mono (show orbit n n t t v ⊆ strictOrbit n s v from
        fun _ hz ↦ ⟨t, ht, hz⟩) hu)) isClosed_closure
  obtain ⟨t, hrt, hts⟩ := exists_between hrs
  exact (hsub hrs hx).antisymm (hsub hts (mem_closure_orbit_symm_of_lt hn hrt hx))

/-- If independent short shifts exist at every larger radius, all seeds in the open
tube around the orbit limits have the same strict orbit closure. -/
theorem closure_strictOrbit_eq_of_forall_gt_hasSmallFrameBasis (hn : n ≠ 0)
    (h : ∀ t > r, HasSmallFrameBasis n t p) (hy : ∀ t > r, y ∈ closure (orbit n n t t p))
    (hx : x ∈ ball y (s - r)) : closure (strictOrbit n s x) = closure (strictOrbit n s p) := by
  obtain ⟨t, ht, hts⟩ := exists_between (show dist x y + r < s from lt_sub_iff_add_lt.mp hx)
  exact closure_strictOrbit_eq_of_mem_closure_orbit hn hts
    (closedBall_subset_closure_orbit_of_forall_gt_hasSmallFrameBasis hn h hy
      (by linarith [dist_nonneg (x := x) (y := y)])
      (mem_closedBall.mpr (lt_sub_iff_add_lt.mpr ht).le))

/-- The strict orbit closure contains the closed tube of the full radius increment. -/
theorem closedBall_subset_closure_strictOrbit_of_forall_gt_hasSmallFrameBasis (hn : n ≠ 0)
    (h : ∀ t > r, HasSmallFrameBasis n t p) (hy : ∀ t > r, y ∈ closure (orbit n n t t p))
    (hrs : r < s) : closedBall y (s - r) ⊆ closure (strictOrbit n s p) := by
  rw [← closure_ball y (sub_pos.mpr hrs).ne']
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
  rw [← closure_strictOrbit_eq_of_forall_gt_hasSmallFrameBasis hn h hy hx]
  exact subset_closure (mem_strictOrbit_self n s x)

end TDCSG.CriticalRadius

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.GermDomain
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Fullness and uniform local extension

A strict motion with label `g` can extend only where the source and image both belong
to the open union. Fullness on connected pieces of this overlap is equivalent to
relative closedness there and to uniform local extension at every pair of points.
-/

@[expose] public section

open Metric Set Filter Topology TDCSG.Supercritical

namespace TDCSG.Continuation

/-- On a connected subset of the possible overlap, one realization suffices. -/
def Full (n : ℕ) (r : ℝ) : Prop :=
  ∀ g, ∀ U ⊆ openUnion r ∩ g ⁻¹' openUnion r, IsPreconnected U →
    (U ∩ strictDomain n r g).Nonempty → U ⊆ strictDomain n r g

/-- The source and target neighborhoods work simultaneously for all motion labels.
The realizing word may depend on the point in the source neighborhood. -/
def Complete (n : ℕ) (r : ℝ) : Prop :=
  ∀ x ∈ openUnion r, ∀ y ∈ openUnion r, ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y,
    ∀ g, ∀ z ∈ U ∩ strictDomain n r g, g z ∈ V → U ⊆ strictDomain n r g

variable {n : ℕ} {r : ℝ}

theorem Full.complete (h : Full n r) : Complete n r := by
  intro x hx y hy
  have ho : IsOpen (openUnion r) := isOpen_ball.union isOpen_ball
  obtain ⟨a, ha, h₁⟩ := isOpen_iff.mp ho x hx
  obtain ⟨b, hb, h₂⟩ := isOpen_iff.mp ho y hy
  let d := min a (b / 3)
  have hd : 0 < d := lt_min ha (by positivity)
  refine ⟨ball x d, ball_mem_nhds _ hd, ball y d, ball_mem_nhds _ hd, ?_⟩
  rintro g z ⟨hz, hz'⟩ hg
  have hi := isometry_of_strictDomain ⟨z, hz'⟩
  refine h g _ ?_ (convex_ball x d).isPreconnected ⟨z, hz, hz'⟩
  intro w hw
  refine ⟨h₁ (ball_subset_ball (min_le_left _ _) hw), h₂ (mem_ball.mpr ?_)⟩
  rw [mem_ball] at hz hg hw
  linarith [dist_triangle (g w) (g z) y, hi.dist_eq w z, dist_triangle w x z,
    dist_comm x z, show d ≤ b / 3 from min_le_right _ _]

theorem Complete.closure_inter_subset (h : Complete n r) (g : ℂ → ℂ) :
    closure (strictDomain n r g) ∩ (openUnion r ∩ g ⁻¹' openUnion r) ⊆ strictDomain n r g := by
  rintro x ⟨hx, h₁, h₂⟩
  obtain ⟨U, hu, V, hv, he⟩ := h x h₁ (g x) h₂
  have hn : (strictDomain n r g).Nonempty := (mem_closure_iff_nhds.mp hx univ univ_mem).mono
    inter_subset_right
  have hc := (isometry_of_strictDomain hn).continuous.continuousAt (x := x)
  obtain ⟨z, ⟨hz, hzv⟩, hz'⟩ :=
    mem_closure_iff_nhds.mp hx (U ∩ g ⁻¹' V) (inter_mem hu (hc.preimage_mem_nhds hv))
  exact he g z ⟨hz, hz'⟩ hzv (mem_of_mem_nhds hu)

theorem full_iff_closure_inter_subset (hr : 0 < r) :
    Full n r ↔ ∀ g, closure (strictDomain n r g) ∩ (openUnion r ∩ g ⁻¹' openUnion r) ⊆
      strictDomain n r g := by
  refine ⟨fun h ↦ h.complete.closure_inter_subset, ?_⟩
  intro h g U hu hc hn
  exact hc.subset_of_closure_inter_subset (isOpen_strictDomain n hr g) hn
    ((inter_subset_inter_right _ hu).trans (h g))

theorem full_iff_complete (hr : 0 < r) : Full n r ↔ Complete n r :=
  ⟨Full.complete, fun h ↦ (full_iff_closure_inter_subset hr).mpr h.closure_inter_subset⟩

end TDCSG.Continuation

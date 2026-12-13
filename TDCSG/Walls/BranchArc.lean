/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.BranchExceptions

/-!
# Two branches along a regular arc

On a connected part of a circle avoiding crossings, every other centre has
constant strict sign. One history therefore works throughout the inner side
including the boundary, and one throughout the outer side, locally along the
entire arc. At positive radius both are incident. Their affine values decide
continuity, with at most one exception to uniform behaviour along the arc.
-/

@[expose] public section

open Set Metric Filter Topology

namespace TDCSG.Exterior.Branch

noncomputable section

variable {n : ℕ} {r : ℝ} {w : List Letter} {x c : ℂ} {s : Set ℂ} {i o m : List Bool}

private theorem cell_of_signs {p : ℂ → Prop} (hm : m ∈ masks w)
    (ht : Matches p (tests n [] w m)) (hs : ∀ a ∈ centres n w, p a ↔ r < dist x a) :
    x ∈ cell n r w m :=
  fun d hd ↦ (ht d hd).trans (hs d.1 (mem_centres hm hd))

private theorem stable (h : dist x c ≠ r) :
    ∀ᶠ z in 𝓝 x, r < dist x c ↔ r < dist z c := by
  rcases h.lt_or_gt with hl | hg
  · filter_upwards [(isOpen_lt (continuous_id.dist continuous_const)
      continuous_const).mem_nhds hl] with z hz
    exact iff_of_false hl.not_gt (not_lt_of_ge (le_of_lt hz))
  · filter_upwards [(isOpen_lt continuous_const
      (continuous_id.dist continuous_const)).mem_nhds hg] with z hz
    exact iff_of_true hg hz

/-- Away from the arrangement the action locally equals one affine motion. -/
theorem off_walls (hx : ∀ c ∈ centres n w, dist x c ≠ r) :
    ∃ m ∈ masks w, ∀ᶠ z in 𝓝 x, z ∈ cell n r w m := by
  obtain ⟨m, ⟨hm, ht⟩, _⟩ := partition n r w x
  refine ⟨m, hm, ?_⟩
  have hs : ∀ᶠ z in 𝓝 x, ∀ c ∈ centres n w, r < dist x c ↔ r < dist z c :=
    (finite_centres n w).eventually_all.mpr fun c hc ↦ stable (hx c hc)
  exact hs.mono fun _ hz ↦ cell_of_signs (p := fun a ↦ r < dist x a) hm ht hz

theorem continuousAt_off_walls (hx : ∀ c ∈ centres n w, dist x c ≠ r) :
    ContinuousAt (run n r w) x := by
  obtain ⟨m, hm, ht⟩ := off_walls hx
  apply (isometry_global n (kept [] w m)).continuous.continuousAt.congr
  exact ht.mono fun _ hz ↦ (run_eq hm hz).symm

/-- Local histories on both sides. The boundary follows the inner history. -/
def Sides (n : ℕ) (r : ℝ) (w : List Letter) (c x : ℂ) (i o : List Bool) : Prop :=
  ∀ᶠ z in 𝓝 x, (dist z c ≤ r → z ∈ cell n r w i) ∧
    (r < dist z c → z ∈ cell n r w o)

private theorem same_sign {a y : ℂ} (hs : IsPreconnected s) (hx : x ∈ s) (hy : y ∈ s)
    (ha : ∀ z ∈ s, dist z a ≠ r) : r < dist x a ↔ r < dist y a := by
  have ht : s ⊆ {z | dist z a < r} ∨ s ⊆ {z | r < dist z a} :=
    hs.subset_or_subset (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
      (isOpen_lt continuous_const (continuous_id.dist continuous_const))
      (disjoint_left.mpr fun z h₁ h₂ ↦ lt_asymm (show dist z a < r from h₁) h₂)
      fun z hz ↦ (ha z hz).lt_or_gt
  rcases ht with h | h
  · exact iff_of_false (not_lt_of_ge (le_of_lt (h hx))) (not_lt_of_ge (le_of_lt (h hy)))
  · exact iff_of_true (h hx) (h hy)

/-- One pair of masks works along any connected portion avoiding crossings.
The pair need not consist of different masks. -/
theorem arc_masks (hc : c ∈ centres n w) (hs : IsConnected s)
    (hsph : s ⊆ sphere c r) (hreg : Disjoint s (crossings n r w)) :
    ∃ i ∈ masks w, ∃ o ∈ masks w, ∀ x ∈ s, Sides n r w c x i o := by
  obtain ⟨y, hy⟩ := hs.nonempty
  obtain ⟨i, ⟨hi, hti⟩, _⟩ := unique_mask n (fun a ↦ r < dist y a) [] w
  obtain ⟨o, ⟨ho, hto⟩, _⟩ := unique_mask n (fun a ↦ a = c ∨ r < dist y a) [] w
  refine ⟨i, hi, o, ho, fun x hx ↦ ?_⟩
  have hf : ∀ᶠ z in 𝓝 x, ∀ a ∈ centres n w, a ≠ c → (r < dist y a ↔ r < dist z a) := by
    apply (finite_centres n w).eventually_all.mpr
    intro a ha
    by_cases he : a = c
    · exact Eventually.of_forall fun _ h ↦ (h he).elim
    have hn : ∀ z ∈ s, dist z a ≠ r := by
      intro z hz hd
      apply disjoint_left.mp hreg hz
      exact mem_biUnion hc (mem_biUnion (show a ∈ centres n w \ {c} from ⟨ha, he⟩)
        ⟨hsph hz, mem_sphere.mpr hd⟩)
    exact (stable (hn x hx)).mono fun _ hz _ ↦ (same_sign hs.isPreconnected hy hx hn).trans hz
  filter_upwards [hf] with z hz
  constructor
  · intro hl
    apply cell_of_signs hi hti
    intro a ha
    by_cases he : a = c
    · subst a
      exact iff_of_false (not_lt.mpr (mem_sphere.mp (hsph hy)).le) (not_lt.mpr hl)
    exact hz a ha he
  · intro hg
    apply cell_of_signs ho hto
    intro a ha
    by_cases he : a = c
    · subst a
      exact iff_of_true (.inl rfl) hg
    simpa only [he, false_or] using hz a ha he

/-- The incident histories are exactly these two, even when many tests pull
back to this one circle. -/
theorem Sides.incident (h : Sides n r w c x i o) (hr : 0 < r) (hx : x ∈ sphere c r)
    (hi : i ∈ masks w) (ho : o ∈ masks w) (hm : m ∈ masks w) :
    x ∈ closure (cell n r w m) ↔ m = i ∨ m = o := by
  constructor
  · intro hcl
    obtain ⟨z, hz, h₁, h₂⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually h).exists
    have hu := partition n r w z
    rcases le_or_gt (dist z c) r with hl | hg
    · exact .inl (hu.unique ⟨hm, hz⟩ ⟨hi, h₁ hl⟩)
    · exact .inr (hu.unique ⟨hm, hz⟩ ⟨ho, h₂ hg⟩)
  · rintro (rfl | rfl)
    · exact subset_closure (h.self_of_nhds.1 (mem_sphere.mp hx).le)
    · have hf : x ∈ frontier (closedBall c r)ᶜ := by
        rwa [frontier_compl, frontier_closedBall _ hr.ne']
      apply mem_closure_iff_frequently.mpr
      exact ((mem_closure_iff_frequently.mp hf.1).and_eventually h).mono
        fun _ hz ↦ hz.2.2 (lt_of_not_ge fun he ↦ hz.1 (mem_closedBall.mpr he))

theorem Sides.continuousAt_iff (h : Sides n r w c x i o) (hr : 0 < r)
    (hx : x ∈ sphere c r) (hi : i ∈ masks w) (ho : o ∈ masks w) :
    ContinuousAt (run n r w) x ↔
      globalWord n (kept [] w o) x = globalWord n (kept [] w i) x := by
  rw [Branch.continuousAt_iff, run_eq hi (h.self_of_nhds.1 (mem_sphere.mp hx).le)]
  constructor
  · exact fun ht ↦ ht o ho ((h.incident hr hx hi ho ho).mpr (.inr rfl))
  · intro he m hm hcl
    rcases (h.incident hr hx hi ho hm).mp hcl with rfl | rfl
    · rfl
    · exact he

/-- Along an arc without crossings either every point is continuous or at most
one is. The exceptional point, if present, lies in the finite coincidence set. -/
theorem arc_dichotomy (hr : 0 < r) (hc : c ∈ centres n w) (hs : IsConnected s)
    (hsph : s ⊆ sphere c r) (hreg : Disjoint s (crossings n r w)) :
    (∀ x ∈ s, ContinuousAt (run n r w) x) ∨
      (s ∩ {x | ContinuousAt (run n r w) x}).Subsingleton ∧
      s ∩ {x | ContinuousAt (run n r w) x} ⊆ coincidences n w := by
  obtain ⟨i, hi, o, ho, ht⟩ := arc_masks hc hs hsph hreg
  have he := fun x hx ↦ (ht x hx).continuousAt_iff hr (hsph hx) hi ho
  by_cases h : globalWord n (kept [] w o) = globalWord n (kept [] w i)
  · exact .inl fun x hx ↦ (he x hx).mpr (congrFun h x)
  right
  constructor
  · intro x hx y hy
    exact coincidence_subsingleton n (kept [] w o) (kept [] w i)
      ⟨h, (he x hx.1).mp hx.2⟩ ⟨h, (he y hy.1).mp hy.2⟩
  · exact fun x hx ↦ mem_biUnion ho (mem_biUnion hi ⟨h, (he x hx.1).mp hx.2⟩)

/-- Away from both finite exceptional sets, a single comparison of affine
motions decides the status of the whole arc. -/
theorem arc_criterion (hr : 0 < r) (hc : c ∈ centres n w) (hs : IsConnected s)
    (hsph : s ⊆ sphere c r) (hreg : Disjoint s (crossings n r w ∪ coincidences n w)) :
    ∃ i ∈ masks w, ∃ o ∈ masks w, ∀ x ∈ s, Sides n r w c x i o ∧
      (ContinuousAt (run n r w) x ↔
        globalWord n (kept [] w o) = globalWord n (kept [] w i)) := by
  obtain ⟨i, hi, o, ho, ht⟩ := arc_masks hc hs hsph (hreg.mono_right subset_union_left)
  refine ⟨i, hi, o, ho, fun x hx ↦ ⟨ht x hx, ?_⟩⟩
  rw [(ht x hx).continuousAt_iff hr (hsph hx) hi ho]
  exact ⟨eq_of_not_coincidence ho hi (fun h ↦ disjoint_left.mp hreg hx (.inr h)),
    fun h ↦ congrFun h x⟩

end

end TDCSG.Exterior.Branch

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalClosure
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.LinearAlgebra.Countable
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith

/-!
# One-sided germs of interval components

A one-sided germ keeps the vertices and edges that survive every sufficiently small
translation in the specified direction. A finite germ component is the translate of the
whole closed-window component throughout a small one-sided neighborhood of its root.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalSystem

open Filter Metric Relation Set
open scoped Topology

variable {ι κ : Type*} (G : IntervalSystem ι κ)

/-- The filter of small translations to the right or left, according to `positive`. -/
def germFilter (positive : Bool) : Filter ℝ :=
  if positive then 𝓝[>] 0 else 𝓝[<] 0

/-- The right germ closes the lower endpoint, and the left germ closes the upper endpoint. -/
def GermActive (positive : Bool) (t : ℝ) (v : ι × ℝ) : Prop :=
  if positive then G.lo v.1 + t ≤ v.2 ∧ v.2 < G.hi v.1 - t
  else G.lo v.1 + t < v.2 ∧ v.2 ≤ G.hi v.1 - t

/-- Edge occurrences whose endpoints both survive small translations in the given direction. -/
def germEdges (positive : Bool) (t : ℝ) : Set (κ × ℝ) :=
  G.edgesOn {v | G.GermActive positive t v}

/-- Translating the root a little in the specified direction tests exactly germ activity. -/
theorem eventually_active_move_iff_germ (positive : Bool) (t : ℝ) (v : ι × ℝ) :
    ∀ᶠ s in germFilter positive, G.Active t (move s v) ↔ G.GermActive positive t v := by
  let lo := G.lo v.1 + t
  let hi := G.hi v.1 - t
  cases positive
  · change ∀ᶠ s in 𝓝[<] (0 : ℝ), lo ≤ v.2 + s ∧ v.2 + s ≤ hi ↔ lo < v.2 ∧ v.2 ≤ hi
    have hlo : ∀ᶠ s in 𝓝[<] (0 : ℝ), lo ≤ v.2 + s ↔ lo < v.2 := by
      by_cases h : lo < v.2
      · filter_upwards [Ioo_mem_nhdsLT (sub_neg.2 h)] with s hs
        exact iff_of_true (by linarith only [hs.1]) h
      · filter_upwards [eventually_mem_nhdsWithin (s := Iio (0 : ℝ))] with s hs
        exact iff_of_false (by linarith only [hs.out, le_of_not_gt h]) h
    have hhi : ∀ᶠ s in 𝓝[<] (0 : ℝ), v.2 + s ≤ hi ↔ v.2 ≤ hi := by
      by_cases h : v.2 ≤ hi
      · filter_upwards [eventually_mem_nhdsWithin (s := Iio (0 : ℝ))] with s hs
        exact iff_of_true (by linarith only [hs.out, h]) h
      · filter_upwards [Ioo_mem_nhdsLT (sub_neg.2 (lt_of_not_ge h))] with s hs
        exact iff_of_false (by linarith only [hs.1]) h
    exact (hlo.and hhi).mono fun _ h ↦ and_congr h.1 h.2
  · change ∀ᶠ s in 𝓝[>] (0 : ℝ), lo ≤ v.2 + s ∧ v.2 + s ≤ hi ↔ lo ≤ v.2 ∧ v.2 < hi
    have hlo : ∀ᶠ s in 𝓝[>] (0 : ℝ), lo ≤ v.2 + s ↔ lo ≤ v.2 := by
      by_cases h : lo ≤ v.2
      · filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
        exact iff_of_true (by linarith only [hs.out, h]) h
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (lt_of_not_ge h))] with s hs
        exact iff_of_false (by linarith only [hs.2]) h
    have hhi : ∀ᶠ s in 𝓝[>] (0 : ℝ), v.2 + s ≤ hi ↔ v.2 < hi := by
      by_cases h : v.2 < hi
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h)] with s hs
        exact iff_of_true (by linarith only [hs.2]) h
      · filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
        exact iff_of_false (by linarith only [hs.out, le_of_not_gt h]) h
    exact (hlo.and hhi).mono fun _ h ↦ and_congr h.1 h.2

/-- Each edge occurrence in the germ remains available after every sufficiently small
translation in the specified direction. -/
theorem eventually_mem_edges_move_of_mem_germEdges (positive : Bool) (t : ℝ) {p : κ × ℝ}
    (hp : p ∈ G.germEdges positive t) : ∀ᶠ s in germFilter positive, move s p ∈ G.edges t := by
  filter_upwards [G.eventually_active_move_iff_germ positive t (G.left p),
    G.eventually_active_move_iff_germ positive t (G.right p)] with s hl hr
  change G.Active t (G.left (move s p)) ∧ G.Active t (G.right (move s p))
  rw [left_move, right_move]
  exact ⟨hl.2 hp.1, hr.2 hp.2⟩

/-- A finite germ walk persists after a sufficiently small translation in its direction. -/
theorem Reach.eventually_move_of_germ {G : IntervalSystem ι κ} {positive : Bool}
    {t : ℝ} {u v : ι × ℝ}
    (h : G.Reach (G.germEdges positive t) u v) :
    ∀ᶠ s in germFilter positive,
      G.Reach (G.edges t) (IntervalSystem.move s u) (IntervalSystem.move s v) := by
  induction h with
  | refl => exact Eventually.of_forall fun _ ↦ ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨p, hp, hends⟩ := hstep
    filter_upwards [ih, G.eventually_mem_edges_move_of_mem_germEdges positive t hp]
      with s hreach hp
    refine ReflTransGen.tail hreach ⟨IntervalSystem.move s p, hp, ?_⟩
    simp only [left_move, right_move]
    exact hends.imp (fun h ↦ ⟨congrArg (IntervalSystem.move s) h.1,
      congrArg (IntervalSystem.move s) h.2⟩) (fun h ↦ ⟨congrArg (IntervalSystem.move s) h.1,
        congrArg (IntervalSystem.move s) h.2⟩)

/-- A finite germ component translates to the entire component of the shifted root for all
sufficiently small translations in its direction. -/
theorem eventually_comp_move_eq_of_finite_germ [Finite κ] (positive : Bool) {t : ℝ}
    {v : ι × ℝ} (hfin : (G.comp (G.germEdges positive t) v).Finite) :
    ∀ᶠ s in germFilter positive,
      G.comp (G.edges t) (move s v) = move s '' G.comp (G.germEdges positive t) v := by
  let C := G.comp (G.germEdges positive t) v
  let N := C ∪ ⋃ w ∈ C, {z | G.Step univ w z}
  have hN : N.Finite := hfin.union (hfin.biUnion fun _ _ ↦ finite_neighbors)
  have htest : ∀ᶠ s in germFilter positive, ∀ z ∈ N,
      G.Active t (move s z) ↔ G.GermActive positive t z :=
    hN.eventually_all.2 fun z _ ↦ G.eventually_active_move_iff_germ positive t z
  have hwalk : ∀ᶠ s in germFilter positive, ∀ w ∈ C,
      G.Reach (G.edges t) (move s v) (move s w) :=
    hfin.eventually_all.2 fun _ hw ↦ Reach.eventually_move_of_germ hw
  filter_upwards [htest, hwalk] with s hs hwalk
  apply Subset.antisymm
  · refine comp_subset_of_step ⟨v, mem_comp_self, rfl⟩ ?_
    rintro a b ⟨w, hw, rfl⟩ hstep
    let z := move (-s) b
    have hzb : move s z = b := by simpa only [neg_neg] using move_neg_move (-s) b
    have hstep' : G.Step univ w z := by
      simpa only [move_neg_move] using hstep.move (s := -s) (F := univ) fun _ _ ↦ mem_univ _
    have hz : z ∈ N := Or.inr (mem_iUnion₂.2 ⟨w, hw, hstep'⟩)
    have hwa := (hs w (Or.inl hw)).1 hstep.mem_of_edgesOn.1
    have hza := (hs z hz).1 (hzb.symm ▸ hstep.mem_of_edgesOn.2)
    exact ⟨z, Reach.trans hw (reach_of_step (hstep'.to_edgesOn hwa hza)), hzb⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hwalk w hw

/-- Every point in an open interval in a slice closure has arbitrarily small translations
into that component on either side. -/
theorem frequently_move_mem_component_of_Ioo_subset {t : ℝ} {u : ι × ℝ} {i : ι}
    {a b x : ℝ} (hsub : Ioo a b ⊆ closure (G.componentSlice t u i)) (hx : x ∈ Ioo a b)
    (positive : Bool) : ∃ᶠ s in germFilter positive, move s (i, x) ∈ G.comp (G.edges t) u := by
  refine frequently_iff.2 fun {P} hP ↦ ?_
  cases positive
  · obtain ⟨δ, hδ, hP⟩ := (nhdsLT_basis (0 : ℝ)).mem_iff.1 hP
    let l := max (x + δ) a
    have hl : l < x := max_lt (by linarith only [hδ]) hx.1
    obtain ⟨y, hy⟩ := exists_between hl
    have hy' : y ∈ Ioo a b := ⟨(le_max_right _ _).trans_lt hy.1, hy.2.trans hx.2⟩
    obtain ⟨z, hz, hmem⟩ := mem_closure_iff_nhds.1 (hsub hy') (Ioo l x)
      (isOpen_Ioo.mem_nhds hy)
    refine ⟨z - x, hP ⟨?_, sub_neg.2 hz.2⟩, ?_⟩
    · linarith only [(le_max_left (x + δ) a).trans_lt hz.1]
    · simpa only [move, add_sub_cancel, componentSlice, mem_ofPred_eq] using hmem
  · obtain ⟨δ, hδ, hP⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.1 hP
    let r := min (x + δ) b
    have hr : x < r := lt_min (by linarith only [hδ]) hx.2
    obtain ⟨y, hy⟩ := exists_between hr
    have hy' : y ∈ Ioo a b := ⟨hx.1.trans hy.1, hy.2.trans_le (min_le_right _ _)⟩
    obtain ⟨z, hz, hmem⟩ := mem_closure_iff_nhds.1 (hsub hy') (Ioo x r)
      (isOpen_Ioo.mem_nhds hy)
    refine ⟨z - x, hP ⟨sub_pos.2 hz.1, ?_⟩, ?_⟩
    · linarith only [hz.2.trans_le (min_le_left (x + δ) b)]
    · simpa only [move, add_sub_cancel, componentSlice, mem_ofPred_eq] using hmem

/-- An infinite closed-window component accumulating on one side of a vertex forces that
vertex's germ on the same side to be infinite. -/
theorem germ_comp_infinite_of_frequently_move_mem_component [Finite κ] {t : ℝ}
    {u v : ι × ℝ} {positive : Bool} (hinf : (G.comp (G.edges t) u).Infinite)
    (hfreq : ∃ᶠ s in germFilter positive, move s v ∈ G.comp (G.edges t) u) :
    (G.comp (G.germEdges positive t) v).Infinite := by
  intro hfin
  obtain ⟨s, hmem, heq⟩ :=
    (hfreq.and_eventually (G.eventually_comp_move_eq_of_finite_germ positive hfin)).exists
  rw [comp_eq_of_mem hmem] at heq
  exact hinf (heq.symm ▸ hfin.image (move s))

/-- Every point in an open interval contained in the closure of one infinite slice has an
infinite germ component in both directions. -/
theorem germ_comp_infinite_of_Ioo_subset_closure_componentSlice [Finite κ] {t : ℝ}
    {u : ι × ℝ} {i : ι} {a b x : ℝ} (hinf : (G.comp (G.edges t) u).Infinite)
    (hsub : Ioo a b ⊆ closure (G.componentSlice t u i)) (hx : x ∈ Ioo a b)
    (positive : Bool) : (G.comp (G.germEdges positive t) (i, x)).Infinite :=
  G.germ_comp_infinite_of_frequently_move_mem_component hinf
    (G.frequently_move_mem_component_of_Ioo_subset hsub hx positive)

private theorem germFilter_le_nhds (positive : Bool) : germFilter positive ≤ 𝓝 0 := by
  cases positive <;> exact nhdsWithin_le_nhds

private theorem germ_window_bounds (positive : Bool) (t : ℝ) :
    G.HasWindowBounds t {v | G.GermActive positive t v} := by
  cases positive
  · exact ⟨fun _ hlo hhi ↦ ⟨hlo, hhi.le⟩, fun _ hv ↦ ⟨hv.1.le, hv.2⟩⟩
  · exact ⟨fun _ hlo hhi ↦ ⟨hlo.le, hhi⟩, fun _ hv ↦ ⟨hv.1, hv.2.le⟩⟩

/-- Every germ edge is available in the closed windows. -/
theorem germEdges_subset_edges (positive : Bool) (t : ℝ) :
    G.germEdges positive t ⊆ G.edges t := fun _ hp ↦
  ⟨(G.germ_window_bounds positive t).active_of_mem hp.1,
    (G.germ_window_bounds positive t).active_of_mem hp.2⟩

/-- For an infinite one-sided germ, some slice closure contains an open interval. -/
theorem exists_Ioo_subset_closure_germ_component_slice [Finite ι] [Finite κ]
    {t : ℝ} {positive : Bool} {u : ι × ℝ} (hinf : (G.comp (G.germEdges positive t) u).Infinite) :
    ∃ i : ι, ∃ a b : ℝ, a < b ∧
      Ioo a b ⊆ closure (G.componentSliceOf (G.germEdges positive t) u i) :=
  G.exists_Ioo_subset_closure_component_slice_of (G.germ_window_bounds positive t) hinf

private theorem eventually_germActive_move (positive : Bool) {t : ℝ} {v : ι × ℝ}
    (hv : G.lo v.1 + t < v.2 ∧ v.2 < G.hi v.1 - t) :
    ∀ᶠ s : ℝ in 𝓝 0, G.GermActive positive t (move s v) := by
  have hc : ContinuousAt (fun s : ℝ ↦ v.2 + s) 0 := continuousAt_const.add continuousAt_id
  have hm : Tendsto (fun s : ℝ ↦ v.2 + s) (𝓝 0) (𝓝 v.2) := by
    simpa only [ContinuousAt, add_zero] using hc
  filter_upwards [hm.eventually (eventually_gt_nhds hv.1), hm.eventually (eventually_lt_nhds hv.2)]
    with s hs₁ hs₂
  exact (G.germ_window_bounds positive t).mem_of_lt hs₁ hs₂

/-- Any finite walk in a component whose vertices are strictly inside the windows can be
translated to either germ by every sufficiently small shift, of either sign. -/
theorem Reach.eventually_move_to_germ_of_strict {G : IntervalSystem ι κ} {t : ℝ}
    {u v : ι × ℝ} (h : G.Reach (G.edges t) u v)
    (hstrict : ∀ w ∈ G.comp (G.edges t) u, G.lo w.1 + t < w.2 ∧ w.2 < G.hi w.1 - t)
    (positive : Bool) : ∀ᶠ s : ℝ in 𝓝 0,
      G.Reach (G.germEdges positive t) (IntervalSystem.move s u) (IntervalSystem.move s v) := by
  induction h with
  | refl => exact Eventually.of_forall fun _ ↦ ReflTransGen.refl
  | @tail v w hv hstep ih =>
    have hw : G.Reach (G.edges t) u w := ReflTransGen.tail hv hstep
    filter_upwards [ih, G.eventually_germActive_move positive (hstrict v hv),
      G.eventually_germActive_move positive (hstrict w hw)] with s hreach hva hwa
    have hmove := hstep.move (s := s) (F := univ) fun _ _ ↦ mem_univ _
    exact ReflTransGen.tail hreach (hmove.to_edgesOn hva hwa)

/-- A germ rooted at a one-sided accumulation point of a closed-window component has its
slice closures contained in those of that component. -/
theorem closure_germ_component_slice_subset_of_frequently_move_mem_component {t : ℝ}
    {u v : ι × ℝ} {positive : Bool}
    (hfreq : ∃ᶠ s in germFilter positive, move s v ∈ G.comp (G.edges t) u) (j : ι) :
    closure (G.componentSliceOf (G.germEdges positive t) v j) ⊆
      closure (G.componentSlice t u j) := by
  refine closure_minimal (fun y hy ↦ Metric.mem_closure_iff.2 fun ε hε ↦ ?_) isClosed_closure
  have hreach : G.Reach (G.germEdges positive t) v (j, y) := hy
  have hball : ∀ᶠ s : ℝ in 𝓝 0, s ∈ ball 0 ε := isOpen_ball.mem_nhds (mem_ball_self hε)
  obtain ⟨s, hmem, hwalk, hs⟩ := (hfreq.and_eventually
    (hreach.eventually_move_of_germ.and (hball.filter_mono (germFilter_le_nhds positive)))).exists
  refine ⟨y + s, Reach.trans hmem hwalk, ?_⟩
  simpa only [mem_ball, Real.dist_eq, sub_zero, show y - (y + s) = -s by ring, abs_neg] using hs

/-- Germ walks from a point in an open interval in a slice closure stay in the original
component's slice closures. -/
theorem closure_germ_component_slice_subset {t : ℝ} {u : ι × ℝ} {i : ι} {a b x : ℝ}
    (hsub : Ioo a b ⊆ closure (G.componentSlice t u i)) (hx : x ∈ Ioo a b)
    (positive : Bool) (j : ι) :
    closure (G.componentSliceOf (G.germEdges positive t) (i, x) j) ⊆
      closure (G.componentSlice t u j) :=
  G.closure_germ_component_slice_subset_of_frequently_move_mem_component
    (G.frequently_move_mem_component_of_Ioo_subset hsub hx positive) j

private theorem exists_mem_of_Ioo_subset_closure {S : Set ℝ} {a b : ℝ} (hab : a < b)
    (hsub : Ioo a b ⊆ closure S) : ∃ x ∈ Ioo a b, x ∈ S := by
  obtain ⟨x, hx⟩ := exists_between hab
  exact mem_closure_iff_nhds.1 (hsub hx) (Ioo a b) (isOpen_Ioo.mem_nhds hx)

/-- A germ rooted at a one-sided accumulation point of an infinite component lying strictly
inside the windows has the same slice closures as that component. -/
theorem closure_germ_component_slice_eq_of_frequently_move_mem_component [Finite ι] [Finite κ]
    {t : ℝ} {u v : ι × ℝ} {positive : Bool} (hinf : (G.comp (G.edges t) u).Infinite)
    (hstrict : ∀ v ∈ G.comp (G.edges t) u, G.lo v.1 + t < v.2 ∧ v.2 < G.hi v.1 - t)
    (hfreq : ∃ᶠ s in germFilter positive, move s v ∈ G.comp (G.edges t) u) (j : ι) :
    closure (G.componentSliceOf (G.germEdges positive t) v j) =
      closure (G.componentSlice t u j) := by
  have hsubset := G.closure_germ_component_slice_subset_of_frequently_move_mem_component hfreq
  apply Subset.antisymm (hsubset j)
  have hginf := G.germ_comp_infinite_of_frequently_move_mem_component hinf hfreq
  obtain ⟨k, l, r, hlr, hI⟩ := G.exists_Ioo_subset_closure_germ_component_slice hginf
  obtain ⟨z, hz, hzmem⟩ := exists_mem_of_Ioo_subset_closure hlr (hI.trans (hsubset k))
  have hsource : (k, z) ∈ G.comp (G.edges t) u := hzmem
  have hstrict' (v : ι × ℝ) (hv : v ∈ G.comp (G.edges t) (k, z)) :
      G.lo v.1 + t < v.2 ∧ v.2 < G.hi v.1 - t := hstrict v (Reach.trans hsource hv)
  refine closure_minimal (fun y hy ↦ Metric.mem_closure_iff.2 fun ε hε ↦ ?_) isClosed_closure
  have htarget : G.Reach (G.edges t) u (j, y) := hy
  have hwalk := (Reach.trans (Reach.symm hsource) htarget).eventually_move_to_germ_of_strict
    hstrict' positive
  have hball : ∀ᶠ s : ℝ in 𝓝 0, s ∈ ball 0 ε := isOpen_ball.mem_nhds (mem_ball_self hε)
  obtain ⟨s, ⟨hwalk, hs⟩, hmem⟩ := G.exists_move_mem_component_of_mem_closure (v := (k, z))
    (hI hz) (hwalk.and hball)
  refine ⟨y + s, Reach.trans hmem hwalk, ?_⟩
  simpa only [mem_ball, Real.dist_eq, sub_zero, show y - (y + s) = -s by ring, abs_neg] using hs

/-- If the original component avoids all window endpoints, every germ rooted inside an open
interval in its slice closure has the same slice closures as the original component. -/
theorem closure_germ_component_slice_eq [Finite ι] [Finite κ] {t : ℝ}
    {u : ι × ℝ} {i : ι} {a b x : ℝ} (hinf : (G.comp (G.edges t) u).Infinite)
    (hstrict : ∀ v ∈ G.comp (G.edges t) u, G.lo v.1 + t < v.2 ∧ v.2 < G.hi v.1 - t)
    (hsub : Ioo a b ⊆ closure (G.componentSlice t u i)) (hx : x ∈ Ioo a b)
    (positive : Bool) (j : ι) :
    closure (G.componentSliceOf (G.germEdges positive t) (i, x) j) =
      closure (G.componentSlice t u j) :=
  G.closure_germ_component_slice_eq_of_frequently_move_mem_component hinf hstrict
    (G.frequently_move_mem_component_of_Ioo_subset hsub hx positive) j

private theorem infinite_inter_Ioo_of_subset_closure {S : Set ℝ} {c d : ℝ} (hcd : c < d)
    (hsub : Ioo c d ⊆ closure S) : (S ∩ Ioo c d).Infinite := by
  intro hfin
  refine Ioo_infinite hcd (hfin.subset ?_)
  rw [← hfin.isClosed.closure_eq]
  intro x hx
  refine mem_closure_iff_nhds.2 fun T hT ↦ ?_
  obtain ⟨y, hy, hyS⟩ := mem_closure_iff_nhds.1 (hsub hx) (T ∩ Ioo c d)
    (inter_mem hT (isOpen_Ioo.mem_nhds hx))
  exact ⟨y, hy.1, hyS, hy.2⟩

/-- Either germ rooted inside a slice's open interval of density visits every open subinterval
infinitely often, provided the original component is infinite and avoids the endpoints. -/
theorem germ_component_slice_infinite_inter [Finite ι] [Finite κ] {t : ℝ}
    {u : ι × ℝ} {i : ι} {a b x c d : ℝ} (hinf : (G.comp (G.edges t) u).Infinite)
    (hstrict : ∀ v ∈ G.comp (G.edges t) u, G.lo v.1 + t < v.2 ∧ v.2 < G.hi v.1 - t)
    (hsub : Ioo a b ⊆ closure (G.componentSlice t u i)) (hx : x ∈ Ioo a b)
    (hcd : c < d) (hpatch : Ioo c d ⊆ Ioo a b) (positive : Bool) :
    (G.componentSliceOf (G.germEdges positive t) (i, x) i ∩ Ioo c d).Infinite :=
  infinite_inter_Ioo_of_subset_closure hcd fun _ hy ↦
    (G.closure_germ_component_slice_eq hinf hstrict hsub hx positive i).symm ▸ hsub (hpatch hy)

private theorem coord_sub_mem_span {E : Set (κ × ℝ)} {u v : ι × ℝ} (h : G.Reach E u v) :
    v.2 - u.2 ∈ Submodule.span ℤ (range G.shift) := by
  induction h with
  | refl => simpa only [sub_self] using (Submodule.zero_mem (Submodule.span ℤ (range G.shift)))
  | @tail v w hv hs ih =>
    have hstep : w.2 - v.2 ∈ Submodule.span ℤ (range G.shift) := by
      obtain ⟨p, _, h⟩ := hs
      have hp : G.shift p.1 ∈ Submodule.span ℤ (range G.shift) :=
        Submodule.subset_span (mem_range_self _)
      rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · simpa only [← hl, ← hr, left, right, add_sub_cancel_left] using hp
      · simpa only [← hl, ← hr, left, right, sub_add_eq_sub_sub, sub_self, zero_sub] using
          Submodule.neg_mem _ hp
    rw [← sub_add_sub_cancel w.2 v.2 u.2]
    exact Submodule.add_mem _ hstep ih

/-- An infinite interval component implies the existence of an infinite component whose
vertices are all strictly inside their windows. Avoiding the translates of window endpoints
excludes only countably many roots from an open interval of infinite germ components. -/
theorem exists_infinite_component_strict [Finite ι] [Finite κ] {t : ℝ} {u : ι × ℝ}
    (hinf : (G.comp (G.edges t) u).Infinite) :
    ∃ w, (G.comp (G.edges t) w).Infinite ∧
      ∀ v ∈ G.comp (G.edges t) w, G.lo v.1 + t < v.2 ∧ v.2 < G.hi v.1 - t := by
  obtain ⟨i, a, b, hab, hsub⟩ := G.exists_Ioo_subset_closure_component_slice hinf
  let D : Submodule ℤ ℝ := Submodule.span ℤ (range G.shift)
  let B : Set ℝ := ⋃ j : ι,
    ((G.lo j + t - ·) '' (D : Set ℝ)) ∪ ((G.hi j - t - ·) '' (D : Set ℝ))
  have hD : (D : Set ℝ).Countable := countable_coe_iff.1 (inferInstance : Countable D)
  have hB : B.Countable := countable_iUnion fun _ ↦ (hD.image _).union (hD.image _)
  let : Countable B := hB.to_subtype
  have hdense : Dense (⋂ y : B, ({(y : ℝ)} : Set ℝ)ᶜ) :=
    dense_iInter_of_isOpen (fun _ ↦ isOpen_compl_singleton) fun y ↦ dense_compl_singleton (y : ℝ)
  obtain ⟨x, hx, hxB⟩ := hdense.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 hab)
  have hxnot : x ∉ B := fun h ↦ mem_iInter.1 hxB ⟨x, h⟩ (mem_singleton x)
  have hi : (G.comp (G.edges t) (i, x)).Infinite :=
    (G.germ_comp_infinite_of_Ioo_subset_closure_componentSlice hinf hsub hx true).mono fun _ hv ↦
      Reach.mono hv (G.germEdges_subset_edges true t)
  refine ⟨(i, x), hi, fun v hv ↦ ?_⟩
  have ha : G.Active t v := G.comp_subset_vertex_set_of_infinite hi hv
  have hmem : v.2 - x ∈ D := G.coord_sub_mem_span hv
  refine ⟨lt_of_le_of_ne ha.1 ?_, lt_of_le_of_ne ha.2 ?_⟩
  · exact fun h ↦ hxnot (mem_iUnion.2 ⟨v.1, Or.inl ⟨v.2 - x, hmem, by linarith only [h]⟩⟩)
  · exact fun h ↦ hxnot (mem_iUnion.2 ⟨v.1, Or.inr ⟨v.2 - x, hmem, by linarith only [h]⟩⟩)

end TDCSG.CriticalRadius.IntervalSystem

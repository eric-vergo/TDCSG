/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalSystem
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Compact

/-!
# Closures of interval components

A finite labelled translation graph on intervals has finitely many possible gap lengths in
the closure of any one infinite component. Each window may include either endpoint.
-/

@[expose] public section

open Filter Metric Relation Set
open scoped Topology

namespace TDCSG.CriticalRadius.IntervalSystem

variable {ι κ : Type*} (G : IntervalSystem ι κ)

/-- The coordinates on a specified label of a component formed by the edge set `E`. -/
def componentSliceOf (E : Set (κ × ℝ)) (u : ι × ℝ) (i : ι) : Set ℝ :=
  {x | (i, x) ∈ G.comp E u}

/-- The coordinates on a specified label of a closed-window component. -/
def componentSlice (t : ℝ) (u : ι × ℝ) (i : ι) : Set ℝ :=
  {x | (i, x) ∈ G.comp (G.edges t) u}

/-- Each label's window contains its interior and lies in its closed interval. -/
structure HasWindowBounds (t : ℝ) (S : Set (ι × ℝ)) : Prop where
  /-- Every point strictly between the window endpoints belongs to the vertex set. -/
  mem_of_lt : ∀ ⦃v : ι × ℝ⦄, G.lo v.1 + t < v.2 → v.2 < G.hi v.1 - t → v ∈ S
  /-- The vertex set lies in the closed windows. -/
  active_of_mem : ∀ ⦃v : ι × ℝ⦄, v ∈ S → G.Active t v

private def windowEndpoints (t : ℝ) : Set (ι × ℝ) :=
  range (fun i ↦ (i, G.lo i + t)) ∪ range (fun i ↦ (i, G.hi i - t))

private def testEndpoints (t : ℝ) : Set (ι × ℝ) :=
  G.windowEndpoints t ∪ ⋃ v ∈ G.windowEndpoints t, {w | G.Step univ v w}

private theorem finite_testEndpoints [Finite ι] [Finite κ] (t : ℝ) :
    (G.testEndpoints t).Finite := by
  have hfin : (G.windowEndpoints t).Finite := (finite_range _).union (finite_range _)
  exact hfin.union (hfin.biUnion fun _ _ ↦ finite_neighbors)

private theorem mem_windowEndpoints_iff {t : ℝ} {v : ι × ℝ} :
    v ∈ G.windowEndpoints t ↔ v.2 = G.lo v.1 + t ∨ v.2 = G.hi v.1 - t := by
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · exact Or.inl ⟨v.1, Prod.ext rfl h.symm⟩
    · exact Or.inr ⟨v.1, Prod.ext rfl h.symm⟩

private theorem mem_testEndpoints_of_neighbor {t : ℝ} {v w : ι × ℝ}
    (hw : w ∈ G.windowEndpoints t) (h : G.Step univ v w) :
    v ∈ G.testEndpoints t :=
  Or.inr (mem_iUnion₂.2 ⟨w, hw, h.symm⟩)

private theorem mem_iff_active_of_not_mem_windowEndpoints {t : ℝ} {S : Set (ι × ℝ)}
    (hS : G.HasWindowBounds t S) {v : ι × ℝ} (hv : v ∉ G.windowEndpoints t) :
    v ∈ S ↔ G.Active t v := by
  refine ⟨fun h ↦ hS.active_of_mem h, fun h ↦
    hS.mem_of_lt (lt_of_le_of_ne h.1 ?_) (lt_of_le_of_ne h.2 ?_)⟩
  · exact fun heq ↦ hv (G.mem_windowEndpoints_iff.2 (Or.inl heq.symm))
  · exact fun heq ↦ hv (G.mem_windowEndpoints_iff.2 (Or.inr heq))

private theorem eventually_mem_move_iff {t : ℝ} {S : Set (ι × ℝ)}
    (hS : G.HasWindowBounds t S) {v : ι × ℝ} (hv : v ∉ G.windowEndpoints t) :
    ∀ᶠ s : ℝ in 𝓝 0, move s v ∈ S ↔ v ∈ S := by
  have hlo : v.2 ≠ G.lo v.1 + t := fun h ↦ hv ((G.mem_windowEndpoints_iff).2 (Or.inl h))
  have hhi : v.2 ≠ G.hi v.1 - t := fun h ↦ hv ((G.mem_windowEndpoints_iff).2 (Or.inr h))
  have hc : ContinuousAt (fun s : ℝ ↦ v.2 + s) 0 := continuousAt_const.add continuousAt_id
  have hm : Tendsto (fun s : ℝ ↦ v.2 + s) (𝓝 0) (𝓝 v.2) := by
    simpa only [ContinuousAt, add_zero] using hc
  by_cases h : v ∈ S
  · have hlo' := lt_of_le_of_ne (hS.active_of_mem h).1 hlo.symm
    have hhi' := lt_of_le_of_ne (hS.active_of_mem h).2 hhi
    filter_upwards [hm.eventually (eventually_gt_nhds hlo'),
      hm.eventually (eventually_lt_nhds hhi')] with s hs₁ hs₂
    exact iff_of_true (hS.mem_of_lt hs₁ hs₂) h
  · rcases lt_or_gt_of_ne hlo with hlo' | hlo'
    · exact (hm.eventually (eventually_lt_nhds hlo')).mono fun _ hs ↦
        iff_of_false (fun ha ↦ hs.not_ge (hS.active_of_mem ha).1) h
    · have hhi' : G.hi v.1 - t < v.2 :=
        lt_of_le_of_ne (le_of_not_gt fun hh ↦ h (hS.mem_of_lt hlo' hh)) hhi.symm
      exact (hm.eventually (eventually_gt_nhds hhi')).mono fun _ hs ↦
        iff_of_false (fun ha ↦ hs.not_ge (hS.active_of_mem ha).2) h

/-- If a vertex belongs to a slice closure, a nearby translation belongs to the component. -/
theorem exists_move_mem_component_of_mem_closure {E : Set (κ × ℝ)} {u v : ι × ℝ} {P : ℝ → Prop}
    (hv : v.2 ∈ closure (G.componentSliceOf E u v.1)) (hP : ∀ᶠ s : ℝ in 𝓝 0, P s) :
    ∃ s : ℝ, P s ∧ move s v ∈ G.comp E u := by
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff_ball.1 hP
  obtain ⟨x, hx, hdist⟩ := Metric.mem_closure_iff.1 hv ε hε
  have hmove : move (x - v.2) v = (v.1, x) := Prod.ext rfl (by simp [move])
  refine ⟨x - v.2, hnear _ ?_, hmove.symm ▸ hx⟩
  simpa only [mem_ball, Real.dist_eq, sub_zero] using
    (show dist x v.2 < ε from (dist_comm v.2 x).symm ▸ hdist)

private theorem closure_step {t : ℝ} {S : Set (ι × ℝ)} (hS : G.HasWindowBounds t S)
    {u v w : ι × ℝ} (hv : v.2 ∈ closure (G.componentSliceOf (G.edgesOn S) u v.1))
    (hstep : G.Step univ v w) (hvact : G.Active t v) (hwact : G.Active t w)
    (hvEnd : v ∉ G.windowEndpoints t) (hwEnd : w ∉ G.windowEndpoints t) :
    w.2 ∈ closure (G.componentSliceOf (G.edgesOn S) u w.1) := by
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  have hball : ∀ᶠ s : ℝ in 𝓝 0, s ∈ ball 0 ε := isOpen_ball.mem_nhds (mem_ball_self hε)
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, s ∈ ball 0 ε ∧ move s v ∈ S ∧ move s w ∈ S := by
    filter_upwards [hball, G.eventually_mem_move_iff hS hvEnd, G.eventually_mem_move_iff hS hwEnd]
      with s hs hva hwa
    exact ⟨hs, hva.2 ((G.mem_iff_active_of_not_mem_windowEndpoints hS hvEnd).2 hvact),
      hwa.2 ((G.mem_iff_active_of_not_mem_windowEndpoints hS hwEnd).2 hwact)⟩
  obtain ⟨s, ⟨hs, hva, hwa⟩, hcomp⟩ := G.exists_move_mem_component_of_mem_closure hv hnear
  have hstep' : G.Step (G.edgesOn S) (move s v) (move s w) :=
    (hstep.move fun _ _ ↦ mem_univ _).to_edgesOn hva hwa
  refine ⟨w.2 + s, Reach.trans hcomp (reach_of_step hstep'), ?_⟩
  simpa only [mem_ball, Real.dist_eq, sub_zero, show w.2 - (w.2 + s) = -s by ring, abs_neg] using hs

private theorem not_finite_component_of_avoiding_testEndpoints [Finite κ] {t : ℝ}
    {S : Set (ι × ℝ)} (hS : G.HasWindowBounds t S) {u v : ι × ℝ}
    (hinf : (G.comp (G.edgesOn S) u).Infinite)
    (hv : v.2 ∈ closure (G.componentSliceOf (G.edgesOn S) u v.1))
    (havoid : ∀ w ∈ G.comp (G.edgesOn S) v, w ∉ G.testEndpoints t) :
    (G.comp (G.edgesOn S) v).Infinite := by
  intro hfin
  let C := G.comp (G.edgesOn S) v
  let N := C ∪ ⋃ w ∈ C, {z | G.Step univ w z}
  have hN : N.Finite := hfin.union (hfin.biUnion fun _ _ ↦ finite_neighbors)
  have hNend (w : ι × ℝ) (hw : w ∈ N) : w ∉ G.windowEndpoints t := by
    intro hwEnd
    rcases hw with hw | hw
    · exact havoid w hw (Or.inl hwEnd)
    · obtain ⟨q, hq, hstep⟩ := mem_iUnion₂.1 hw
      exact havoid q hq (G.mem_testEndpoints_of_neighbor hwEnd hstep)
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, ∀ w ∈ N, move s w ∈ S ↔ w ∈ S :=
    hN.eventually_all.2 fun w hw ↦ G.eventually_mem_move_iff hS (hNend w hw)
  obtain ⟨s, hs, hsv⟩ := G.exists_move_mem_component_of_mem_closure hv hnear
  have hsub : G.comp (G.edgesOn S) (move s v) ⊆ move s '' C := by
    refine comp_subset_of_step ⟨v, mem_comp_self, rfl⟩ ?_
    rintro a b ⟨w, hw, rfl⟩ hab
    let z := move (-s) b
    have hzb : move s z = b := by simpa only [neg_neg] using move_neg_move (-s) b
    have hstep : G.Step univ w z := by
      simpa only [move_neg_move] using hab.move (s := -s) (F := univ) fun _ _ ↦ mem_univ _
    have hz : z ∈ N := Or.inr (mem_iUnion₂.2 ⟨w, hw, hstep⟩)
    have hwa := (hs w (Or.inl hw)).1 hab.mem_of_edgesOn.1
    have hza := (hs z hz).1 (hzb.symm ▸ hab.mem_of_edgesOn.2)
    exact ⟨z, Reach.trans hw (reach_of_step (hstep.to_edgesOn hwa hza)), hzb⟩
  have hfin' := (hfin.image (move s)).subset hsub
  rw [comp_eq_of_mem hsv] at hfin'
  exact hinf hfin'

/-- An infinite component formed by edges on `S` has every vertex in `S`, including its root. -/
theorem comp_subset_vertex_set_of_infinite {S : Set (ι × ℝ)} {u : ι × ℝ}
    (hinf : (G.comp (G.edgesOn S) u).Infinite) : G.comp (G.edgesOn S) u ⊆ S := by
  have hu : u ∈ S := by
    by_contra hu
    apply hinf ((finite_singleton u).subset (comp_subset_of_step (mem_singleton u) ?_))
    intro v w hv hstep
    obtain rfl := mem_singleton_iff.1 hv
    exact (hu hstep.mem_of_edgesOn.1).elim
  exact comp_subset_of_step hu (fun _ _ _ hstep ↦ hstep.mem_of_edgesOn.2)

private theorem closure_componentSlice_subset_window {t : ℝ} {S : Set (ι × ℝ)}
    (hS : G.HasWindowBounds t S) {u : ι × ℝ} (hinf : (G.comp (G.edgesOn S) u).Infinite) (i : ι) :
    closure (G.componentSliceOf (G.edgesOn S) u i) ⊆ Icc (G.lo i + t) (G.hi i - t) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
  exact hS.active_of_mem (G.comp_subset_vertex_set_of_infinite hinf hx)

private structure IsGap (K : Set ℝ) (a b : ℝ) : Prop where
  lt : a < b
  left_mem : a ∈ K
  right_mem : b ∈ K
  not_mem : ∀ x ∈ Ioo a b, x ∉ K

private theorem active_move_of_avoiding_windowEndpoints {t d : ℝ} {v : ι × ℝ}
    (hv : G.Active t v) (havoid : ∀ s ∈ Icc 0 d, move s v ∉ G.windowEndpoints t)
    (s : ℝ) (hs : s ∈ Icc 0 d) :
    G.Active t (move s v) ∧ move s v ∉ G.windowEndpoints t := by
  refine ⟨⟨hv.1.trans (le_add_of_nonneg_right hs.1), ?_⟩, havoid s hs⟩
  change v.2 + s ≤ G.hi v.1 - t
  by_contra! h
  let q := G.hi v.1 - t - v.2
  have hq : q ∈ Icc 0 d := ⟨sub_nonneg.2 hv.2, by dsimp [q]; linarith only [h, hs.2]⟩
  have hend : move q v ∈ G.windowEndpoints t := by
    apply (G.mem_windowEndpoints_iff).2
    exact Or.inr (by dsimp [move, q]; ring)
  exact (havoid q hq) hend

private theorem gap_of_step_of_avoiding_testEndpoints {t d : ℝ} {S : Set (ι × ℝ)}
    (hS : G.HasWindowBounds t S) {u v w : ι × ℝ}
    (hgap : IsGap (closure (G.componentSliceOf (G.edgesOn S) u v.1)) v.2 (v.2 + d))
    (hstep : G.Step (G.edgesOn S) v w)
    (havoid : ∀ x ∈ Icc v.2 (v.2 + d), (v.1, x) ∉ G.testEndpoints t) :
    IsGap (closure (G.componentSliceOf (G.edgesOn S) u w.1)) w.2 (w.2 + d) := by
  have hd : 0 < d := by linarith only [hgap.lt]
  have hstep' := hstep.mono (subset_univ _)
  have havoidV (s : ℝ) (hs : s ∈ Icc 0 d) : move s v ∉ G.testEndpoints t :=
    havoid _ ⟨le_add_of_nonneg_right hs.1, add_le_add_right hs.2 _⟩
  have hstepMove (s : ℝ) : G.Step univ (move s v) (move s w) :=
    hstep'.move fun _ _ ↦ mem_univ _
  have hV := G.active_move_of_avoiding_windowEndpoints (hS.active_of_mem hstep.mem_of_edgesOn.1)
    (fun s hs he ↦ havoidV s hs (Or.inl he))
  have hW := G.active_move_of_avoiding_windowEndpoints (hS.active_of_mem hstep.mem_of_edgesOn.2)
    (fun s hs he ↦ havoidV s hs (G.mem_testEndpoints_of_neighbor he (hstepMove s)))
  have hmove (s : ℝ) (hs : s ∈ Icc 0 d) :
      v.2 + s ∈ closure (G.componentSliceOf (G.edgesOn S) u v.1) ↔
        w.2 + s ∈ closure (G.componentSliceOf (G.edgesOn S) u w.1) := by
    obtain ⟨hv, hvEnd⟩ := hV s hs
    obtain ⟨hw, hwEnd⟩ := hW s hs
    exact ⟨fun h ↦ G.closure_step hS h (hstepMove s) hv hw hvEnd hwEnd,
      fun h ↦ G.closure_step hS h (hstepMove s).symm hw hv hwEnd hvEnd⟩
  refine ⟨lt_add_of_pos_right _ hd, ?_, (hmove d (right_mem_Icc.2 hd.le)).1 hgap.right_mem, ?_⟩
  · simpa only [add_zero] using
      (hmove 0 (left_mem_Icc.2 hd.le)).1 (by simpa only [add_zero] using hgap.left_mem)
  · intro y hy hyK
    let s := y - w.2
    have hs : s ∈ Ioo 0 d := ⟨sub_pos.2 hy.1, sub_lt_iff_lt_add'.2 hy.2⟩
    have hy' : w.2 + s = y := by simp [s]
    exact hgap.not_mem _ ⟨lt_add_of_pos_right _ hs.1, add_lt_add_right hs.2 _⟩
      ((hmove s (Ioo_subset_Icc_self hs)).2 (hy'.symm ▸ hyK))

private theorem finite_of_dist_ge {S : Set ℝ} (hS : TotallyBounded S) {d : ℝ} (hd : 0 < d)
    (hsep : S.Pairwise fun x y ↦ d ≤ dist x y) : S.Finite := by
  obtain ⟨T, -, hT, hcover⟩ := finite_approx_of_totallyBounded hS (d / 2) (half_pos hd)
  have hsub (x : ℝ) : (S ∩ ball x (d / 2)).Subsingleton := by
    intro a ha b hb
    by_contra hne
    have hdist := dist_triangle_right a b x
    linarith only [hsep ha.1 hb.1 hne, hdist, mem_ball.1 ha.2, mem_ball.1 hb.2]
  refine (hT.biUnion fun x _ ↦ (hsub x).finite).subset ?_
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover hx)
  exact mem_iUnion₂.2 ⟨y, hy, hx, hxy⟩

private theorem finite_gap_starts [Finite ι] {t d : ℝ} {S : Set (ι × ℝ)}
    (hS : G.HasWindowBounds t S) {u : ι × ℝ}
    (hinf : (G.comp (G.edgesOn S) u).Infinite) (hd : 0 < d) :
    {v : ι × ℝ | IsGap (closure (G.componentSliceOf (G.edgesOn S) u v.1)) v.2
      (v.2 + d)}.Finite := by
  let A (i : ι) := {x : ℝ | IsGap (closure (G.componentSliceOf (G.edgesOn S) u i)) x (x + d)}
  have hA (i : ι) : (A i).Finite := by
    have htot : TotallyBounded (A i) := isCompact_Icc.totallyBounded.subset fun _ hx ↦
      G.closure_componentSlice_subset_window hS hinf i hx.left_mem
    apply finite_of_dist_ge htot hd
    intro x hx y hy hne
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · rw [Real.dist_eq, abs_of_neg (sub_neg.2 hxy)]
      by_contra! h
      exact hx.not_mem y ⟨hxy, by linarith only [h]⟩ hy.left_mem
    · rw [Real.dist_eq, abs_of_pos (sub_pos.2 hyx)]
      by_contra! h
      exact hy.not_mem x ⟨hyx, by linarith only [h]⟩ hx.left_mem
  refine (finite_iUnion fun i ↦ (hA i).image (Prod.mk i)).subset ?_
  intro v hv
  exact mem_iUnion_of_mem v.1 ⟨v.2, hv, rfl⟩

private theorem IsGap.right_unique {K : Set ℝ} {a b c : ℝ}
    (hab : IsGap K a b) (hac : IsGap K a c) : b = c := by
  rcases lt_trichotomy b c with h | h | h
  · exact (hac.not_mem b ⟨hab.lt, h⟩ hab.right_mem).elim
  · exact h
  · exact (hab.not_mem c ⟨hac.lt, h⟩ hac.right_mem).elim

private theorem finite_gaps_containing (K : Set ℝ) (x : ℝ) :
    {q : ℝ × ℝ | IsGap K q.1 q.2 ∧ x ∈ Icc q.1 q.2}.Finite := by
  let S := {q : ℝ × ℝ | IsGap K q.1 q.2 ∧ x ∈ Icc q.1 q.2}
  have hEq : {q ∈ S | q.1 = x}.Subsingleton := by
    intro q hq p hp
    have hsame := hq.2.trans hp.2.symm
    exact Prod.ext hsame (hq.1.1.right_unique (hsame.symm ▸ hp.1.1))
  have hLt : {q ∈ S | q.1 < x}.Subsingleton := by
    intro q hq p hp
    have hsame : q.1 = p.1 := by
      rcases lt_trichotomy q.1 p.1 with h | h | h
      · exact (hq.1.1.not_mem _ ⟨h, hp.2.trans_le hq.1.2.2⟩ hp.1.1.left_mem).elim
      · exact h
      · exact (hp.1.1.not_mem _ ⟨h, hq.2.trans_le hp.1.2.2⟩ hq.1.1.left_mem).elim
    exact Prod.ext hsame (hq.1.1.right_unique (hsame.symm ▸ hp.1.1))
  exact (hEq.finite.union hLt.finite).subset fun _ hq ↦
    (lt_or_eq_of_le hq.2.1).elim (fun h ↦ Or.inr ⟨hq, h⟩) (fun h ↦ Or.inl ⟨hq, h⟩)

private def markedGapWidths (t : ℝ) (E : Set (κ × ℝ)) (u : ι × ℝ) : Set ℝ :=
  ⋃ v ∈ G.testEndpoints t, (fun q : ℝ × ℝ ↦ q.2 - q.1) ''
    {q : ℝ × ℝ | IsGap (closure (G.componentSliceOf E u v.1)) q.1 q.2 ∧ v.2 ∈ Icc q.1 q.2}

private theorem finite_markedGapWidths [Finite ι] [Finite κ] (t : ℝ) (E : Set (κ × ℝ))
    (u : ι × ℝ) : (G.markedGapWidths t E u).Finite :=
  (G.finite_testEndpoints t).biUnion fun v _ ↦ (finite_gaps_containing _ v.2).image _

private theorem markedGapWidth_pos {t d : ℝ} {E : Set (κ × ℝ)} {u : ι × ℝ}
    (hd : d ∈ G.markedGapWidths t E u) : 0 < d := by
  obtain ⟨_, _, q, hq, rfl⟩ := mem_iUnion₂.1 hd
  exact sub_pos.2 hq.1.lt

private theorem gap_width_mem_markedGapWidths [Finite ι] [Finite κ] {t d : ℝ}
    {S : Set (ι × ℝ)} (hS : G.HasWindowBounds t S) {u v : ι × ℝ}
    (hinf : (G.comp (G.edgesOn S) u).Infinite)
    (hgap : IsGap (closure (G.componentSliceOf (G.edgesOn S) u v.1)) v.2 (v.2 + d)) :
    d ∈ G.markedGapWidths t (G.edgesOn S) u := by
  by_contra hnot
  have hd : 0 < d := by linarith only [hgap.lt]
  have havoid (w : ι × ℝ)
      (hw : IsGap (closure (G.componentSliceOf (G.edgesOn S) u w.1)) w.2 (w.2 + d)) :
      ∀ x ∈ Icc w.2 (w.2 + d), (w.1, x) ∉ G.testEndpoints t := by
    intro x hx hmark
    exact hnot (mem_iUnion₂.2 ⟨(w.1, x), hmark, (w.2, w.2 + d), ⟨hw, hx⟩, by simp⟩)
  let A := {w : ι × ℝ | IsGap (closure (G.componentSliceOf (G.edgesOn S) u w.1)) w.2 (w.2 + d)}
  -- Without a marked translate, the entire component consists of starts of gaps of width `d`.
  have hsub : G.comp (G.edgesOn S) v ⊆ A :=
    comp_subset_of_step hgap fun w _ hw hs ↦
      G.gap_of_step_of_avoiding_testEndpoints hS hw hs (havoid w hw)
  have hfinite := (G.finite_gap_starts hS hinf hd).subset hsub
  refine (G.not_finite_component_of_avoiding_testEndpoints hS hinf hgap.left_mem ?_) hfinite
  intro w hw
  exact havoid w (hsub hw) w.2 (left_mem_Icc.2 (hsub hw).lt.le)

private theorem finite_gap_pairs [Finite ι] [Finite κ] {t : ℝ} {S : Set (ι × ℝ)}
    (hS : G.HasWindowBounds t S) {u : ι × ℝ} (hinf : (G.comp (G.edgesOn S) u).Infinite) (i : ι) :
    {q : ℝ × ℝ | IsGap (closure (G.componentSliceOf (G.edgesOn S) u i)) q.1 q.2}.Finite := by
  let A (d : ℝ) := {w : ι × ℝ | IsGap (closure (G.componentSliceOf (G.edgesOn S) u w.1)) w.2
    (w.2 + d)}
  let T (d : ℝ) := (fun w : ι × ℝ ↦ (w.2, w.2 + d)) '' A d
  have hfin (d : ℝ) (hd : d ∈ G.markedGapWidths t (G.edgesOn S) u) : (T d).Finite :=
    (G.finite_gap_starts hS hinf (G.markedGapWidth_pos hd)).image _
  refine ((G.finite_markedGapWidths t (G.edgesOn S) u).biUnion hfin).subset ?_
  intro q hq
  let d := q.2 - q.1
  have heq : q.1 + d = q.2 := by simp [d]
  have hstart : (i, q.1) ∈ A d := by
    change IsGap (closure (G.componentSliceOf (G.edgesOn S) u i)) q.1 (q.1 + d)
    rwa [heq]
  exact mem_iUnion₂.2 ⟨d, G.gap_width_mem_markedGapWidths hS hinf hstart,
    (i, q.1), hstart, Prod.ext rfl heq⟩

private theorem exists_gap_of_not_mem_between {K : Set ℝ} (hK : IsCompact K) {a x b : ℝ}
    (ha : a ∈ K) (hb : b ∈ K) (hax : a ≤ x) (hxb : x ≤ b) (hx : x ∉ K) :
    ∃ l r : ℝ, IsGap K l r ∧ x ∈ Ioo l r := by
  obtain ⟨l, hl, hmax⟩ := (hK.inter_right isClosed_Iic).exists_isMaxOn
    ⟨a, ha, hax⟩ continuous_id.continuousOn
  obtain ⟨r, hr, hmin⟩ := (hK.inter_right isClosed_Ici).exists_isMinOn
    ⟨b, hb, hxb⟩ continuous_id.continuousOn
  have hlx := lt_of_le_of_ne hl.2 fun h ↦ hx (h ▸ hl.1)
  have hxr := lt_of_le_of_ne hr.2 fun h ↦ hx (h.symm ▸ hr.1)
  refine ⟨l, r, ⟨hlx.trans hxr, hl.1, hr.1, ?_⟩, hlx, hxr⟩
  intro y hy hyK
  rcases le_total y x with h | h
  · exact hy.1.not_ge (hmax ⟨hyK, h⟩)
  · exact hy.2.not_ge (hmin ⟨hyK, h⟩)

private theorem exists_finset_Icc_eq_of_finite_gaps {K : Set ℝ} (hK : IsCompact K)
    (hD : {q : ℝ × ℝ | IsGap K q.1 q.2}.Finite) :
    ∃ I : Finset (ℝ × ℝ), K = ⋃ q ∈ I, Icc q.1 q.2 := by
  classical
  rcases K.eq_empty_or_nonempty with h | hne
  · exact ⟨∅, by simp [h]⟩
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hne continuous_id.continuousOn
  let D := {q : ℝ × ℝ | IsGap K q.1 q.2}
  let E := insert a (insert b (Prod.fst '' D ∪ Prod.snd '' D))
  have hE : E.Finite := (((hD.image Prod.fst).union (hD.image Prod.snd)).insert b).insert a
  have hEK : E ⊆ K := by
    rintro _ (rfl | rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact ha
    · exact hb
    · exact hq.left_mem
    · exact hq.right_mem
  have haE : a ∈ E := mem_insert _ _
  have hbE : b ∈ E := mem_insert_of_mem _ (mem_insert _ _)
  let P := {q : ℝ × ℝ | q ∈ E ×ˢ E ∧ Icc q.1 q.2 ⊆ K}
  have hP : P.Finite := (hE.prod hE).subset fun _ hq ↦ hq.1
  refine ⟨hP.toFinset, Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨l, hl, hlmax⟩ := Set.exists_max_image (E ∩ Iic x) id (hE.inter_of_left _)
      ⟨a, haE, hmin hx⟩
    obtain ⟨r, hr, hrmin⟩ := Set.exists_min_image (E ∩ Ici x) id (hE.inter_of_left _)
      ⟨b, hbE, hmax hx⟩
    suffices hIcc : Icc l r ⊆ K from
      mem_iUnion₂.2 ⟨(l, r), hP.mem_toFinset.2 ⟨⟨hl.1, hr.1⟩, hIcc⟩, hl.2, hr.2⟩
    intro y hy
    by_contra hyK
    obtain ⟨s, t, hgap, hst⟩ := exists_gap_of_not_mem_between hK ha hb
      ((hmin (hEK hl.1)).trans hy.1) (hy.2.trans (hmax (hEK hr.1))) hyK
    have hsE : s ∈ E := mem_insert_of_mem _ (mem_insert_of_mem _ (Or.inl ⟨(s, t), hgap, rfl⟩))
    have htE : t ∈ E := mem_insert_of_mem _ (mem_insert_of_mem _ (Or.inr ⟨(s, t), hgap, rfl⟩))
    rcases le_total x y with h | h
    · have hxs : x ≤ s := by
        by_contra! hxs
        exact hgap.not_mem x ⟨hxs, h.trans_lt hst.2⟩ hx
      exact hst.1.not_ge (hy.2.trans (hrmin s ⟨hsE, hxs⟩))
    · have htx : t ≤ x := by
        by_contra! htx
        exact hgap.not_mem x ⟨hst.1.trans_le h, htx⟩ hx
      exact hst.2.not_ge ((hlmax t ⟨htE, htx⟩).trans hy.1)
  · intro x hx
    obtain ⟨q, hq, hx⟩ := mem_iUnion₂.1 hx
    exact (hP.mem_toFinset.1 hq).2 hx

/-- The closure on each label of an infinite component is a finite union of closed intervals,
including possible singletons. Each vertex window may include either endpoint. -/
theorem exists_finset_Icc_eq_closure_component_slice_of [Finite ι] [Finite κ]
    {t : ℝ} {S : Set (ι × ℝ)} (hS : G.HasWindowBounds t S) {u : ι × ℝ}
    (hinf : (G.comp (G.edgesOn S) u).Infinite) (i : ι) :
    ∃ I : Finset (ℝ × ℝ),
      closure (G.componentSliceOf (G.edgesOn S) u i) = ⋃ q ∈ I, Icc q.1 q.2 := by
  have hK : IsCompact (closure (G.componentSliceOf (G.edgesOn S) u i)) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure
      (G.closure_componentSlice_subset_window hS hinf i)
  exact exists_finset_Icc_eq_of_finite_gaps hK (G.finite_gap_pairs hS hinf i)

/-- The closure on some label of a single infinite component contains an open interval,
regardless of which window endpoints are included. -/
theorem exists_Ioo_subset_closure_component_slice_of [Finite ι] [Finite κ]
    {t : ℝ} {S : Set (ι × ℝ)} (hS : G.HasWindowBounds t S) {u : ι × ℝ}
    (hinf : (G.comp (G.edgesOn S) u).Infinite) :
    ∃ i : ι, ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ closure (G.componentSliceOf (G.edgesOn S) u i) := by
  obtain ⟨i, hi⟩ : ∃ i, (G.componentSliceOf (G.edgesOn S) u i).Infinite := by
    by_contra! h
    apply hinf ((finite_iUnion fun i ↦ (h i).image (Prod.mk i)).subset ?_)
    intro v hv
    exact mem_iUnion_of_mem v.1 ⟨v.2, hv, rfl⟩
  obtain ⟨I, hI⟩ := G.exists_finset_Icc_eq_closure_component_slice_of hS hinf i
  by_cases h : ∃ q ∈ I, q.1 < q.2
  · obtain ⟨q, hq, hlt⟩ := h
    refine ⟨i, q.1, q.2, hlt, fun x hx ↦ ?_⟩
    rw [hI]
    exact mem_iUnion₂.2 ⟨q, hq, Ioo_subset_Icc_self hx⟩
  · have hfin : (⋃ q ∈ I, Icc q.1 q.2).Finite := I.finite_toSet.biUnion fun q hq ↦ by
      refine (finite_singleton q.1).subset fun x hx ↦ mem_singleton_iff.2 ?_
      exact le_antisymm (hx.2.trans (le_of_not_gt fun hlt ↦ h ⟨q, hq, hlt⟩)) hx.1
    exact (hi ((hI.symm ▸ hfin).subset subset_closure)).elim

/-- The closure on each label of an infinite closed-window component is a finite union of
closed intervals, including possible singletons. -/
theorem exists_finset_Icc_eq_closure_component_slice [Finite ι] [Finite κ] {t : ℝ} {u : ι × ℝ}
    (hinf : (G.comp (G.edges t) u).Infinite) (i : ι) :
    ∃ I : Finset (ℝ × ℝ), closure (G.componentSlice t u i) = ⋃ q ∈ I, Icc q.1 q.2 :=
  G.exists_finset_Icc_eq_closure_component_slice_of (t := t) (S := {v | G.Active t v})
    ⟨fun _ hlo hhi ↦ ⟨hlo.le, hhi.le⟩, fun _ hv ↦ hv⟩ hinf i

/-- The closure on some label of a single infinite closed-window component contains an open
interval. -/
theorem exists_Ioo_subset_closure_component_slice [Finite ι] [Finite κ]
    {t : ℝ} {u : ι × ℝ} (hinf : (G.comp (G.edges t) u).Infinite) :
    ∃ i : ι, ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ closure (G.componentSlice t u i) :=
  G.exists_Ioo_subset_closure_component_slice_of (t := t) (S := {v | G.Active t v})
    ⟨fun _ hlo hhi ↦ ⟨hlo.le, hhi.le⟩, fun _ hv ↦ hv⟩ hinf

end TDCSG.CriticalRadius.IntervalSystem

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.AlgebraicContacts
public import TDCSG.CriticalRadius.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Unbounded paths in strips

For a directed graph with heights, a vertex is active when its centre is within a prescribed
distance of the phase. Suppose the phase space is proper (closed balls are compact) and
the graph admits arbitrarily high translations with dense shifts of the centres. If active
paths reach arbitrarily large heights at a radius where arbitrarily small phase perturbations
can deactivate all contacts reachable from any fixed vertex, they do so at some smaller radius.
-/

@[expose] public section

open Filter Metric Set
open scoped InnerProductSpace Topology

namespace TDCSG.CriticalRadius

/-- A directed graph with centres in a normed additive group and finite sets of vertices
when both height and centre are bounded. -/
structure StripGraph (V : Type*) (E : Type := ℂ) [NormedAddCommGroup E] where
  /-- The centre determining whether a vertex is active. -/
  center : V → E
  /-- The integer height of a vertex. -/
  height : V → ℤ
  /-- The directed edge relation. -/
  Adj : V → V → Prop
  /-- A uniform positive upper bound on height increase along an edge. -/
  step : ℤ
  /-- The height increase bound is positive. -/
  step_pos : 0 < step
  /-- An edge can increase height by at most `step`. -/
  height_le : ∀ ⦃u v⦄, Adj u v → height v ≤ height u + step
  /-- Vertices with bounded height and bounded centres form a finite set. -/
  finite_vertices : ∀ (l L : ℤ) (x : E) (r : ℝ),
    {v | l ≤ height v ∧ height v ≤ L ∧ dist x (center v) ≤ r}.Finite

namespace StripGraph

variable {V : Type*}

section

variable {E : Type} [NormedAddCommGroup E] (G : StripGraph V E)

/-- A graph automorphism translating all centres and all heights. -/
structure Translation where
  /-- The underlying permutation of vertices. -/
  equiv : V ≃ V
  /-- The shift of the centres. -/
  shift : E
  /-- The shift of the heights. -/
  rise : ℤ
  /-- The same shift applies to all centres. -/
  center_apply : ∀ v, G.center (equiv v) = G.center v + shift
  /-- The same rise applies to all heights. -/
  height_apply : ∀ v, G.height (equiv v) = G.height v + rise
  /-- The vertex permutation preserves edges in both directions. -/
  adj_iff : ∀ u v, G.Adj (equiv u) (equiv v) ↔ G.Adj u v

/-- Translations approximate any phase shift at arbitrarily large positive heights. -/
def HasTranslations : Prop :=
  ∀ (z : E) (ε : ℝ), 0 < ε → ∀ m : ℤ, ∃ T : G.Translation,
    dist T.shift z < ε ∧ m ≤ T.rise

/-- A finite directed path all of whose vertices satisfy `P`. -/
inductive Path (P : V → Prop) : V → V → Prop
  /-- A path consisting of one vertex. -/
  | nil {v : V} : P v → Path P v v
  /-- Extend a path by prepending an edge. -/
  | cons {u v w : V} : P u → G.Adj u v → Path P v w → Path P u w

/-- A vertex is active when its centre is at distance at most `r` from the phase. -/
def Active (x : E) (r : ℝ) (v : V) : Prop := dist x (G.center v) ≤ r

/-- A vertex connects by active paths to arbitrarily high vertices. -/
def ReachesUnbounded (x : E) (r : ℝ) (u : V) : Prop :=
  ∀ L : ℤ, ∃ v, L ≤ G.height v ∧ G.Path (G.Active x r) u v

/-- The phase can be perturbed by an arbitrarily small amount to deactivate every
contact reachable from a fixed source in the underlying graph. -/
def CanAvoidContacts (r : ℝ) : Prop :=
  ∀ (u : V) (x : E) ⦃ε : ℝ⦄, 0 < ε →
    ∃ y ∈ ball x ε, ∀ v, G.Path (fun _ ↦ True) u v →
      dist x (G.center v) = r → r < dist y (G.center v)

namespace Path

variable {G} {P Q : V → Prop} {u v w : V}

/-- Every path's initial vertex satisfies its vertex predicate. -/
theorem source (h : G.Path P u v) : P u := by
  cases h with
  | nil hu | cons hu _ _ => exact hu

/-- Every path's terminal vertex satisfies its vertex predicate. -/
theorem target (h : G.Path P u v) : P v := by
  induction h with
  | nil hv => exact hv
  | cons _ _ _ ih => exact ih

/-- Paths compose by concatenation. -/
theorem trans (h : G.Path P u v) (h' : G.Path P v w) : G.Path P u w := by
  induction h with
  | nil => exact h'
  | cons hu huv _ ih => exact .cons hu huv (ih h')

/-- A vertex map preserving edges and vertex predicates maps paths to paths. -/
theorem map (h : G.Path P u v) {f : V → V}
    (hf : ∀ a b, G.Adj a b → G.Adj (f a) (f b))
    (hP : ∀ a, P a → Q (f a)) : G.Path Q (f u) (f v) := by
  induction h with
  | nil ha => exact .nil (hP _ ha)
  | cons ha hab _ ih => exact .cons (hP _ ha) (hf _ _ hab) ih

/-- A path remains valid when its vertex predicate is weakened. -/
theorem mono (h : G.Path P u v) (hP : ∀ a, P a → Q a) : G.Path Q u v :=
  h.map (f := id) (fun _ _ h ↦ h) hP

/-- To weaken a path predicate, it suffices to check vertices reachable from its source. -/
theorem mono_of_reachable (h : G.Path P u v)
    (hP : ∀ a, G.Path (fun _ ↦ True) u a → P a → Q a) : G.Path Q u v := by
  induction h with
  | nil ha => exact .nil (hP _ (.nil trivial) ha)
  | cons ha hab _ ih =>
    exact .cons (hP _ (.nil trivial) ha) hab (ih fun a h ↦ hP a (.cons trivial hab h))

/-- Truncating upon first reaching height at least `L` bounds the heights along a path. -/
theorem exists_bounded_prefix (h : G.Path P u v) {L : ℤ}
    (hu : G.height u ≤ L + G.step) (hv : L ≤ G.height v) :
    ∃ w, L ≤ G.height w ∧ G.Path (fun a ↦ P a ∧ G.height a ≤ L + G.step) u w := by
  induction h with
  | nil ha => exact ⟨_, hv, .nil ⟨ha, hu⟩⟩
  | @cons a b c ha hab _ ih =>
    by_cases hLa : L ≤ G.height a
    · exact ⟨a, hLa, .nil ⟨ha, hu⟩⟩
    · obtain ⟨w, hw, hp⟩ := ih (by have := G.height_le hab; omega) hv
      exact ⟨w, hw, .cons ⟨ha, hu⟩ hab hp⟩

private theorem stays_above_or_exists_last_entrance (h : G.Path P u v) {k : ℤ}
    (hv : k ≤ G.height v) :
    G.Path (fun a ↦ P a ∧ k ≤ G.height a) u v ∨
      ∃ w, k ≤ G.height w ∧ G.height w < k + G.step ∧ G.Path P u w ∧
        G.Path (fun a ↦ P a ∧ k ≤ G.height a) w v := by
  induction h with
  | nil ha => exact Or.inl (.nil ⟨ha, hv⟩)
  | @cons a b c ha hab _ ih =>
    obtain hb | ⟨w, hw, hw', hp, htail⟩ := ih hv
    · by_cases hka : k ≤ G.height a
      · exact Or.inl (.cons ⟨ha, hka⟩ hab hb)
      · refine Or.inr ⟨b, hb.source.2, ?_, .cons ha hab (.nil hb.source.1), hb⟩
        have := G.height_le hab
        omega
    · exact Or.inr ⟨w, hw, hw', .cons ha hab hp, htail⟩

/-- A path starting below `k` and ending at or above `k` has a last entrance into the
heights at least `k`. The entrance vertex has height less than `k + G.step`. -/
theorem exists_last_entrance (h : G.Path P u v) {k : ℤ}
    (hu : G.height u < k) (hv : k ≤ G.height v) :
    ∃ w, k ≤ G.height w ∧ G.height w < k + G.step ∧ G.Path P u w ∧
      G.Path (fun a ↦ P a ∧ k ≤ G.height a) w v :=
  (h.stays_above_or_exists_last_entrance hv).resolve_left fun h' ↦ hu.not_ge h'.source.2

end Path

/-- A walk in active vertices with heights unbounded above gives unbounded active reach
from its first vertex. -/
theorem reachesUnbounded_of_walk {p : E} {r : ℝ} (v : ℕ → V)
    (hv : ∀ i, G.Active p r (v i)) (hstep : ∀ i, G.Adj (v i) (v (i + 1)))
    (hunbounded : ¬ BddAbove (range fun i ↦ G.height (v i))) :
    G.ReachesUnbounded p r (v 0) := by
  have hpath (i : ℕ) : G.Path (G.Active p r) (v 0) (v i) := by
    induction i with
    | zero => exact .nil (hv 0)
    | succ i ih => exact ih.trans (.cons (hv i) (hstep i) (.nil (hv (i + 1))))
  intro L
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := not_bddAbove_iff.1 hunbounded L
  exact ⟨v i, hi.le, hpath i⟩

namespace Translation

variable {G} (T : G.Translation)

/-- The activity condition is invariant under simultaneous translation of phase and vertex. -/
theorem active_iff {x : E} {r : ℝ} {v : V} :
    G.Active x r (T.equiv v) ↔ G.Active (x - T.shift) r v := by
  simp only [Active, T.center_apply, dist_eq_norm]
  abel_nf

/-- Translating a path is equivalent to translating its vertex predicate. -/
theorem path_iff {P Q : V → Prop} {u v : V} (hP : ∀ a, Q (T.equiv a) ↔ P a) :
    G.Path Q (T.equiv u) (T.equiv v) ↔ G.Path P u v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map (fun a b ↦ (T.adj_iff a b).2) (fun a ↦ (hP a).2)⟩
  have h' := h.map (f := T.equiv.symm) (Q := P) (fun a b hab ↦
    (T.adj_iff (T.equiv.symm a) (T.equiv.symm b)).1 (by simpa using hab))
    (fun a ha ↦ (hP (T.equiv.symm a)).1 (by simpa using ha))
  simpa using h'

/-- Shifting a last-entrance path down by a translation's rise. -/
theorem untranslate_tail {x : E} {r : ℝ} {u v : V}
    (h : G.Path (fun a ↦ G.Active x r a ∧ T.rise ≤ G.height a) u v) :
    G.Path (fun a ↦ G.Active (x - T.shift) r a ∧ 0 ≤ G.height a) (T.equiv.symm u)
      (T.equiv.symm v) := by
  apply (T.path_iff (Q := fun a ↦ G.Active x r a ∧ T.rise ≤ G.height a) ?_).1
  · simpa using h
  intro a
  have hk : T.rise ≤ G.height a + T.rise ↔ 0 ≤ G.height a := by omega
  rw [T.active_iff, T.height_apply, hk]

end Translation

/-- A source starts at height in `[0, G.step)` and reaches height at least `L` by an active
path that stays at nonnegative heights. -/
def sources (x : E) (r : ℝ) (L : ℤ) : Set V :=
  {u | 0 ≤ G.height u ∧ G.height u < G.step ∧
    ∃ v, L ≤ G.height v ∧ G.Path (fun a ↦ G.Active x r a ∧ 0 ≤ G.height a) u v}

/-- Sources lie in a bounded strip and are finite. -/
theorem finite_sources (x : E) (r : ℝ) (L : ℤ) : (G.sources x r L).Finite :=
  (G.finite_vertices 0 G.step x r).subset fun _ ⟨hu, hu', _, _, hp⟩ ↦
    ⟨hu, hu'.le, hp.source.1⟩

/-- Increasing the target height can only remove sources. -/
theorem sources_anti {x : E} {r : ℝ} {L M : ℤ} (h : L ≤ M) :
    G.sources x r M ⊆ G.sources x r L :=
  fun _ ⟨hu, hu', v, hv, hp⟩ ↦ ⟨hu, hu', v, h.trans hv, hp⟩

/-- At a fixed target height a source can be witnessed using a bounded strip. -/
theorem mem_sources_iff_exists_bounded_path {x : E} {r : ℝ} {L : ℤ} {u : V}
    (hL : G.step ≤ L) :
    u ∈ G.sources x r L ↔ 0 ≤ G.height u ∧ G.height u < G.step ∧
      ∃ v, L ≤ G.height v ∧
        G.Path (fun a ↦ (G.Active x r a ∧ 0 ≤ G.height a) ∧ G.height a ≤ L + G.step)
          u v := by
  constructor
  · rintro ⟨hu, hu', v, hv, hp⟩
    exact ⟨hu, hu', hp.exists_bounded_prefix (by omega) hv⟩
  · rintro ⟨hu, hu', v, hv, hp⟩
    exact ⟨hu, hu', v, hv, hp.mono fun _ ha ↦ ha.1⟩

/-- Within a bounded height interval, perturbing the phase slightly does not activate
any previously inactive vertex. -/
theorem eventually_active_subset (x : E) (r : ℝ) (l L : ℤ) :
    ∀ᶠ y in 𝓝 x, ∀ v, l ≤ G.height v → G.height v ≤ L →
      G.Active y r v → G.Active x r v := by
  let S := {v | l ≤ G.height v ∧ G.height v ≤ L ∧ dist x (G.center v) ≤ r + 1}
  have hS : S.Finite := G.finite_vertices l L x (r + 1)
  have hlocal : ∀ᶠ y in 𝓝 x, ∀ v ∈ S, G.Active y r v → G.Active x r v := by
    apply hS.eventually_all.2
    intro v _
    by_cases h : G.Active x r v
    · exact Eventually.of_forall fun _ _ ↦ h
    · have hopen : IsOpen {y : E | r < dist y (G.center v)} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have hx : x ∈ {y : E | r < dist y (G.center v)} := lt_of_not_ge h
      filter_upwards [hopen.mem_nhds hx] with y hy hactive
      exact ((show r < dist y (G.center v) from hy).not_ge hactive).elim
  filter_upwards [hlocal, ball_mem_nhds x zero_lt_one] with y hy hy' v hv₁ hv₂ hv
  have hxy : dist x y < 1 := by simpa only [mem_ball, dist_comm] using hy'
  have hdist := dist_triangle x y (G.center v)
  have hav : dist y (G.center v) ≤ r := hv
  exact hy v ⟨hv₁, hv₂, by linarith only [hdist, hxy, hav]⟩ hv

/-- The source set can only lose vertices under sufficiently small phase perturbations. -/
theorem eventually_sources_subset (x : E) (r : ℝ) {L : ℤ} (hL : G.step ≤ L) :
    ∀ᶠ y in 𝓝 x, G.sources y r L ⊆ G.sources x r L := by
  filter_upwards [G.eventually_active_subset x r 0 (L + G.step)] with y hy u hu
  obtain ⟨hu₁, hu₂, v, hv, hp⟩ := (G.mem_sources_iff_exists_bounded_path hL).1 hu
  exact ⟨hu₁, hu₂, v, hv, hp.mono fun a ha ↦ ⟨hy a ha.1.2 ha.2 ha.1.1, ha.1.2⟩⟩

private theorem dist_sub_shift (x d y : E) : dist (x - d) y = dist d (x - y) := by
  rw [dist_comm d, dist_eq_norm, dist_eq_norm]
  congr 1
  abel

/-- The terminal part of a path crossing a translation's rise gives a source at the
corresponding translated phase. -/
theorem Translation.exists_prefix_to_source {G : StripGraph V E} (T : G.Translation)
    {x : E} {r : ℝ} {u v : V} {P : V → Prop} {L : ℤ} (hL : 0 ≤ L) (hu : G.height u < T.rise)
    (hv : T.rise + L ≤ G.height v) (hp : G.Path P u v) (hP : ∀ a, P a → G.Active x r a) :
    ∃ w ∈ G.sources (x - T.shift) r L, G.Path P u (T.equiv w) := by
  obtain ⟨w, hw, hw', hpre, htail⟩ := hp.exists_last_entrance hu (by omega)
  have hw_eq := T.height_apply (T.equiv.symm w)
  have hv_eq := T.height_apply (T.equiv.symm v)
  simp only [Equiv.apply_symm_apply] at hw_eq hv_eq
  refine ⟨T.equiv.symm w, ⟨by omega, by omega, T.equiv.symm v, by omega,
    T.untranslate_tail (htail.mono fun a ha ↦ ⟨hP a ha.1, ha.2⟩)⟩, ?_⟩
  simpa using hpre

/-- One phase with an unbounded active path supplies sources at every phase and target height. -/
theorem sources_nonempty (hT : G.HasTranslations) {r : ℝ}
    (hr : ∃ x u, G.ReachesUnbounded x r u) (x : E) {L : ℤ} (hL : G.step ≤ L) :
    (G.sources x r L).Nonempty := by
  obtain ⟨y, u, hu⟩ := hr
  obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.1 (G.eventually_sources_subset x r hL)
  obtain ⟨T, hclose, hheight⟩ := hT (y - x) ε hε (G.height u + 1)
  obtain ⟨v, hv, hp⟩ := hu (T.rise + L)
  have h₀ := G.step_pos
  obtain ⟨w, hw, _⟩ := T.exists_prefix_to_source (x := y) (r := r)
    (by omega) (by omega) hv hp (fun _ h ↦ h)
  exact ⟨w, hsub (by rwa [dist_sub_shift]) hw⟩

/-- Along a continuous family of phases, some neighbourhood has a common source set for
all sufficiently high targets. -/
theorem exists_eventually_sources_eq_of_continuous {X : Type*} [TopologicalSpace X]
    [Nonempty X] (f : X → E) (hf : Continuous f) (r : ℝ) :
    ∃ x : X, ∃ L : ℤ, G.step ≤ L ∧
      ∀ᶠ y in 𝓝 x, ∀ M ≥ L, G.sources (f y) r M = G.sources (f x) r L := by
  classical
  let P (m : ℕ) := ∃ x : X, ∃ L : ℤ, G.step ≤ L ∧ (G.sources (f x) r L).ncard = m
  have hex : ∃ m, P m := ⟨_, Classical.choice ‹Nonempty X›, G.step, le_rfl, rfl⟩
  obtain ⟨x, L, hL, hmin⟩ := Nat.find_spec hex
  refine ⟨x, L, hL, ?_⟩
  filter_upwards [hf.continuousAt.eventually (G.eventually_sources_subset (f x) r hL)]
    with y hy M hM
  have hsub := (G.sources_anti hM).trans hy
  refine eq_of_subset_of_ncard_le hsub ?_ (G.finite_sources (f x) r L)
  rw [hmin]
  exact Nat.find_min' hex ⟨y, M, hL.trans hM, rfl⟩

/-- Some neighbourhood has a common source set for all sufficiently high targets. -/
theorem exists_eventually_sources_eq (r : ℝ) :
    ∃ x : E, ∃ L : ℤ, G.step ≤ L ∧
      ∀ᶠ y in 𝓝 x, ∀ M ≥ L, G.sources y r M = G.sources x r L :=
  G.exists_eventually_sources_eq_of_continuous id continuous_id r

/-- Sources persisting at nearby phases have paths through strictly active vertices at the
original phase. -/
theorem exists_strict_path_of_eventually_mem_sources {x : E} {r : ℝ} {L : ℤ} {u : V}
    (havoid : G.CanAvoidContacts r) (hL : G.step ≤ L)
    (hu : ∀ᶠ y in 𝓝 x, u ∈ G.sources y r L) :
    ∃ v, L ≤ G.height v ∧ G.Path (fun a ↦ dist x (G.center a) < r) u v := by
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.1
    (hu.and (G.eventually_active_subset x r 0 (L + G.step)))
  obtain ⟨y, hy, hyavoid⟩ := havoid u x hε
  obtain ⟨_, _, v, hv, hp⟩ :=
    (G.mem_sources_iff_exists_bounded_path hL).1 (hnear (mem_ball.1 hy)).1
  refine ⟨v, hv, hp.mono_of_reachable fun a hua ha ↦ ?_⟩
  exact ((hnear (mem_ball.1 hy)).2 a ha.1.2 ha.2 ha.1.1).lt_of_ne
    fun h ↦ (hyavoid a hua h).not_ge ha.1.1

/-- A strictly active path remains active at a smaller radius for all phases near the original
phase. -/
theorem Path.exists_lt_eventually_active {G : StripGraph V E} {x : E} {r : ℝ} {u v : V}
    (h : G.Path (fun a ↦ dist x (G.center a) < r) u v) :
    ∃ s < r, ∀ᶠ y in 𝓝 x, G.Path (G.Active y s) u v := by
  have hvertex (a : V) (ha : dist x (G.center a) < r) :
      ∃ s < r, ∀ᶠ y in 𝓝 x, G.Active y s a := by
    obtain ⟨s, hs₁, hs₂⟩ := exists_between ha
    have hopen : IsOpen {y : E | dist y (G.center a) < s} :=
      isOpen_lt (continuous_id.dist continuous_const) continuous_const
    have he : ∀ᶠ y in 𝓝 x, dist y (G.center a) < s := hopen.mem_nhds hs₁
    exact ⟨s, hs₂, he.mono fun _ hy ↦ hy.le⟩
  induction h with
  | @nil a ha =>
    obtain ⟨s, hs, ht⟩ := hvertex a ha
    exact ⟨s, hs, ht.mono fun _ h ↦ .nil h⟩
  | @cons a b c ha hab _ ih =>
    obtain ⟨s, hs, ht⟩ := hvertex a ha
    obtain ⟨s', hs', ht'⟩ := ih
    refine ⟨max s s', max_lt hs hs', ?_⟩
    filter_upwards [ht, ht'] with y hy hy'
    exact .cons (hy.trans (le_max_left _ _)) hab (hy'.mono fun _ hz ↦ hz.trans (le_max_right _ _))

/-- A bridge is an active path to a translated source, whose untranslated phase belongs to
the prescribed set of phases. -/
def HasBridge (B : Set E) (S : Set V) (x : E) (r : ℝ) (u : V) : Prop :=
  ∃ T : G.Translation, 1 ≤ T.rise ∧ x - T.shift ∈ B ∧
    ∃ v ∈ S, G.Path (G.Active x r) u (T.equiv v)

/-- Bridges persist when the radius increases. -/
theorem HasBridge.mono {G : StripGraph V E} {B : Set E} {S : Set V}
    {x : E} {s t : ℝ} {u : V} (h : G.HasBridge B S x s u) (hst : s ≤ t) :
    G.HasBridge B S x t u := by
  obtain ⟨T, hT, hx, v, hv, hp⟩ := h
  exact ⟨T, hT, hx, v, hv, hp.mono fun _ ha ↦ ha.trans hst⟩

/-- If every source has an active bridge at every phase in a set, then each source reaches
arbitrarily high vertices. -/
theorem reachesUnbounded_of_forall_hasBridge {B : Set E} {S : Set V} {r : ℝ}
    (hS : ∀ u ∈ S, 0 ≤ G.height u)
    (h : ∀ x ∈ B, ∀ u ∈ S, G.HasBridge B S x r u) {x : E} (hx : x ∈ B)
    {u : V} (hu : u ∈ S) : G.ReachesUnbounded x r u := by
  have height_reachable (N : ℕ) : ∀ x ∈ B, ∀ u ∈ S,
      ∃ v, (N : ℤ) ≤ G.height v ∧ G.Path (G.Active x r) u v := by
    induction N with
    | zero =>
      intro x hx u hu
      obtain ⟨_, _, _, _, _, hp⟩ := h x hx u hu
      exact ⟨u, hS u hu, .nil hp.source⟩
    | succ N ih =>
      intro x hx u hu
      obtain ⟨T, hT, hx', w, hw, hp⟩ := h x hx u hu
      obtain ⟨v, hv, hpath⟩ := ih (x - T.shift) hx' w hw
      refine ⟨T.equiv v, ?_, hp.trans ((T.path_iff fun _ ↦ T.active_iff).2 hpath)⟩
      rw [T.height_apply]
      omega
  intro L
  obtain ⟨v, hv, hp⟩ := height_reachable L.toNat x hx u hu
  exact ⟨v, by omega, hp⟩

/-- An increasing family of properties holding near each point at some parameter below
`r` holds on the whole compact set at a common parameter below `r`. -/
theorem exists_uniform_lt_of_eventually {X : Type*} [TopologicalSpace X]
    {B : Set X} {r : ℝ} {P : ℝ → X → Prop} (hB : IsCompact B)
    (hmono : ∀ ⦃s t⦄, s ≤ t → ∀ ⦃x⦄, P s x → P t x)
    (h : ∀ x ∈ B, ∃ s < r, ∀ᶠ y in 𝓝 x, P s y) :
    ∃ s < r, ∀ x ∈ B, P s x := by
  let U (s : Iio r) := interior {x | P (s : ℝ) x}
  have hU : Monotone U := fun _ _ hs ↦ interior_mono fun _ hx ↦ hmono hs hx
  have hcover : B ⊆ ⋃ s, U s := by
    intro x hx
    obtain ⟨s, hs, hnear⟩ := h x hx
    exact mem_iUnion.2 ⟨⟨s, hs⟩, mem_interior_iff_mem_nhds.2 hnear⟩
  have hdir : Directed (· ⊆ ·) U := by
    intro s t
    exact ⟨⟨max (s : ℝ) t, max_lt s.2 t.2⟩, hU (le_max_left _ _), hU (le_max_right _ _)⟩
  have : Nonempty (Iio r) := ⟨⟨r - 1, by simp⟩⟩
  obtain ⟨s, hs⟩ := hB.elim_directed_cover U (fun _ ↦ isOpen_interior) hcover hdir
  exact ⟨s, s.2, fun x hx ↦ interior_subset (hs hx)⟩

/-- A finite set of local properties that each hold below `r` share a common parameter
below `r` when they are increasing in the parameter. -/
theorem exists_lt_eventually_forall_mem {X I : Type*} [TopologicalSpace X]
    {S : Set I} {r : ℝ} {x : X} {P : ℝ → X → I → Prop} (hS : S.Finite) (hS' : S.Nonempty)
    (hmono : ∀ ⦃s t⦄, s ≤ t → ∀ ⦃y i⦄, P s y i → P t y i)
    (h : ∀ u ∈ S, ∃ s < r, ∀ᶠ y in 𝓝 x, P s y u) :
    ∃ s < r, ∀ᶠ y in 𝓝 x, ∀ u ∈ S, P s y u := by
  classical
  have := hS.fintype
  have : Nonempty S := let ⟨u, hu⟩ := hS'; ⟨⟨u, hu⟩⟩
  choose s hs hnear using fun u : S ↦ h u u.2
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  refine ⟨s u, hs u, hS.eventually_all.2 ?_⟩
  intro v hv
  exact (hnear ⟨v, hv⟩).mono fun _ hy ↦ hmono (hu ⟨v, hv⟩ (Finset.mem_univ _)) hy

/-- Local bridges at radii below `r` give a common smaller radius on a compact set of
phases and a finite set of sources. -/
theorem exists_uniform_lt_hasBridge {B : Set E} {S : Set V} {r : ℝ}
    (hB : IsCompact B) (hS : S.Finite) (hS' : S.Nonempty)
    (h : ∀ x ∈ B, ∀ u ∈ S, ∃ s < r, ∀ᶠ y in 𝓝 x, G.HasBridge B S y s u) :
    ∃ s < r, ∀ x ∈ B, ∀ u ∈ S, G.HasBridge B S x s u :=
  exists_uniform_lt_of_eventually hB (P := fun s x ↦ ∀ u ∈ S, G.HasBridge B S x s u)
    (fun {_ _} hst {_} hx u hu ↦ (hx u hu).mono hst) fun x hx ↦
      exists_lt_eventually_forall_mem hS hS' (fun {_ _} hst {_ _} hb ↦ hb.mono hst) (h x hx)

private theorem exists_uniform_bridge_on_closedBall_of_strict_paths [ProperSpace E]
    (hT : G.HasTranslations) {r : ℝ}
    (hstrict : ∀ (x : E) (u : V) (L : ℤ), G.step ≤ L → G.ReachesUnbounded x r u →
      (∀ᶠ y in 𝓝 x, u ∈ G.sources y r L) →
      ∃ v, L ≤ G.height v ∧ G.Path (fun a ↦ dist x (G.center a) < r) u v)
    {a : E} {ε : ℝ} (hε : 0 < ε)
    {L : ℤ} (hL : G.step ≤ L)
    (hstable : ∀ x ∈ ball a ε, ∀ M ≥ L, G.sources x r M = G.sources a r L)
    (hS : (G.sources a r L).Nonempty) :
    ∃ s < r, ∀ x ∈ closedBall a (ε / 2), ∀ u ∈ G.sources a r L,
      G.HasBridge (closedBall a (ε / 2)) (G.sources a r L) x s u := by
  let S := G.sources a r L
  have hρ : 0 < ε / 2 := by positivity
  have hρε : ε / 2 < ε := by linarith
  apply G.exists_uniform_lt_hasBridge (isCompact_closedBall _ _) (G.finite_sources a r L) hS
  intro x hx u hu
  have hx' : x ∈ ball a ε := (closedBall_subset_ball hρε) hx
  obtain ⟨T, hd, hk⟩ := hT (x - a) (ε / 2) hρ G.step
  have hL' : L ≤ T.rise + L := by have := G.step_pos; omega
  have hmem : ∀ᶠ y in 𝓝 x, u ∈ G.sources y r (T.rise + L) := by
    filter_upwards [isOpen_ball.mem_nhds hx'] with y hy
    rw [hstable y hy _ hL']
    exact hu
  have hunbounded : G.ReachesUnbounded x r u := by
    intro M
    have hsource : u ∈ G.sources x r (max L M) := by
      rwa [hstable x hx' _ (le_max_left _ _)]
    obtain ⟨_, _, v, hv, hp⟩ := hsource
    exact ⟨v, (le_max_right _ _).trans hv, hp.mono fun _ ha ↦ ha.1⟩
  obtain ⟨v, hv, hp⟩ := hstrict x u (T.rise + L) (hL.trans hL') hunbounded hmem
  have hu' : G.height u < G.step := hu.2.1
  obtain ⟨w, hw, hpref⟩ := T.exists_prefix_to_source (x := x) (r := r)
    (by have := G.step_pos; omega) (hu'.trans_le hk) hv hp (fun _ ha ↦ ha.le)
  have hphase : x - T.shift ∈ ball a (ε / 2) := by
    rwa [mem_ball, dist_sub_shift]
  have hwS : w ∈ S := by
    rw [hstable _ (ball_subset_ball hρε.le hphase) _ le_rfl] at hw
    exact hw
  obtain ⟨s, hs, hnear⟩ := hpref.exists_lt_eventually_active
  have hopen : IsOpen {y : E | y - T.shift ∈ ball a (ε / 2)} :=
    isOpen_ball.preimage (continuous_id.sub continuous_const)
  have hnear' : ∀ᶠ y in 𝓝 x, y - T.shift ∈ ball a (ε / 2) := hopen.mem_nhds hphase
  refine ⟨s, hs, ?_⟩
  filter_upwards [hnear, hnear'] with y hy hy'
  exact ⟨T, by have := G.step_pos; omega, ball_subset_closedBall hy', w, hwS, hy⟩

/-- A common source set on an open ball can be continued at a smaller radius uniformly
on the closed ball of half the radius. -/
theorem exists_uniform_bridge_on_closedBall [ProperSpace E] (hT : G.HasTranslations)
    {r : ℝ} (havoid : G.CanAvoidContacts r) {a : E} {ε : ℝ} (hε : 0 < ε)
    {L : ℤ} (hL : G.step ≤ L)
    (hstable : ∀ x ∈ ball a ε, ∀ M ≥ L, G.sources x r M = G.sources a r L)
    (hS : (G.sources a r L).Nonempty) :
    ∃ s < r, ∀ x ∈ closedBall a (ε / 2), ∀ u ∈ G.sources a r L,
      G.HasBridge (closedBall a (ε / 2)) (G.sources a r L) x s u :=
  G.exists_uniform_bridge_on_closedBall_of_strict_paths hT
    (fun _ _ _ hL' _ hu ↦ G.exists_strict_path_of_eventually_mem_sources havoid hL' hu)
    hε hL hstable hS

/-- If unbounded sources that persist near a phase have strictly active paths to their target
heights, unbounded reach persists at a smaller radius. -/
theorem exists_lt_reachesUnbounded_of_strict_paths [ProperSpace E] (hT : G.HasTranslations)
    {r : ℝ}
    (hstrict : ∀ (x : E) (u : V) (L : ℤ), G.step ≤ L → G.ReachesUnbounded x r u →
      (∀ᶠ y in 𝓝 x, u ∈ G.sources y r L) →
      ∃ v, L ≤ G.height v ∧ G.Path (fun a ↦ dist x (G.center a) < r) u v)
    (hr : ∃ x u, G.ReachesUnbounded x r u) : ∃ s < r, ∃ x u, G.ReachesUnbounded x s u := by
  obtain ⟨a, L, hL, hstable⟩ := G.exists_eventually_sources_eq r
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hstable
  have hS := G.sources_nonempty hT hr a hL
  obtain ⟨s, hs, hbridge⟩ := G.exists_uniform_bridge_on_closedBall_of_strict_paths hT hstrict
    hε hL (fun _ hx ↦ hball (mem_ball.1 hx)) hS
  obtain ⟨u, hu⟩ := hS
  exact ⟨s, hs, a, u, G.reachesUnbounded_of_forall_hasBridge
    (S := G.sources a r L) (fun _ hv ↦ hv.1) hbridge (mem_closedBall_self (by positivity)) hu⟩

/-- If active paths reach arbitrarily large heights at a radius where contacts can be
avoided, they do so at some smaller radius. -/
theorem exists_lt_reachesUnbounded [ProperSpace E] (hT : G.HasTranslations) {r : ℝ}
    (havoid : G.CanAvoidContacts r) (hr : ∃ x u, G.ReachesUnbounded x r u) :
    ∃ s < r, ∃ x u, G.ReachesUnbounded x s u :=
  G.exists_lt_reachesUnbounded_of_strict_paths hT
    (fun _ _ _ hL _ hu ↦ G.exists_strict_path_of_eventually_mem_sources havoid hL hu) hr

/-- An unbounded active path gives an infinite orbit under a finite-fibre evaluation that
sends active edges into orbits. The graph and the orbit model may use different radii. -/
theorem ReachesUnbounded.infinite_orbit {G : StripGraph V E} {x : E} {s r : ℝ} {u : V}
    (h : G.ReachesUnbounded x s u) (n : ℕ) (eval : V → ℂ)
    (hfinite : ∀ y : ℂ, {v | eval v = y}.Finite)
    (hedge : ∀ ⦃v w : V⦄, G.Active x s v → G.Active x s w →
      G.Adj v w → eval w ∈ orbit n n r r (eval v)) :
    (orbit n n r r (eval u)).Infinite := by
  intro hfin
  have hEval {v w : V} (hp : G.Path (G.Active x s) v w) :
      eval w ∈ orbit n n r r (eval v) := by
    induction hp with
    | nil => exact mem_orbit_self _ _ _ _ _
    | cons hv hvw hp ih =>
      obtain ⟨g, hg, hg'⟩ := ih
      rw [← hg']
      exact apply_mem_orbit hg (hedge hv hp.source hvw)
  let A := {v | eval v ∈ orbit n n r r (eval u)}
  have hA : A.Finite := by
    refine (hfin.biUnion fun y _ ↦ hfinite y).subset ?_
    intro v hv
    exact mem_iUnion₂.2 ⟨eval v, hv, rfl⟩
  obtain ⟨L, hL⟩ := (hA.image G.height).bddAbove
  obtain ⟨v, hv, hp⟩ := h (L + 1)
  exact (lt_of_lt_of_le (lt_add_one L) hv).not_ge (hL ⟨v, hEval hp, rfl⟩)

/-- An unbounded active path gives an infinite disk group under a finite-fibre evaluation
that sends active edges into orbits. The graph and the orbit model may use different radii. -/
theorem ReachesUnbounded.infinite_GG {G : StripGraph V E} {x : E} {s r : ℝ} {u : V}
    (h : G.ReachesUnbounded x s u) (n : ℕ) (eval : V → ℂ)
    (hfinite : ∀ y : ℂ, {v | eval v = y}.Finite)
    (hedge : ∀ ⦃v w : V⦄, G.Active x s v → G.Active x s w →
      G.Adj v w → eval w ∈ orbit n n r r (eval v)) :
    Infinite (GG n n r r) :=
  infinite_GG_of_infinite_orbit (h.infinite_orbit n eval hfinite hedge)

/-- An orbit model with finite fibres and unbounded active reach at the critical radius has
a source and phase where the reachable contacts cannot all be avoided. -/
theorem not_canAvoidContacts_criticalRadius [ProperSpace E] (hT : G.HasTranslations)
    (n : ℕ) (eval : E → V → ℂ) (hfinite : ∀ (x : E) (y : ℂ), {v | eval x v = y}.Finite)
    (hedge : ∀ (x : E) (s : ℝ) ⦃u v : V⦄, G.Active x s u → G.Active x s v →
      G.Adj u v → eval x v ∈ orbit n n s s (eval x u))
    (hr : ∃ x u, G.ReachesUnbounded x (criticalRadius n) u) :
    ¬ G.CanAvoidContacts (criticalRadius n) := by
  intro havoid
  obtain ⟨s, hs, x, u, hu⟩ := G.exists_lt_reachesUnbounded hT havoid hr
  exact hs.not_ge (criticalRadius_le (hu.infinite_GG n (eval x) (hfinite x) (hedge x s)))

end

variable (G : StripGraph V)

/-- With algebraic centres and a transcendental radius, the phase can be perturbed to
deactivate all vertices exactly at the radius. -/
theorem exists_nearby_avoiding_contacts (halg : ∀ v, IsAlgebraic ℚ (G.center v))
    {r : ℝ} (hr : ¬ IsAlgebraic ℚ r)
    (x : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ ball x ε, ∀ v, dist x (G.center v) = r → r < dist y (G.center v) := by
  let S := (fun v ↦ G.center v - x) '' {v | dist x (G.center v) = r}
  have hS : S ⊆ sphere 0 r := by
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_sphere, dist_zero_right, ← dist_eq_norm, dist_comm]
    exact hv
  have hdist : ∀ a ∈ S, ∀ b ∈ S, IsAlgebraic ℚ (dist a b) := by
    rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩
    rw [dist_eq_norm, sub_sub_sub_cancel_right, ← dist_eq_norm]
    exact isAlgebraic_dist (halg a) (halg b)
  have hex : ∃ q, ∀ a ∈ S, dist q a < r := by
    by_contra! h
    exact hr (isAlgebraic_radius_of_pairwise_dist hS h hdist)
  obtain ⟨q₀, hq₀⟩ := hex
  let q := q₀ + x
  have hq (v : V) (hv : dist x (G.center v) = r) : dist q (G.center v) < r := by
    have h := hq₀ (G.center v - x) ⟨v, hv, rfl⟩
    convert h using 1
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    dsimp [q]
    abel
  let t := ε / (‖x - q‖ + 1)
  have hden : 0 < ‖x - q‖ + 1 := by positivity
  have ht : 0 < t := div_pos hε hden
  have htt : t * (‖x - q‖ + 1) = ε := div_mul_cancel₀ _ hden.ne'
  let y := x + t • (x - q)
  refine ⟨y, mem_ball.2 ?_, ?_⟩
  · rw [dist_eq_norm, show y - x = t • (x - q) by dsimp [y]; abel, norm_smul,
      Real.norm_of_nonneg ht.le]
    linarith only [show t * ‖x - q‖ + t = ε by simpa only [mul_add, mul_one] using htt, ht]
  · intro v hv
    have h := hq v hv
    rw [dist_eq_norm] at hv h ⊢
    have heq : (1 + t) • (x - G.center v) =
        (y - G.center v) + t • (q - G.center v) := by
      change (1 + t) • (x - G.center v) =
        (x + t • (x - q) - G.center v) + t • (q - G.center v)
      simp only [add_smul, one_smul, smul_sub]
      abel
    have hn := norm_add_le (y - G.center v) (t • (q - G.center v))
    rw [← heq, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + t),
      Real.norm_of_nonneg ht.le, hv] at hn
    nlinarith only [hn, mul_lt_mul_of_pos_left h ht]

private theorem canAvoidContacts_of_not_isAlgebraic (halg : ∀ v, IsAlgebraic ℚ (G.center v))
    {r : ℝ} (hr : ¬ IsAlgebraic ℚ r) : G.CanAvoidContacts r := by
  intro u x ε hε
  obtain ⟨y, hy, h⟩ := G.exists_nearby_avoiding_contacts halg hr x hε
  exact ⟨y, hy, fun v _ ↦ h v⟩

/-- With algebraic centres, active paths to arbitrarily large heights persist below
a transcendental radius. -/
theorem isAlgebraic_or_exists_lt_reachesUnbounded (hT : G.HasTranslations)
    (halg : ∀ v, IsAlgebraic ℚ (G.center v)) {r : ℝ}
    (hr : ∃ x u, G.ReachesUnbounded x r u) :
    IsAlgebraic ℚ r ∨ ∃ s < r, ∃ x u, G.ReachesUnbounded x s u := by
  by_cases hr' : IsAlgebraic ℚ r
  · exact Or.inl hr'
  exact Or.inr (G.exists_lt_reachesUnbounded hT (G.canAvoidContacts_of_not_isAlgebraic halg hr') hr)

/-- An arbitrarily small complex phase perturbation moves away from both contacts. -/
theorem exists_nearby_avoiding_two_contacts {x a b : ℂ} {r ε : ℝ}
    (ha : dist x a = r) (hb : dist x b = r) (hε : 0 < ε) :
    ∃ y ∈ ball x ε, r < dist y a ∧ r < dist y b := by
  classical
  let d₀ := if x = a then 1 else Complex.I * (x - a)
  have hd₀ : d₀ ≠ 0 := by
    by_cases h : x = a
    · simp [d₀, h]
    · simpa [d₀, h, Complex.I_ne_zero] using sub_ne_zero.2 h
  have horth : ⟪x - a, d₀⟫_ℝ = 0 := by
    by_cases h : x = a
    · simp [h]
    · simp only [d₀, ite_eq_right h]
      exact real_inner_I_smul_self ℂ (x - a)
  obtain ⟨d, hd, hda, hdb⟩ : ∃ d : ℂ, d ≠ 0 ∧
      0 ≤ ⟪x - a, d⟫_ℝ ∧ 0 ≤ ⟪x - b, d⟫_ℝ := by
    rcases le_total 0 ⟪x - b, d₀⟫_ℝ with h | h
    · exact ⟨d₀, hd₀, horth.ge, h⟩
    · exact ⟨-d₀, neg_ne_zero.mpr hd₀, by simp [horth], by simpa using neg_nonneg.mpr h⟩
  let t := ε / (2 * ‖d‖)
  have hdpos : 0 < ‖d‖ := norm_pos_iff.2 hd
  have ht : 0 < t := div_pos hε (by positivity)
  have hstep : ‖t • d‖ = ε / 2 := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    dsimp only [t]
    field_simp
  let y := x + t • d
  refine ⟨y, mem_ball.2 ?_, ?_⟩
  · rw [dist_eq_norm, show y - x = t • d by dsimp only [y]; abel, hstep]
    linarith
  have hdist (c : ℂ) (hc : dist x c = r) (hc' : 0 ≤ ⟪x - c, d⟫_ℝ) : r < dist y c := by
    rw [dist_eq_norm] at hc ⊢
    rw [← hc, show y - c = (x - c) + t • d by dsimp only [y]; abel]
    by_contra! h
    have hle : ‖(x - c) + t • d‖ ^ 2 ≤ ‖x - c‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h _
    rw [norm_add_sq_real, real_inner_smul_right, hstep] at hle
    nlinarith only [hle, mul_nonneg ht.le hc', pow_pos (half_pos hε) 2]
  exact ⟨hdist a ha hda, hdist b hb hdb⟩

/-- An arbitrarily small complex phase perturbation moves away from a set of contacts
with at most two distinct points. -/
theorem exists_nearby_avoiding_contacts_of_not_exists_three {S : Set ℂ} {p : ℂ} {r ε : ℝ}
    (hS : S ⊆ sphere p r)
    (hthree : ¬ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c) (hε : 0 < ε) :
    ∃ y ∈ ball p ε, ∀ a ∈ S, r < dist y a := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨a, ha⟩ := hne
    obtain ⟨b, hb, hcover⟩ : ∃ b ∈ S, ∀ c ∈ S, c = a ∨ c = b := by
      by_cases hsecond : ∃ b ∈ S, a ≠ b
      · obtain ⟨b, hb, hab⟩ := hsecond
        refine ⟨b, hb, fun c hc ↦ ?_⟩
        by_contra! h
        exact hthree ⟨a, ha, b, hb, c, hc, hab, h.1.symm, h.2.symm⟩
      · exact ⟨a, ha, fun c hc ↦ Or.inl (not_ne_iff.mp fun h ↦ hsecond ⟨c, hc, h.symm⟩)⟩
    obtain ⟨y, hy, hya, hyb⟩ := exists_nearby_avoiding_two_contacts
      (mem_sphere'.1 (hS ha)) (mem_sphere'.1 (hS hb)) hε
    refine ⟨y, hy, fun c hc ↦ ?_⟩
    obtain rfl | rfl := hcover c hc
    · exact hya
    · exact hyb
  · exact ⟨p, mem_ball_self hε, fun a ha ↦ (hne ⟨a, ha⟩).elim⟩

/-- Failure of contact avoidance gives three distinct centres on one circle, reachable from
a common source in the underlying graph. -/
theorem exists_three_reachable_contacts {r : ℝ} (havoid : ¬ G.CanAvoidContacts r) :
    ∃ (u : V) (p : ℂ) (a b c : V),
      G.Path (fun _ ↦ True) u a ∧ G.Path (fun _ ↦ True) u b ∧ G.Path (fun _ ↦ True) u c ∧
      G.center a ≠ G.center b ∧ G.center a ≠ G.center c ∧ G.center b ≠ G.center c ∧
      dist p (G.center a) = r ∧ dist p (G.center b) = r ∧ dist p (G.center c) = r := by
  by_contra h
  apply havoid
  intro u p ε hε
  let S := G.center '' {v | G.Path (fun _ ↦ True) u v ∧ dist p (G.center v) = r}
  have hS : S ⊆ sphere p r := by
    rintro _ ⟨v, hv, rfl⟩
    exact mem_sphere'.2 hv.2
  have hthree : ¬ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, hab, hac, hbc⟩
    exact h ⟨u, p, a, b, c, ha.1, hb.1, hc.1, hab, hac, hbc, ha.2, hb.2, hc.2⟩
  obtain ⟨y, hy, havoid'⟩ := exists_nearby_avoiding_contacts_of_not_exists_three hS hthree hε
  exact ⟨y, hy, fun v hv hd ↦ havoid' _ ⟨v, ⟨hv, hd⟩, rfl⟩⟩

/-- An orbit model with algebraic centres, finite fibres and unbounded active reach at the
critical radius certifies its algebraicity. -/
theorem isAlgebraic_criticalRadius (hT : G.HasTranslations)
    (halg : ∀ v, IsAlgebraic ℚ (G.center v)) (n : ℕ) (eval : ℂ → V → ℂ)
    (hfinite : ∀ x y : ℂ, {v | eval x v = y}.Finite)
    (hedge : ∀ (x : ℂ) (s : ℝ) ⦃u v : V⦄, G.Active x s u → G.Active x s v →
      G.Adj u v → eval x v ∈ orbit n n s s (eval x u))
    (hr : ∃ x u, G.ReachesUnbounded x (criticalRadius n) u) :
    IsAlgebraic ℚ (criticalRadius n) := by
  by_contra hr'
  exact G.not_canAvoidContacts_criticalRadius hT n eval hfinite hedge hr
    (G.canAvoidContacts_of_not_isAlgebraic halg hr')

end StripGraph

end TDCSG.CriticalRadius

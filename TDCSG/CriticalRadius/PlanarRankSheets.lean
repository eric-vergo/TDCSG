/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.FixedLens
public import TDCSG.CriticalRadius.ProjectionHeightPaths
public import TDCSG.Supercritical.Domains
import Mathlib.Analysis.Convex.Topology

/-!
# Propagating an interior patch across lifted disk orbits

We retain a sheet index when traversing a strict disk edge in either direction.
An interior patch of a recurrent maximizing set forces the two thresholds to
agree. Under core access and connectivity of the lifted sheets, it fills all
sheets.
-/

@[expose] public section

open Set Metric Relation TDCSG.Supercritical TDCSG.CriticalRadius.FixedLens
open TDCSG.CriticalRadius.ProjectionHeight

namespace TDCSG.CriticalRadius.PlanarRank

variable {ι : Type*} {m n : ℕ} {r R : ℝ} {σ : ℕ → ℂ → ι → ι}
  {K : ι → Set ℂ}

/-- A strict turn records its action on the sheets. The index map can
distinguish the two centers even when the orders coincide. -/
def Step (m n : ℕ) (r : ℝ) (σ : ℕ → ℂ → ι → ι) (x y : ι × ℂ) : Prop :=
  ∃ k c, Turn m n k c ∧ x.2 ∈ ball c r ∧ y = (σ k c x.1, rotation k c x.2)

/-- Strict words, allowing inverse turns. -/
abbrev Reach (m n : ℕ) (r : ℝ) (σ : ℕ → ℂ → ι → ι) := EqvGen (Step m n r σ)

/-- There is a neighborhood of the source from which the target open set
can be reached with the same final sheet. -/
private def Replay (m n : ℕ) (r : ℝ) (σ : ℕ → ℂ → ι → ι) (x y : ι × ℂ) : Prop :=
  ∀ V : Set ℂ, IsOpen V → y.2 ∈ V → ∃ U : Set ℂ, IsOpen U ∧ x.2 ∈ U ∧
    ∀ p ∈ U, ∃ q ∈ V, Reach m n r σ (x.1, p) (y.1, q)

private theorem Replay.trans {x y z : ι × ℂ}
    (h : Replay m n r σ x y) (h' : Replay m n r σ y z) : Replay m n r σ x z := by
  intro V hv hz
  obtain ⟨W, hw, hy, ht⟩ := h' V hv hz
  obtain ⟨U, hu, hx, hs⟩ := h W hw hy
  refine ⟨U, hu, hx, fun p hp ↦ ?_⟩
  obtain ⟨q, hq, he⟩ := hs p hp
  obtain ⟨a, ha, hf⟩ := ht q hq
  exact ⟨a, ha, .trans _ _ _ he hf⟩

private theorem replay {x y : ι × ℂ} (h : Reach m n r σ x y) :
    Replay m n r σ x y ∧ Replay m n r σ y x := by
  induction h with
  | refl x =>
    have hr : Replay m n r σ x x := fun V hv hx ↦
      ⟨V, hv, hx, fun p hp ↦ ⟨p, hp, .refl _⟩⟩
    exact ⟨hr, hr⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih'.2.trans ih.2⟩
  | rel x y he =>
    obtain ⟨k, c, ht, hx, rfl⟩ := he
    let e := (rotationIsometry k c).toHomeomorph
    constructor
    · intro V hv hy
      refine ⟨ball c r ∩ e ⁻¹' V, isOpen_ball.inter (hv.preimage e.continuous), ⟨hx, hy⟩,
        fun p hp ↦ ⟨e p, hp.2, .rel _ _ ⟨k, c, ht, hp.1, rfl⟩⟩⟩
    · intro V hv hy
      refine ⟨e '' (ball c r ∩ V), e.isOpenMap _ (isOpen_ball.inter hv),
        mem_image_of_mem _ ⟨hx, hy⟩, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨p, hp.2, .symm _ _ (.rel _ _ ⟨k, c, ht, hp.1, rfl⟩)⟩

/-- The open saturation of an arbitrary family of open patches. -/
def saturation (m n : ℕ) (r : ℝ) (σ : ℕ → ℂ → ι → ι)
    (V : ι → Set ℂ) (i : ι) : Set ℂ :=
  {p | ∃ j, ∃ q ∈ V j, Reach m n r σ (i, p) (j, q)}

theorem isOpen_saturation {V : ι → Set ℂ} (hv : ∀ i, IsOpen (V i)) (i : ι) :
    IsOpen (saturation m n r σ V i) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro p ⟨j, q, hq, he⟩
  obtain ⟨U, hu, hp, hs⟩ := (replay he).1 _ (hv j) hq
  exact ⟨U, fun x hx ↦ ⟨j, hs x hx⟩, hu, hp⟩

/-- The core of radius `R`. -/
noncomputable def core (R : ℝ) := ball leftCenter R ∩ ball rightCenter R

/-- Minimality is used only through recurrence to every open patch.
The radius of the core can be strictly below the true testing radius. -/
structure Recurrent (m n : ℕ) (r R : ℝ) (σ : ℕ → ℂ → ι → ι) (K : ι → Set ℂ) : Prop where
  closed : ∀ i, IsClosed (K i)
  inside : ∀ i, K i ⊆ overlap R
  invariant : ∀ i p, p ∈ K i → ∀ j q, q ∈ core R → Reach m n r σ (i, p) (j, q) → q ∈ K j
  recurrent : ∀ i p, p ∈ K i → ∀ j V, IsOpen V → (K j ∩ V).Nonempty →
    ∃ q ∈ V, Reach m n r σ (i, p) (j, q)

private theorem interior_subset_core (h : Recurrent m n r R σ K) (i : ι) :
    interior (K i) ⊆ core R := by
  have hs := interior_mono (h.inside i)
  rwa [overlap, leftDisk, rightDisk, interior_inter, interior_closedBall',
    interior_closedBall'] at hs

private theorem connected (R : ℝ) : IsPreconnected (core R) :=
  ((convex_ball leftCenter R).inter (convex_ball rightCenter R)).isPreconnected

/-- A single patch anywhere gives an open-or-empty conclusion on each sheet. -/
theorem Recurrent.patch (h : Recurrent m n r R σ K) {j : ι}
    (hj : (interior (K j)).Nonempty) (i : ι) : K i ∩ core R ⊆ interior (K i) := by
  rintro p ⟨hp, hc⟩
  obtain ⟨q, hq⟩ := id hj
  obtain ⟨x, hx, he⟩ := h.recurrent i p hp j _ isOpen_interior ⟨q, interior_subset hq, hq⟩
  obtain ⟨U, hu, hp', hr⟩ := (replay he).1 _ isOpen_interior hx
  refine interior_maximal (t := U ∩ core R) ?_
    (hu.inter (isOpen_ball.inter isOpen_ball)) ⟨hp', hc⟩
  rintro y ⟨hy, hy'⟩
  obtain ⟨z, hz, hw⟩ := hr y hy
  exact h.invariant j z (interior_subset hz) i y hy' (.symm _ _ hw)

/-- Even without access from the outer collar, one patch of maximizers
already equates the first and universal radii. -/
theorem first_eq (ha : Admissible m n) (h : Recurrent m n (overlapSuperRadius m n) R σ K)
    (hr : radius m n < R) {j : ι} (hj : (interior (K j)).Nonempty)
    (hm : ∀ p ∈ K j, value m n p = overlapSuperRadius m n) :
    firstRadius m n = overlapSuperRadius m n := by
  obtain ⟨q, hq⟩ := id hj
  have hfull : core R ⊆ interior (K j) := by
    refine (connected R).subset_left_of_subset_union isOpen_interior
      (h.closed j).isOpen_compl (disjoint_compl_right.mono_left interior_subset) ?_
      ⟨q, interior_subset_core h j hq, hq⟩
    intro p hp
    by_cases hk : p ∈ K j
    · exact .inl (h.patch hj j ⟨hk, hp⟩)
    · exact .inr hk
  obtain ⟨p, hp, he⟩ := (thresholds ha).1.1
  exact he.symm.trans (hm p (interior_subset (hfull
    ⟨closedBall_subset_ball hr hp.1, closedBall_subset_ball hr hp.2⟩)))

/-- A strict first-to-universal gap eliminates every sheet interior. -/
theorem empty_of_gap (ha : Admissible m n) (h : Recurrent m n (overlapSuperRadius m n) R σ K)
    (hr : radius m n < R) (hm : ∀ i, ∀ p ∈ K i, value m n p = overlapSuperRadius m n)
    (hg : firstRadius m n < overlapSuperRadius m n) (i : ι) : interior (K i) = ∅ :=
  not_nonempty_iff_eq_empty.mp fun hi ↦ hg.ne (first_eq ha h hr hi (hm i))

/-- Two sheets are linked if some strict word joins points of the open lens. -/
def Link (m n : ℕ) (r : ℝ) (σ : ℕ → ℂ → ι → ι) (i j : ι) : Prop :=
  ∃ p ∈ core r, ∃ q ∈ core r, Reach m n r σ (i, p) (j, q)

/-- Core access and connectivity of the sheets propagate a patch even to
sheets initially allowed to be empty. -/
theorem Recurrent.full (h : Recurrent m n r R σ K) (hR : 1 < R) (hr : R ≤ r)
    (ha : ∀ i, ∀ p ∈ core r, ∃ j, ∃ q ∈ core R, Reach m n r σ (i, p) (j, q))
    (hl : ∀ i j, EqvGen (Link m n r σ) i j) {j : ι} (hj : (interior (K j)).Nonempty) :
    ∀ i, K i = overlap R := by
  let A := saturation m n r σ fun i ↦ interior (K i)
  let B := saturation m n r σ fun i ↦ core R ∩ (K i)ᶜ
  have hadd : core R ⊆ core r := inter_subset_inter (ball_subset_ball hr) (ball_subset_ball hr)
  have hchange (i : ι) : (core r ∩ A i).Nonempty → core r ⊆ A i := by
    refine fun hi ↦ (connected r).subset_left_of_subset_union (v := B i)
      (isOpen_saturation (fun _ ↦ isOpen_interior) _)
      (isOpen_saturation (fun k ↦ (isOpen_ball.inter isOpen_ball).inter
        (h.closed k).isOpen_compl) _) ?_ ?_ hi
    · apply disjoint_left.mpr
      rintro p ⟨k, x, hx, he⟩ ⟨l, y, hy, hf⟩
      exact hy.2 (h.invariant k x (interior_subset hx) l y hy.1
        (.trans _ _ _ (.symm _ _ he) hf))
    · intro p hp
      obtain ⟨k, q, hq, he⟩ := ha i p hp
      by_cases hk : q ∈ K k
      · exact .inl ⟨k, q, h.patch hj k ⟨hk, hq⟩, he⟩
      · exact .inr ⟨k, q, ⟨hq, hk⟩, he⟩
  have hs (i k : ι) (he : EqvGen (Link m n r σ) i k) : core r ⊆ A i ↔ core r ⊆ A k := by
    induction he with
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ hi hk => exact hi.trans hk
    | rel i k hlink =>
      obtain ⟨p, hp, q, hq, he⟩ := hlink
      constructor
      · intro hi
        obtain ⟨l, x, hx, hf⟩ := hi hp
        exact hchange k ⟨q, hq, l, x, hx, .trans _ _ _ (.symm _ _ he) hf⟩
      · intro hk
        obtain ⟨l, x, hx, hf⟩ := hk hq
        exact hchange i ⟨p, hp, l, x, hx, .trans _ _ _ he hf⟩
  obtain ⟨x, hx⟩ := hj
  have hj' := hchange j ⟨x, hadd (interior_subset_core h _ hx), j, x, hx, .refl _⟩
  intro i
  refine (h.inside i).antisymm ?_
  rw [← closure_open_overlap hR]
  refine closure_minimal ?_ (h.closed i)
  intro p hp
  obtain ⟨k, q, hq, he⟩ := (hs j i (hl j i)).mp hj' (hadd hp)
  exact h.invariant k q (interior_subset hq) i p hp (.symm _ _ he)

end TDCSG.CriticalRadius.PlanarRank

end

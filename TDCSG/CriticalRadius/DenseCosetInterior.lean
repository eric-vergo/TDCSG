/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.DenseCosetOrders

import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Topology.GDelta.Basic
import TDCSG.CriticalRadius.Attainment
import TDCSG.CriticalRadius.SevenChordCopy
import TDCSG.CriticalRadius.StrictOrbit

/-!
# Interior of dense coset walk closures

An infinite normalized switch walk with a dense coset cover and proper integer height
has a pulled-back centre closure with nonempty interior. The physical orbit of its initial
point also has a closure with nonempty interior, and every point in that closure has an
infinite orbit.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace TDCSG.CriticalRadius

private theorem interior_nonempty_of_iUnion_preimage {ι : Type*} [Finite ι]
    (e : ι → ℂ ≃ₜ ℂ) {S : Set ℂ} (hS : IsClosed S)
    (h : (interior (⋃ i, e i ⁻¹' S)).Nonempty) : (interior S).Nonempty := by
  by_contra hs
  rw [not_nonempty_iff_eq_empty] at hs
  have hclosed (i : ι) : IsClosed (e i ⁻¹' S) := hS.preimage (e i).continuous
  have hnowhere : IsNowhereDense (⋃ i, e i ⁻¹' S) := .iUnion fun i ↦ by
    rw [(hclosed i).isNowhereDense_iff, ← (e i).preimage_interior, hs, preimage_empty]
  exact h.ne_empty ((isClosed_iUnion_of_finite hclosed).isNowhereDense_iff.1 hnowhere)

private theorem interior_closure_range_center_nonempty_of_walk {V : Type*}
    (G : StripGraph V) (v : ℕ → V) (htranslations : G.HasTranslations) {p : ℂ} {r : ℝ}
    (hactive : ∀ i, G.Active p r (v i)) (hstep : ∀ i, G.Adj (v i) (v (i + 1)))
    (hhigh : ¬ BddAbove (range fun i ↦ G.height (v i))) :
    (interior (closure (range fun i ↦ G.center (v i)))).Nonempty := by
  let S := closure (range fun i ↦ G.center (v i))
  let F := {w | 0 ≤ G.height w ∧ G.height w ≤ G.step ∧ dist p (G.center w) ≤ r + 2}
  let : Finite F := G.finite_vertices 0 G.step p (r + 2)
  let e (w : F) := Homeomorph.addLeft (G.center w)
  have hclosed : IsClosed (⋃ w, e w ⁻¹' S) :=
    isClosed_iUnion_of_finite fun w ↦ isClosed_closure.preimage (e w).continuous
  have hpath (i : ℕ) : G.Path (fun w ↦ w ∈ range v ∧ G.Active p r w) (v 0) (v i) := by
    induction i with
    | zero => exact .nil ⟨mem_range_self _, hactive _⟩
    | succ i ih =>
      exact ih.trans (.cons ⟨mem_range_self _, hactive _⟩ (hstep i)
        (.nil ⟨mem_range_self _, hactive _⟩))
  have hcover : ball (0 : ℂ) 1 ⊆ ⋃ w, e w ⁻¹' S := by
    intro y hy
    rw [← hclosed.closure_eq]
    refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    obtain ⟨T, hT, hrise⟩ := htranslations y (min ε 1) (lt_min hε zero_lt_one)
      (G.height (v 0) + 1)
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := not_bddAbove_iff.1 hhigh T.rise
    obtain ⟨w, ⟨hw₀, hw₁, _, _, htail⟩, hpre⟩ := T.exists_prefix_to_source (L := 0)
      le_rfl (by omega) (by simpa only [add_zero] using hi.le) (hpath i) (fun _ hw ↦ hw.2)
    have hshift : dist p (p - T.shift) < 2 := by
      rw [dist_eq_norm, sub_sub_cancel, ← dist_zero_right]
      linarith only [dist_triangle T.shift y 0, hT.trans_le (min_le_right _ _), mem_ball.1 hy]
    -- The entrance vertex translates back to the fixed bounded strip.
    have hw : w ∈ F := by
      have hdist : dist (p - T.shift) (G.center w) ≤ r := htail.source.1
      refine ⟨hw₀, hw₁.le, ?_⟩
      linarith only [hshift, hdist, dist_triangle p (p - T.shift) (G.center w)]
    obtain ⟨j, hj⟩ := hpre.target.1
    refine ⟨T.shift, mem_iUnion.2 ⟨⟨w, hw⟩, ?_⟩,
      (dist_comm _ _).trans_lt (hT.trans_le (min_le_left ε 1))⟩
    change G.center w + T.shift ∈ S
    rw [← T.center_apply, ← hj]
    exact subset_closure (mem_range_self j)
  exact interior_nonempty_of_iUnion_preimage e isClosed_closure
    ⟨0, interior_maximal hcover isOpen_ball (mem_ball_self zero_lt_one)⟩

open CosetWalk in
/-- An infinite normalized switch walk in finitely many cosets of a dense subgroup with
proper integer height gives nonempty interiors for the closure of its pulled-back centres
and the closure of the physical orbit of its initial point. -/
theorem interior_closures_nonempty_of_dense_coset_walk {n : ℕ} {r : ℝ} {p : ℂ}
    {a c : ℕ → ℂ} {A : Finset ℂ} {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hinf : (range a).Infinite) (hcoset : ∀ i, ∃ b ∈ A, a i - b ∈ H)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    (interior (closure (range a))).Nonempty ∧
      (interior (closure (orbit n n r r (c 0 + (p - a 0))))).Nonempty := by
  have hn : n ≠ 0 := HasDenseCosetWalk.order_ne_zero (r := r)
    ⟨p, a, c, A, H, h, hdense, hproper, hinf, hcoset, hcenter, hactive, hstep⟩
  choose b hb hz using hcoset
  let v (i : ℕ) : Vertex A H := (⟨b i, hb i⟩, ⟨a i - b i, hz i⟩, ⟨c i, hcenter i⟩)
  have hv (i : ℕ) : center (v i) = a i := add_sub_cancel _ _
  have hvinf : (range v).Infinite := fun hfin ↦ hinf (by
    simpa only [← range_comp', hv] using hfin.image center)
  have hactive' (i : ℕ) : dist p (center (v i)) ≤ r := by simpa only [hv] using hactive i
  have hstep' (i : ℕ) : Adj n (v i) (v (i + 1)) := by simpa only [Adj, hv] using hstep i
  obtain ⟨h', hproper', hhigh⟩ :=
    exists_height_of_infinite_active_walk hn A h id H.subtype hproper v hvinf hactive'
  have ha : (interior (closure (range a))).Nonempty := by
    have hinterior := interior_closure_range_center_nonempty_of_walk (stripGraph hn A h' hproper')
      v (hasTranslations hn A h' hdense hproper') hactive' hstep' hhigh
    change (interior (closure (range fun i ↦ center (v i)))).Nonempty at hinterior
    simpa only [hv] using hinterior
  refine ⟨ha, ?_⟩
  let q (i : ℕ) := c i + (p - a i)
  have hq (i : ℕ) : q i ∈ orbit n n r r (q 0) := by
    induction i with
    | zero => exact mem_orbit_self _ _ _ _ _
    | succ i ih =>
      obtain ⟨k, hk⟩ := hstep i
      have hmem : q (i + 1) ∈ orbit n n r r (q i) :=
        switch_eval_mem_orbit (hcenter i) (hcenter (i + 1)) (hactive i) (hactive (i + 1)) hk
      simpa only [orbit_eq_of_mem ih] using hmem
  let : Finite DiskCenter := (finite_singleton rightCenter).insert leftCenter
  let S := closure (orbit n n r r (q 0))
  let e (d : DiskCenter) := Homeomorph.subLeft ((d : ℂ) + p)
  have hcover : closure (range a) ⊆ ⋃ d, e d ⁻¹' S := by
    refine closure_minimal ?_ (isClosed_iUnion_of_finite fun d ↦
      isClosed_closure.preimage (e d).continuous)
    rintro _ ⟨i, rfl⟩
    refine mem_iUnion.2 ⟨⟨c i, hcenter i⟩, ?_⟩
    change (c i + p) - a i ∈ S
    rw [add_sub_assoc]
    exact subset_closure (hq i)
  exact interior_nonempty_of_iUnion_preimage e isClosed_closure
    (ha.mono (interior_mono hcover))

/-- A dense coset walk gives a physical orbit whose closure contains an open ball
of points with infinite orbits. -/
theorem HasDenseCosetWalk.exists_ball_subset_closure_orbit {n : ℕ} {r : ℝ}
    (h : HasDenseCosetWalk n r) :
    ∃ p x : ℂ, ∃ ε > 0, ball x ε ⊆ closure (orbit n n r r p) ∧
      ∀ y ∈ ball x ε, (orbit n n r r y).Infinite := by
  obtain ⟨p, a, c, A, H, f, hdense, hproper, hinf, hcoset, hc, hactive, hstep⟩ := h
  obtain ⟨x, hx⟩ :=
    (interior_closures_nonempty_of_dense_coset_walk f hdense hproper hinf hcoset hc hactive hstep).2
  let q := c 0 + (p - a 0)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  have hsubset : ball x ε ⊆ closure (orbit n n r r q) := hball.trans interior_subset
  have hq : (orbit n n r r q).Infinite := by
    intro hfin
    rw [hfin.isClosed.closure_eq] at hsubset
    exact infinite_of_mem_nhds x (ball_mem_nhds x hε) (hfin.subset hsubset)
  have hclosure : closure (orbit n n r r q) ⊆ {y | (orbit n n r r y).Infinite} :=
    closure_minimal (fun y hy ↦ by simpa only [mem_ofPred_eq, orbit_eq_of_mem hy] using hq)
      (isClosed_setOf_infinite_orbit n r)
  exact ⟨q, x, ε, hε, hsubset, fun _ hy ↦ hclosure (hsubset hy)⟩

end TDCSG.CriticalRadius

namespace TDCSG.Seven

/-- At radius `1.623576492`, an order-seven orbit closure contains an open ball of points
with infinite orbits. -/
theorem exists_ball_subset_closure_orbit_closePair :
    ∃ p x : ℂ, ∃ ε > 0,
      ball x ε ⊆ closure (orbit 7 7 1.623576492 1.623576492 p) ∧
        ∀ y ∈ ball x ε, (orbit 7 7 1.623576492 1.623576492 y).Infinite :=
  hasDenseCosetWalk_closePair.exists_ball_subset_closure_orbit

end TDCSG.Seven

end

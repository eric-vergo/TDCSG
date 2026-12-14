/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SpinDoublet
public import TDCSG.Tensor.Taylor
import TDCSG.Supercritical.Obstructions
import Mathlib.Topology.Algebra.Module.Cardinality
import all TDCSG.Walls.PhaseSeparationTen

/-!
# The tenfold doublet on the closed active core

Except on six orbits the spin gauge exists, but each prescribed slope occurs
densely, so there is no point of relative continuity even on a single orbit.
-/

@[expose] public noncomputable section

open Set Metric TDCSG.CriticalRadius TDCSG.Family TDCSG.Supercritical

namespace TDCSG.SpinDoublet

open GoldenIsotropy GoldenBridge

/-- The active core with the six exceptional closed orbits removed. -/
def regular (r : ℝ) : Set ℂ :=
  {x ∈ activeCore 10 10 r | ∀ i, x ∉ orbit 10 10 r r (seed i)}

variable {r : ℝ} {X : Set ℂ} {p : ℂ} {u : ℂ → ℂ}

theorem invariant_regular (r : ℝ) : Invariant 10 r (regular r) := by
  rintro x ⟨hx, ho⟩ y hy
  exact ⟨orbit_subset_activeCore hx hy, fun i hi ↦ ho i ((orbit_eq_of_mem hi).subset
    ((orbit_eq_of_mem hy).symm.subset (mem_orbit_self ..)))⟩

private theorem one_lt_multiplicity (i : Fin 6) : 1 < GoldenIsotropy.multiplicity i := by
  fin_cases i <;> decide

/-- On the active core the same orbit label distinguishes regular sites in the
Taylor record. Interpreting this as a strict return order needs an earlier core. -/
theorem regular_iff_order (hp : p ∈ activeCore 10 10 r) :
    p ∈ regular r ↔ Tensor.Taylor.order r p = 1 := by
  simp only [regular, mem_ofPred_eq, hp, true_and, Tensor.Taylor.order]
  split
  · next h =>
    exact iff_of_false (fun ho ↦ ho _ h.choose_spec)
      (one_lt_multiplicity h.choose).ne'
  · next h => exact iff_of_true (fun i hi ↦ h ⟨i, hi⟩) rfl

variable (hr : overlapSuperRadius 10 10 ≤ r)
include hr

theorem not_collision_iff_regular (hp : p ∈ activeCore 10 10 r) :
    ¬HasFrameCollision 10 r p ↔ p ∈ regular r := by
  constructor
  · intro h
    refine ⟨hp, fun i hi ↦ ?_⟩
    have hroot := Complex.isPrimitiveRoot_exp (GoldenIsotropy.multiplicity i)
      (lt_trans zero_lt_one (one_lt_multiplicity i)).ne'
    have hf := ((six_orbits hr).2.2.1 i p hi _).mpr hroot.pow_eq_one
    exact hroot.ne_one (one_lt_multiplicity i)
      (congrArg Prod.fst ((not_not.mp h) hf ReachableFrame.one (by simp)))
  rintro ⟨-, ho⟩ h
  obtain ⟨s, hs, hf⟩ := exists_nontrivial_returnFrame_of_hasFrameCollision (by decide) h
  exact hs (((six_orbits hr).2.2.2 p hp ho s).mp hf)

/-- The maximal invariant domain in the active core, including at the overlap threshold. -/
theorem exists_gauge_ten_iff (hX : Invariant 10 r X) (hc : X ⊆ activeCore 10 10 r) :
    (∃ u, Gauge 10 r X u) ↔ X ⊆ regular r := by
  rw [exists_gauge_iff (by decide) (zero_lt_one.trans (one_lt_of_ten hr)) hX]
  exact forall_congr' fun x ↦ forall_congr' fun hx ↦ not_collision_iff_regular hr (hc hx)

theorem exists_regular_gauge : ∃ u, Gauge 10 r (regular r) u :=
  (exists_gauge_ten_iff hr (invariant_regular r) fun _ h ↦ h.1).mpr Subset.rfl

/-- Rotated open lenses approximate all points of the closed active core. -/
private theorem core_subset_closure_interior :
    activeCore 10 10 r ⊆ closure (interior (activeCore 10 10 r)) := by
  rintro y ⟨z, hz, hy⟩
  rw [← closure_open_overlap (one_lt_of_ten hr)] at hz
  have turn (c : ℂ) (hc : c = leftCenter ∨ c = rightCenter) (hy : y ∈ rotOrbit 10 c z) :
      y ∈ closure (interior (activeCore 10 10 r)) := by
    obtain ⟨k, rfl⟩ := hy
    have hopen : IsOpenMap (rotation 10 c)^[k] := by
      clear hy
      induction k with
      | zero => exact Homeomorph.refl ℂ |>.isOpenMap
      | succ k ih =>
        rw [Function.iterate_succ]
        exact ih.comp (rotationIsometry 10 c).toHomeomorph.isOpenMap
    have hm : (rotation 10 c)^[k] '' (ball leftCenter r ∩ ball rightCenter r) ⊆
        activeCore 10 10 r := by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨w, ⟨ball_subset_closedBall hw.1, ball_subset_closedBall hw.2⟩, ?_⟩
      rcases hc with rfl | rfl
      · exact .inl ⟨k, rfl⟩
      · exact .inr ⟨k, rfl⟩
    have hsub := interior_maximal hm (hopen _ (isOpen_ball.inter isOpen_ball))
    exact (mapsTo_image _ _).closure ((rotationIsometry 10 c).continuous.iterate k) hz |>
      closure_mono hsub
  exact hy.elim (turn _ (.inl rfl)) (turn _ (.inr rfl))

/-- The regular set is itself dense in the closed active core. -/
theorem closure_regular : closure (regular r) = activeCore 10 10 r := by
  have hc : (⋃ i, orbit 10 10 r r (seed i)).Countable :=
    countable_iUnion fun _ ↦ orbit_countable ..
  refine subset_antisymm (closure_minimal (fun _ hx ↦ hx.1)
    (isCompact_activeCore _ _ _).isClosed) ((core_subset_closure_interior hr).trans ?_)
  refine closure_minimal (((hc.dense_compl ℝ).open_subset_closure_inter
    isOpen_interior).trans (closure_mono ?_)) isClosed_closure
  rintro x ⟨hx, ho⟩
  exact ⟨interior_subset hx, fun i hi ↦ ho (mem_iUnion.mpr ⟨i, hi⟩)⟩

/-- From any active seed all ten slope classes separately fill the core densely. -/
theorem dense_slope (hp : p ∈ activeCore 10 10 r) (i : ℕ) :
    activeCore 10 10 r ⊆ closure {y | ∃ G ∈ spinLiftGroup 10 r, G.1 p = y ∧
      spinLiftPhase G p ^ 2 = η ^ i} := by
  refine (core_subset_closure_interior hr).trans (closure_minimal
    (((dense_coset (η ^ i * p - η ^ i + 1)).open_subset_closure_inter
      isOpen_interior).trans (closure_mono ?_)) isClosed_closure)
  rintro y ⟨hy, hy'⟩
  have hf : ReachableFrame 10 r p (η ^ i, y - η ^ i * p) := by
    refine (reachableFrame_ten_iff hr hp).mpr ⟨by simpa using interior_subset hy, ⟨i, rfl⟩, ?_⟩
    rw [show y - η ^ i * p + η ^ i - 1 = y - (η ^ i * p - η ^ i + 1) by ring]
    exact hy'
  obtain ⟨G, hG, he, hs⟩ := hf.exists_spinLift (by decide)
    (zero_lt_one.trans (one_lt_of_ten hr))
  exact ⟨G, hG, by simpa using he, hs⟩

/-- No relative continuity, even when the domain is only one active orbit. -/
theorem not_continuousWithinAt (hX : Invariant 10 r X) (hu : Gauge 10 r X u)
    (hx : p ∈ X) (hp : p ∈ activeCore 10 10 r) : ¬ContinuousWithinAt u X p := by
  intro h
  obtain ⟨δ, hδ, hd⟩ := continuousWithinAt_iff.mp h 2 (by norm_num)
  obtain ⟨y, ⟨G, hG, rfl, hs⟩, hy⟩ := mem_closure_iff.mp (dense_slope hr hp 5 hp) δ hδ
  have hm := mem_orbit (by decide) (zero_lt_one.trans (one_lt_of_ten hr)) hG p
  have hb := hd (hX p hx hm) (by rwa [dist_comm])
  rw [(hu p hx).2 G hG, hs, η_pow_five, neg_one_mul, dist_eq_norm, ← neg_add',
    norm_neg, ← two_mul, norm_mul, (hu p hx).1] at hb
  norm_num at hb

end TDCSG.SpinDoublet

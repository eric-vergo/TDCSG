/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PortalPenroseGrid
public import TDCSG.Walls.PortalGridObstruction
import TDCSG.CriticalRadius.ChordReach
import TDCSG.Walls.PentagridTiling

/-!
# A finite Penrose obstruction

For fixed edge and multiplicity bounds there is a uniform radius such that every
closed ball of that radius in either side contains a finite obstruction. The ball
centre is arbitrary and so is the disk radius at or below the critical threshold.
-/

@[expose] public section

open Set Metric TDCSG.CriticalRadius

namespace TDCSG.Five.Label

/-- Each one-sided vertex set meets every bounded disk in finitely many points. -/
theorem finite_penrose_patch (k : ℕ) (c : ℂ) (D : ℝ) :
    (penroseSide k ∩ closedBall c D).Finite := by
  obtain ⟨u, hu, he⟩ := exists_generic_penroseSide k (D + ‖c‖)
  refine (hu.finite_penroseWindow (D + ‖c‖)).subset ?_
  rintro p ⟨hp, hd⟩
  apply (Set.ext_iff.mp he p).mp
  refine ⟨hp, mem_closedBall.mpr ((dist_triangle p c 0).trans ?_)⟩
  rw [dist_zero_right]
  exact add_le_add_left (mem_closedBall.mp hd) _

private theorem edge_dist {k : ℕ} {x y : ℂ} (e : PenroseEdge k x y) : dist y x = 1 := by
  obtain ⟨-, -, i, rfl | rfl⟩ := e
  · rw [dist_eq_norm, add_sub_cancel_left, norm_dir]
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_dir]

private theorem realize_walk {k B m : ℕ} {r D : ℝ} {x y c : ℂ} {f : ℂ → ℂ}
    (h : ∀ x ∈ closedBall c D, ∀ y ∈ closedBall c D, PenroseEdge k x y →
      ∃ w : List Letter, w.length ≤ B ∧ applyWord 5 r w (f x) = f y)
    (p : PenroseWalk k m x y) (hx : dist x c + m ≤ D) :
    ∃ w : List Letter, w.length ≤ m * B ∧ applyWord 5 r w (f x) = f y := by
  induction p with
  | nil => exact ⟨[], Nat.zero_le _, rfl⟩
  | @cons m x y z e _ ih =>
    rw [Nat.cast_succ] at hx
    have hy : dist y c + m ≤ D := by linarith [edge_dist e, dist_triangle y x c]
    obtain ⟨w, hw, he⟩ := h _ (mem_closedBall.mpr (by linarith))
      _ (mem_closedBall.mpr (by linarith)) e
    obtain ⟨v, hv, he'⟩ := ih hy
    exact ⟨w ++ v, by rw [List.length_append, Nat.succ_mul]; omega,
      by rw [applyWord_append, he, he']⟩

/-- For any fixed budget and multiplicity there is a radius working for all sides,
all patch centres and all disk radii up to and including the critical radius. -/
theorem exists_penrose_patch_obstruction (B J : ℕ) :
    ∃ D > (0 : ℝ), ∀ k : ℕ, ∀ c : ℂ, (penroseSide k ∩ closedBall c D).Finite ∧
      ∀ r ≤ criticalRadius 5, ∀ f : ℂ → ℂ,
        (∀ x ∈ closedBall c D, ∀ y ∈ closedBall c D, PenroseEdge k x y →
          ∃ w : List Letter, w.length ≤ B ∧ applyWord 5 r w (f x) = f y) →
        ∃ z, J < {x ∈ penroseSide k ∩ closedBall c D | f x = z}.ncard := by
  obtain ⟨N, ho⟩ := exists_grid_obstruction (10 * B) J
  let D : ℝ := 4 * N + 11
  refine ⟨D, by unfold D; positivity, fun k c ↦ ?_⟩
  have hfin := finite_penrose_patch k c D
  refine ⟨hfin, fun r hr f h ↦ ?_⟩
  obtain ⟨g, hi, hg, hd, hp⟩ := exists_penrose_grid_near k c
  have hdist (i j : ℕ) (hi : i < N) (hj : j < N) : dist (g (i, j)) c + 10 ≤ D := by
    have h' : dist (g (i, j)) c ≤ 2 * ((i : ℝ) + j) + 1 := hd _
    unfold D
    linarith [show (i : ℝ) < N by exact_mod_cast hi, show (j : ℝ) < N by exact_mod_cast hj]
  by_contra! hsmall
  refine ho r hr (f ∘ g) ?_ ?_
  · intro i hi j hj
    have step {y : ℂ} (p : ∃ m ≤ 10, PenroseWalk k m (g (i, j)) y) :
        ∃ w : List Letter, w.length ≤ 10 * B ∧ applyWord 5 r w (f (g (i, j))) = f y := by
      obtain ⟨m, hm, hp⟩ := p
      have hm' : (m : ℝ) ≤ 10 := by exact_mod_cast hm
      obtain ⟨w, hw, hv⟩ := realize_walk h hp (by linarith [hdist i j hi hj])
      exact ⟨w, hw.trans (Nat.mul_le_mul_right _ hm), hv⟩
    exact ⟨fun _ ↦ step (hp i j).1, fun _ ↦ step (hp i j).2⟩
  · intro z
    have hf : {x ∈ penroseSide k ∩ closedBall c D | f x = z}.Finite :=
      hfin.subset fun _ hx ↦ hx.1
    refine (ncard_le_ncard_of_injOn g ?_ hi.injOn hf).trans (hsmall z)
    rintro ⟨i, j⟩ ⟨hi, hj, he⟩
    exact ⟨⟨hg _, mem_closedBall.mpr (by linarith [hdist i j hi hj])⟩, he⟩

end TDCSG.Five.Label

end

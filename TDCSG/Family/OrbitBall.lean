/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.SplitCube
import Mathlib.Topology.GDelta.Basic
import TDCSG.CriticalRadius.FrameTileConverse
import TDCSG.Family.RepeatWord
import TDCSG.Family.ShiftWord
import TDCSG.Family.SplitCubeScale
import TDCSG.Family.SplitCubeThreshold
import TDCSG.Family.WordCubeThreshold

/-!
# Split cubes from an orbit closure with interior

Some fixed rotation factor occurs on frames whose images of the seed are dense in a
closed ball. At every larger radius, conjugating a sufficiently short shift by these
frames gives a finite word cover of the ball for the rotated shift. Repeating three
such shifts yields split cubes with a common positive lower bound on their widths.
-/

@[expose] public section

open Metric Set TDCSG.CriticalRadius

namespace TDCSG.Family

private theorem exists_closedBall_of_interior_closure_orbit_nonempty {n : ℕ} {R : ℝ} {p : ℂ}
    (hn : n ≠ 0) (h : (interior (closure (orbit n n R R p))).Nonempty) :
    ∃ α x : ℂ, ∃ ρ > 0, ‖α‖ = 1 ∧ closedBall x ρ ⊆
      closure {z : ℂ | ∃ b, ReachableFrame n R p (α, b) ∧ z = α * p + b} := by
  classical
  let U := Polynomial.nthRootsFinset n (1 : ℂ)
  let S (α : U) := {z : ℂ | ∃ b, ReachableFrame n R p (α.1, b) ∧ z = α.1 * p + b}
  have hcover : orbit n n R R p ⊆ ⋃ α : U, S α := by
    rw [← image_reachableFrames_eq_orbit hn]
    rintro _ ⟨⟨a, b⟩, hf, rfl⟩
    change ReachableFrame n R p (a, b) at hf
    have ha : a ∈ U := (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).mpr
      (hf.pow_fst_eq_one hn)
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, b, hf, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : U, (interior (closure (S α))).Nonempty := by
    by_contra hall
    have hnd : IsNowhereDense (⋃ α : U, S α) :=
      .iUnion fun α ↦ not_nonempty_iff_eq_empty.mp fun hα ↦ hall ⟨α, hα⟩
    exact h.ne_empty (hnd.mono hcover)
  obtain ⟨x, hx⟩ := hα
  obtain ⟨ρ, hρ, hsub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  exact ⟨α, x, ρ, hρ, Complex.norm_eq_one_of_pow_eq_one
    ((Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).mp α.2) hn, hsub⟩

private theorem exists_word_of_conjugate_shift {n : ℕ} {R : ℝ} {p α b u : ℂ}
    (hα : α ≠ 0) (hf : ReachableFrame n R p (α, b)) (hu : FrameShift n R p u) :
    ∃ w, (∀ z, globalWord n w z = z + α * u) ∧
      WordValid n (R + ‖u‖) w (α * p + b) (α * p + b) := by
  obtain ⟨f, hvalid, hglob, _⟩ := exists_word_of_reachableFrame hf
  change ∀ z, globalWord n f z = α * z + b at hglob
  obtain ⟨A, hA⟩ := exists_wordFace_of_frameShift (r := R + ‖u‖) (v := 0) (w := 0) hu (by simp)
  refine ⟨f.reverse.map inverseLetter ++ (A ++ f), ?_, ?_⟩
  · intro z
    obtain ⟨y, rfl⟩ : ∃ y, globalWord n f y = z :=
      ⟨(z - b) / α, by rw [hglob, mul_div_cancel₀ _ hα, sub_add_cancel]⟩
    rw [globalWord_append, globalWord_reverse_inverse, globalWord_append, hA.translate,
      hglob, hglob]
    ring
  · rw [← hglob p, wordValid_append_iff]
    refine ⟨wordValid_reverse_inverse (hvalid.mono (le_add_of_nonneg_right (norm_nonneg _))), ?_⟩
    rw [globalWord_reverse_inverse, wordValid_append_iff, hA.translate]
    exact ⟨hA.base, wordValid_add hvalid⟩

private theorem hasWordCover_closedBall_of_frameShift {n : ℕ} {R r ρ : ℝ} {p α x u : ℂ}
    (hα : α ≠ 0) (hball : closedBall x ρ ⊆
      closure {z : ℂ | ∃ b, ReachableFrame n R p (α, b) ∧ z = α * p + b})
    (hu : FrameShift n R p u) (hsmall : ‖u‖ < r - R) :
    ∃ M, HasWordCover n r M (closedBall x ρ) (α * u) := by
  classical
  let F := {b : ℂ // ReachableFrame n R p (α, b)}
  choose W hW hval using fun b : F ↦ exists_word_of_conjugate_shift hα b.2 hu
  let δ := r - (R + ‖u‖)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hcover : closedBall x ρ ⊆ ⋃ b : F, ball (α * p + b.1) δ := by
    intro y hy
    obtain ⟨z, ⟨b, hb, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (hball hy) δ hδ
    exact mem_iUnion.mpr ⟨⟨b, hb⟩, hdist⟩
  obtain ⟨s, hs⟩ := (isCompact_closedBall x ρ).elim_finite_subcover _ (fun _ ↦ isOpen_ball) hcover
  refine ⟨s.card, s.image W, Finset.card_image_le, fun y hy ↦ ?_⟩
  obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.mp (hs hy)
  refine ⟨W b, Finset.mem_image_of_mem _ hb, hW b, ?_⟩
  have hdist := mem_ball.mp hyb
  rw [dist_eq_norm] at hdist
  have h := wordValid_add (v := y - (α * p + b.1)) (hval b)
  rw [add_sub_cancel] at h
  exact h.mono (by dsimp [δ] at hdist; linarith)

/-- If an orbit closure has interior, split cubes of uniformly positive width exist
at every larger radius. The number of covering words may depend on the radius. -/
theorem exists_hasSplitCube_forall_gt_of_interior_closure_orbit_nonempty {n : ℕ}
    {R : ℝ} {p : ℂ} (h : (interior (closure (orbit n n R R p))).Nonempty) :
    ∃ ε > 0, ∀ r > R, ∃ M, HasSplitCube n r M ε := by
  have hp : (orbit n n R R p).Infinite := by
    intro hfin
    obtain ⟨x, hx⟩ := h
    rw [hfin.isClosed.closure_eq] at hx
    exact infinite_of_mem_nhds x (mem_interior_iff_mem_nhds.mp hx) hfin
  have hn := order_ne_zero_of_nonempty ⟨R, infinite_GG_of_infinite_orbit hp⟩
  obtain ⟨α, x, ρ, hρ, hα, hball⟩ := exists_closedBall_of_interior_closure_orbit_nonempty hn h
  have hα₀ : α ≠ 0 := norm_ne_zero_iff.mp (hα.trans_ne one_ne_zero)
  refine ⟨ρ / 10, by positivity, fun r hr ↦ ?_⟩
  let δ := min (ρ / 10) (r - R)
  have hδ : 0 < δ := lt_min (by positivity) (sub_pos.mpr hr)
  obtain ⟨v, w, d, ht, hv, hw⟩ := exists_frameTile_of_infinite_orbit hn hp (half_pos hδ)
  obtain ⟨a, b, ha, hb, hd⟩ := ht.exists_smul_add_smul
  have hdle : ‖d‖ ≤ ‖v‖ + ‖w‖ := by
    rw [hd]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg ha.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ha.2
    · rw [norm_smul, Real.norm_of_nonneg hb.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hb.2
  have hsum : ‖v‖ + ‖w‖ < δ := by linarith
  have hmargin : ‖v‖ + ‖w‖ < r - R := hsum.trans_le (min_le_right _ _)
  have hcover {u : ℂ} := hasWordCover_closedBall_of_frameShift (u := u) (r := r) hα₀ hball
  refine hasSplitCube_of_hasWordCover_closedBall hρ ?_
    (hcover ht.shift_v (by linarith [norm_nonneg w]))
    (hcover ht.shift_w (by linarith [norm_nonneg v]))
    (hcover ht.shift_d (hdle.trans_lt hmargin)) ⟨a, b, ha, hb, ?_⟩ ?_
  · rw [norm_mul, norm_mul, hα, one_mul, one_mul]
    exact hsum.trans_le (min_le_left _ _)
  · rw [hd, mul_add, mul_smul_comm, mul_smul_comm]
  · intro k hk i j he
    apply ht.nat_smul_ne k hk i j
    apply mul_left_cancel₀ hα₀
    rw [mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm]
    exact he

/-- If an orbit closure has interior at a transcendental critical radius, split cubes
persist at a fixed positive width above it, and every bound on the number of words
eventually fails as the radius decreases to the threshold. -/
theorem hasSplitCube_unbounded_cover_of_interior_closure_orbit_nonempty {n : ℕ} {p : ℂ}
    (h : (interior (closure (orbit n n (criticalRadius n) (criticalRadius n) p))).Nonempty)
    (hR : ¬ IsAlgebraic ℚ (criticalRadius n)) :
    ∃ ε > 0, (∀ r > criticalRadius n, ∃ M, HasSplitCube n r M ε) ∧
      ∀ N : ℕ, ∃ s > criticalRadius n, ∀ r ≤ s, ∀ M, HasSplitCube n r M ε → N < M := by
  obtain ⟨ε, hε, hc⟩ := exists_hasSplitCube_forall_gt_of_interior_closure_orbit_nonempty h
  refine ⟨ε, hε, hc, fun N ↦ ?_⟩
  obtain ⟨s, hs, hnot⟩ := exists_not_hasSplitCube_of_not_isAlgebraic_criticalRadius hR N hε
  exact ⟨s, hs, fun r hr M hM ↦ lt_of_not_ge fun hle ↦ hnot r hr (hM.mono_card hle)⟩

end TDCSG.Family

end

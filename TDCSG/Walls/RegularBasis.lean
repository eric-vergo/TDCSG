/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.Regular
public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Two disk tests form a basis on the regular set

At noncrystallographic orders two open disks of the original radius suffice
to localize any point as precisely as desired. Their traces on the regular
mobile set are clopen, making this space zero-dimensional.
-/

@[expose] public section

open Set Metric TopologicalSpace TDCSG.Supercritical

namespace TDCSG.Exterior

variable {n : ℕ} {r : ℝ} {x c : ℂ}

/-- Intersect two disks whose centres approach opposite points of the circle about the target. -/
theorem exists_two_disks (hn : Admissible n n) (hr : 0 < r) (x : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ centers n, ∃ b ∈ centers n, x ∈ ball a r ∩ ball b r ∧
      closedBall a r ∩ closedBall b r ⊆ ball x ε := by
  let δ := min 1 (ε ^ 2 / (2 * r + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ₁ : δ ≤ 1 := min_le_left ..
  have hδ₂ : δ * (2 * r + 1) ≤ ε ^ 2 :=
    (le_div_iff₀ (by positivity : 0 < 2 * r + 1)).mp (min_le_right ..)
  have approx (p : ℂ) (hp : dist p x = r) :
      ∃ a ∈ centers n, x ∈ ball a r ∧ ∀ y ∈ closedBall a r, dist y p < r + δ := by
    have hp' : p ∈ closure (ball x r) := by rw [closure_ball _ hr.ne', mem_closedBall, hp]
    have hsub : ball x r ⊆ closure (centers n ∩ ball x r) :=
      fun z hz ↦ isOpen_ball.closure_inter ⟨dense_centers hn z, hz⟩
    obtain ⟨a, ⟨ha, hax⟩, hpa⟩ := Metric.mem_closure_iff.mp
      (closure_minimal hsub isClosed_closure hp') δ hδ
    refine ⟨a, ha, by rwa [mem_ball, dist_comm], fun y hy ↦ ?_⟩
    rw [dist_comm] at hpa
    exact (dist_triangle y a p).trans_lt (add_lt_add_of_le_of_lt (mem_closedBall.mp hy) hpa)
  obtain ⟨a, ha, hxa, hya⟩ := approx (x - r) (by
    rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr])
  obtain ⟨b, hb, hxb, hyb⟩ := approx (x + r) (by
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr])
  refine ⟨a, ha, b, hb, ⟨hxa, hxb⟩, ?_⟩
  rintro y ⟨hy, hy'⟩
  have h₁ := hya y hy
  have h₂ := hyb y hy'
  rw [dist_eq_norm, sub_sub_eq_add_sub, add_sub_right_comm] at h₁
  rw [dist_eq_norm, ← sub_sub] at h₂
  have hpara := parallelogram_law_with_norm ℝ (y - x) (r : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at hpara
  rw [mem_ball, dist_eq_norm]
  nlinarith [sq_lt_sq' (by linarith [norm_nonneg (y - x + (r : ℂ))]) h₁,
    sq_lt_sq' (by linarith [norm_nonneg (y - x - (r : ℂ))]) h₂]

/-- On regular mobile points, the strict and weak disk tests coincide. -/
theorem isClopen_regular_disk (hn : 2 < n) (hr : 0 < r) (hc : c ∈ centers n) :
    IsClopen {x : regular n r | dist (x : ℂ) c < r} := by
  have he : {x : regular n r | dist (x : ℂ) c < r} =
      {x : regular n r | dist (x : ℂ) c ≤ r} := by
    ext x
    simp only [mem_ofPred_eq]
    refine ⟨fun h ↦ le_of_lt h, fun h ↦ lt_of_le_of_ne h ?_⟩
    intro hx
    apply x.property.2
    exact (mem_locus_iff hn hr).mpr ⟨(mem_closure_mobile_iff hr).mp
      (subset_closure x.property.1), c, hc, hx⟩
  exact ⟨he.symm ▸ isClosed_le (continuous_subtype_val.dist continuous_const) continuous_const,
    isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const⟩

/-- Traces of intersections of two disks centred at unrestricted images of either generator. -/
def diskPairs (n : ℕ) (r : ℝ) : Set (Set (regular n r)) :=
  {s | ∃ a ∈ centers n, ∃ b ∈ centers n,
    s = {x : regular n r | dist (x : ℂ) a < r} ∩ {x : regular n r | dist (x : ℂ) b < r}}

theorem isClopen_diskPairs (hn : 2 < n) (hr : 0 < r) {s : Set (regular n r)}
    (hs : s ∈ diskPairs n r) : IsClopen s := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hs
  exact (isClopen_regular_disk hn hr ha).inter (isClopen_regular_disk hn hr hb)

theorem isTopologicalBasis_diskPairs (hn : Admissible n n) (hr : 0 < r) :
    IsTopologicalBasis (diskPairs n r) := by
  apply isTopologicalBasis_of_isOpen_of_nhds (fun _ hs ↦ (isClopen_diskPairs hn.1 hr hs).isOpen)
  intro x u hx hu
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds hx)
  obtain ⟨a, ha, b, hb, hmem, hsmall⟩ := exists_two_disks hn hr x hε
  refine ⟨_, ⟨a, ha, b, hb, rfl⟩, hmem, fun y hy ↦ hsub ?_⟩
  exact hsmall ⟨ball_subset_closedBall hy.1, ball_subset_closedBall hy.2⟩

theorem zeroDimensionalSpace_regular (hn : Admissible n n) (hr : 0 < r) :
    ZeroDimensionalSpace (regular n r) := by
  exact ZeroDimensionalSpace.of_isTopologicalBasis (fun _ ↦ isClopen_diskPairs hn.1 hr)
    (isTopologicalBasis_diskPairs hn hr)

theorem totallyDisconnectedSpace_regular (hn : Admissible n n) (hr : 0 < r) :
    TotallyDisconnectedSpace (regular n r) := by
  let := zeroDimensionalSpace_regular hn hr
  infer_instance

end TDCSG.Exterior

end

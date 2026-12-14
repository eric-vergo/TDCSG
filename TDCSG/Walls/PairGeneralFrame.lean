/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PairFrame
public import TDCSG.Walls.PhaseSeparationThreshold
public import TDCSG.Continuation.AttainmentExact
import all TDCSG.Walls.PhaseSeparation
import TDCSG.Family.ShiftWord

/-!
# Common corrections at admissible equal orders

Two attainable endpoints of one prescribed slope determine a represented
translation, even after rotating the difference by any permitted slope.
Realizing that translation at zero at a smaller radius makes one word
available on a large common ball.
-/

public section

open Set Metric Equiv TDCSG.CriticalRadius TDCSG.Family TDCSG.Continuation

namespace TDCSG.Supercritical.PairFrame

variable {n : ℕ} {r R : ℝ} {m v w u ζ t t₀ : ℂ}

/-- A represented translation comes from composing the second frame with
the inverse of the first and conjugating by a turn of slope `ζ`. -/
private theorem represented_difference (hn : n ≠ 0) (hζ : ζ ^ n = 1)
    (ht : w + t ∈ frameEndpoints n R m u) (ht₀ : w + t₀ ∈ frameEndpoints n R m u) :
    ∃ a, globalWord n a = fun z ↦ 1 * z + ζ * (t₀ - t) := by
  have hF := (active_iff_reachableFrame hn).mpr ((mem_frameEndpoints_iff_reachableFrame hn).mp ht)
  have hB := (active_iff_reachableFrame hn).mpr ((mem_frameEndpoints_iff_reachableFrame hn).mp ht₀)
  have hR := (active_iff_reachableFrame hn).mpr (frame_at_center hn hζ)
  obtain ⟨F, ⟨a, ha, -⟩, -, hFi⟩ := hF.exists_inverse
  obtain ⟨J, ⟨b, hb, -⟩, -, hJi⟩ := hR.exists_inverse
  obtain ⟨c, hc, -⟩ := hB
  obtain ⟨d, hd, -⟩ := hR
  refine ⟨b ++ a ++ c ++ d, ?_⟩
  funext z
  rw [globalWord_append, globalWord_append, globalWord_append, hb, ha, hc, hd]
  have hF' : u * F (J z) + (w + t - u * m) = J z := hFi _
  have hJ' : ζ * J z + (leftCenter - ζ * leftCenter) = z := hJi _
  linear_combination ζ * hF' + hJ'

/-- A short rotated endpoint difference is available simultaneously at all
points within `r - (superRadius n n + 1)` of the origin. -/
theorem correct_difference (hn : Admissible n n) (hζ : ζ ^ n = 1)
    (ht : w + t ∈ frameEndpoints n R m u) (ht₀ : w + t₀ ∈ frameEndpoints n R m u)
    (hsmall : ‖t₀ - t‖ ≤ 1) (r : ℝ) :
    ∃ g : GG n n r r, ∀ z : ℂ, ‖z‖ ≤ r - (superRadius n n + 1) →
      g.val z = z + ζ * (t₀ - t) := by
  have hn' : n ≠ 0 := by linarith [hn.left_le]
  have hmem (x : ℂ) (hx : ‖x‖ ≤ 1) : x ∈ closedUnion (superRadius n n + 1) := by
    right
    rw [rightDisk, mem_closedBall, dist_eq_norm, rightCenter]
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [two_le_superRadius hn])
  have ha := active_of_supercritical_endpoints hn
    (.inl (lt_add_one (superRadius n n))) (represented_difference hn' hζ ht ht₀)
    (hmem 0 (by simp)) (hmem _ (by
      simpa only [mul_zero, zero_add, norm_mul, Complex.norm_eq_one_of_pow_eq_one hζ hn', one_mul]
        using hsmall))
  have hf := (active_iff_reachableFrame hn').mp ha
  rw [← sub_sub_cancel r (superRadius n n + 1)] at hf
  obtain ⟨g, hg⟩ := move_ball hn' hf
  exact ⟨g, fun z hz ↦ by simpa using hg z (mem_closedBall_zero_iff.mpr hz)⟩

/-- Near an interior target midpoint in the right disk, perturbations
attainable at any prescribed slope are dense in a neighbourhood of zero. -/
theorem perturbation_nhds (hn : Admissible n n) (hR : superRadius n n < R)
    (hm : m ∈ closedUnion R) (hu : u ^ n = 1) (hw : ‖w - 1‖ < R) :
    closure {t : ℂ | w + t ∈ frameEndpoints n R m u} ∈ nhds (0 : ℂ) := by
  have hn' : n ≠ 0 := by linarith [hn.left_le]
  have hpos : 0 < R := by linarith [two_le_superRadius hn]
  have hd := dense_frameEndpoints_of_dense_center hn' hpos
    ((allDense_of_superRadius_lt hn hR).2 m hm (.inl (mem_closedBall_self hpos.le)))
    (strict_dense_leftCenter_of_superRadius_lt hn hR) hu
  have ho : IsOpen {t : ℂ | ‖w + t - 1‖ < R} := isOpen_lt (by fun_prop) continuous_const
  refine Filter.mem_of_superset (ho.mem_nhds (show (0 : ℂ) ∈ _ from by simpa using hw)) ?_
  intro t ht
  have ht' : w + t ∈ closedUnion R :=
    .inr (mem_closedBall.mpr (by rw [dist_eq_norm]; exact le_of_lt ht))
  have him : t ∈ (fun z ↦ z - w) '' closure (frameEndpoints n R m u) :=
    ⟨_, hd ht', by simp⟩
  refine closure_mono ?_ (image_closure_subset_closure_image (by fun_prop) him)
  rintro _ ⟨z, hz, rfl⟩
  change w + (z - w) ∈ frameEndpoints n R m u
  rwa [add_sub_cancel]

/-- Lift a prescribed midpoint frame to one word moving both labels. -/
theorem move_endpoints (hn : n ≠ 0) (ht : w + t ∈ frameEndpoints n (r - ‖v‖) m u) :
    ∃ g : GG n n r r, g.val (m + v) = w + t + u * v ∧ g.val (m - v) = w + t - u * v := by
  obtain ⟨g, hg⟩ := move_ball hn ((mem_frameEndpoints_iff_reachableFrame hn).mp ht)
  refine ⟨g, ?_, ?_⟩
  · rw [hg _ (by simp [dist_eq_norm])]
    dsimp
    ring
  · rw [hg _ (by simp [dist_eq_norm, sub_eq_add_neg])]
    dsimp
    ring

end TDCSG.Supercritical.PairFrame

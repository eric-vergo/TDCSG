/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FrameBall
public import TDCSG.CriticalRadius.SeedThreshold
import TDCSG.CriticalRadius.MinimalInterior
import TDCSG.Family.SegmentLine
import TDCSG.ForMathlib.BoundedSteps

/-!
# Segments in strict-invariant sets with empty interior

Frontiers of strict-invariant sets are strict-invariant. In a closed strict-invariant set
with empty interior, short shifts cannot span the plane at any smaller radius. A seed
whose threshold is strictly smaller than the radius therefore lies on a segment of the
set extending in both directions by the difference of the radii.
-/

public section

open Complex Metric Set TDCSG.Family

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r s : ℝ} {x : ℂ} {D F : Set ℂ}

/-- Invariance under strict moves passes to the frontier. -/
theorem strictOrbit_subset_frontier (hn : n ≠ 0) (hD : ∀ z ∈ D, strictOrbit n s z ⊆ D)
    (hx : x ∈ frontier D) : strictOrbit n s x ⊆ frontier D := by
  intro y hy
  exact ⟨strictOrbit_subset_of_mem_closure hn hD hx.1 hy,
    fun hi ↦ hx.2 (strictOrbit_subset_interior hn hD hi (mem_strictOrbit_comm.mp hy))⟩

/-- Independent small shifts at a smaller radius would put an open ball in the set. -/
theorem not_hasSmallFrameBasis_of_interior_eq_empty (hn : n ≠ 0) (hc : IsClosed F)
    (hF : ∀ z ∈ F, strictOrbit n s z ⊆ F) (hi : interior F = ∅) (hx : x ∈ F)
    (hrs : r < s) : ¬ HasSmallFrameBasis n r x := by
  intro h
  have hball : closedBall x (s - r) ⊆ F :=
    (closedBall_subset_closure_strictOrbit_of_forall_gt_hasSmallFrameBasis hn
      (fun _ ht ↦ h.mono ht.le) (fun _ _ ↦ subset_closure (mem_orbit_self _ _ _ _ _)) hrs).trans
      (closure_minimal (hF x hx) hc)
  have hint : x ∈ interior F :=
    mem_interior_iff_mem_nhds.mpr
      (Metric.nhds_basis_closedBall.mem_iff.mpr ⟨_, sub_pos.mpr hrs, hball⟩)
  exact (show (interior F).Nonempty from ⟨x, hint⟩).ne_empty hi

/-- From the seed threshold up to the strict radius, the full orbit closure stays in
the set, is covered by finitely many lines, and contains a nontrivial segment. -/
theorem closure_orbit_of_interior_eq_empty (hn : (infiniteRadii n).Nonempty) (hc : IsClosed F)
    (hF : ∀ z ∈ F, strictOrbit n s z ⊆ F) (hi : interior F = ∅) (hx : x ∈ F)
    (hr : seedThreshold n x ≤ r) (hrs : r < s) :
    closure (orbit n n r r x) ⊆ F ∧ CoveredByLines (closure (orbit n n r r x)) ∧
      ∃ p q : ℂ, p ≠ q ∧ segment ℝ p q ⊆ closure (orbit n n r r x) := by
  have hn' := order_ne_zero_of_nonempty hn
  have hb := not_hasSmallFrameBasis_of_interior_eq_empty hn' hc hF hi hx hrs
  have hinf := (infinite_orbit_iff_seedThreshold_le hn).mpr hr
  obtain ⟨p, q, α, hpq, -, hseg⟩ :=
    exists_segment_frameEndpoints_of_not_hasSmallFrameBasis hn' hinf hb
  exact ⟨closure_minimal (fun _ hz ↦ hF x hx ⟨r, hrs, hz⟩) hc,
    coveredByLines_closure_orbit_of_not_hasSmallFrameBasis hinf hb, p, q, hpq,
    hseg.trans (closure_mono (inter_subset_left.trans (frameEndpoints_subset_orbit hn')))⟩

private theorem FrameShift.exists_near_smul {u : ℂ} (hu : FrameShift n r x u) (hn : n ≠ 0)
    {a : ℝ} (hs : ‖a • u‖ + ‖u‖ < s - r) :
    ∃ y ∈ strictOrbit n s x, dist (x + a • u) y ≤ ‖u‖ := by
  let R := r + (‖a • u‖ + ‖u‖)
  let P := {z : ℂ | x + z ∈ orbit n n R R x}
  have hzero : (0 : ℂ) ∈ P := by simpa [P] using mem_orbit_self n n R R x
  have hcoord : a • u = a • u + (0 : ℝ) • (0 : ℂ) := by simp
  obtain ⟨z, hz, hd⟩ := exists_mem_norm_sub_le_of_bounded_steps hcoord hzero (by
    intro v hv z hz hzv
    rcases hv with rfl | rfl
    · have hz₀ : ‖z‖ ≤ R - r := by simpa [R] using hz
      have hz₁ : ‖z + v‖ ≤ R - r := by simpa [R] using hzv
      refine ⟨hu.add_mem_orbit hn hz₀ hz₁, fun h ↦ ?_⟩
      simpa [P] using hu.neg.add_mem_orbit hn hz₁ (by simpa using hz₀) h
    · simp)
  refine ⟨x + z, ⟨R, by unfold R; linarith, hz⟩, ?_⟩
  rw [dist_comm, dist_eq_norm, add_sub_add_left_eq_sub]
  simpa using hd

/-- If all sufficiently short shifts point along a single line, then at a larger
radius the strict orbit closure contains the full segment of the radius increment
on either side of the seed along that line. -/
theorem segment_subset_closure_strictOrbit_of_direction {V : ℂ} {δ : ℝ} (hn : n ≠ 0)
    (hx : (orbit n n r r x).Infinite) (hV : ‖V‖ = 1) (hδ : 0 < δ)
    (hdir : ∀ v : ℂ, FrameShift n r x v → ‖v‖ < δ → (v / V).im = 0) (hrs : r < s) :
    segment ℝ (x - (s - r) • V) (x + (s - r) • V) ⊆ closure (strictOrbit n s x) := by
  let f : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap x (x + V)
  have hf (t : ℝ) : f t = x + t • V := by
    simp only [f, AffineMap.lineMap_apply_module', add_sub_cancel_left, add_comm]
  have hmap : MapsTo f (Ioo (-(s - r)) (s - r)) (closure (strictOrbit n s x)) := by
    intro t ht
    have hmargin := sub_pos.mpr (abs_lt.mpr ht)
    refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    obtain ⟨u, hu, hu₀, hd⟩ :=
      exists_nonzero_frameShift_norm_lt hn hx (lt_min hδ (lt_min hε hmargin))
    obtain ⟨hdδ, hd'⟩ := lt_min_iff.mp hd
    obtain ⟨hdε, hds⟩ := lt_min_iff.mp hd'
    have hV₀ := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
    have he : ((u / V).re : ℂ) = u / V := by
      simpa only [hdir u hu hdδ, ofReal_zero, zero_mul, add_zero] using re_add_im (u / V)
    have heu : (u / V).re • V = u := by rw [real_smul, he, div_mul_cancel₀ _ hV₀]
    have hne : (u / V).re ≠ 0 := fun h ↦ hu₀ (by simpa [h] using heu.symm)
    have hmul : (t / (u / V).re) • u = t • V := by
      calc
        _ = (t / (u / V).re) • ((u / V).re • V) := by rw [heu]
        _ = _ := by rw [smul_smul, div_mul_cancel₀ _ hne]
    obtain ⟨y, hy, hxy⟩ := hu.exists_near_smul hn (a := t / (u / V).re) (s := s) (by
      rw [hmul, norm_smul, Real.norm_eq_abs, hV, mul_one]
      linarith)
    rw [hmul, ← hf] at hxy
    exact ⟨y, hy, hxy.trans_lt hdε⟩
  have hlt : -(s - r) < s - r := by linarith
  have hclosed := hmap.closure_left (by unfold f; fun_prop) isClosed_closure
  rw [closure_Ioo hlt.ne, ← segment_eq_Icc hlt.le] at hclosed
  have hleft : f (-(s - r)) = x - (s - r) • V := by rw [hf, neg_smul, ← sub_eq_add_neg]
  rw [← hleft, ← hf, ← image_segment]
  exact hclosed.image_subset

/-- Each seed below the strict radius lies on a segment in the set with half-length
equal to the gap between its threshold and the strict radius. -/
theorem exists_centered_segment_of_seedThreshold_lt (hn : (infiniteRadii n).Nonempty)
    (hc : IsClosed F) (hF : ∀ z ∈ F, strictOrbit n s z ⊆ F) (hi : interior F = ∅)
    (hx : x ∈ F) (hs : seedThreshold n x < s) :
    ∃ V : ℂ, ‖V‖ = 1 ∧ segment ℝ (x - (s - seedThreshold n x) • V)
      (x + (s - seedThreshold n x) • V) ⊆ F := by
  have hn' := order_ne_zero_of_nonempty hn
  have hinf := infinite_orbit_seedThreshold hn x
  have hb := not_hasSmallFrameBasis_of_interior_eq_empty hn' hc hF hi hx hs
  obtain ⟨V, δ, hV, hδ, hdir⟩ := exists_direction_of_not_hasSmallFrameBasis hn' hinf hb
  exact ⟨V, hV, (segment_subset_closure_strictOrbit_of_direction hn' hinf hV hδ hdir hs).trans
    (closure_minimal (hF x hx) hc)⟩

/-- If the set contains no nontrivial segment, every seed with infinite full orbit
at the strict radius has that radius as its threshold. -/
theorem seedThreshold_eq_of_no_segment (hn : (infiniteRadii n).Nonempty) (hc : IsClosed F)
    (hF : ∀ z ∈ F, strictOrbit n s z ⊆ F) (hi : interior F = ∅) (hx : x ∈ F)
    (hinf : (orbit n n s s x).Infinite) (hseg : ¬ ∃ p q : ℂ, p ≠ q ∧ segment ℝ p q ⊆ F) :
    seedThreshold n x = s := by
  refine ((infinite_orbit_iff_seedThreshold_le hn).mp hinf).eq_of_not_lt fun hs ↦ ?_
  obtain ⟨hsub, -, p, q, hpq, hpqs⟩ := closure_orbit_of_interior_eq_empty hn hc hF hi hx le_rfl hs
  exact hseg ⟨p, q, hpq, hpqs.trans hsub⟩

end TDCSG.CriticalRadius

end

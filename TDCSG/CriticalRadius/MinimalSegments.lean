/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.ShiftLines
import TDCSG.CriticalRadius.MinimalAvoidance
import TDCSG.CriticalRadius.SegmentClip

/-!
# Minimal strict sets supported on finitely many segments

All infinite strict orbits reach a relatively open segment patch with a common length bound.
Taking the closures of the successive strict preimages of the segment stays in the minimal
set and gives a finite union of closed segments containing a dense strict orbit.
-/

public section

open Metric Set

namespace TDCSG.CriticalRadius

private noncomputable def segmentUnion (T : Finset (ℂ × ℂ)) : Set ℂ :=
  ⋃ e ∈ T, segment ℝ e.1 e.2

private theorem segmentUnion_union (T U : Finset (ℂ × ℂ)) :
    segmentUnion (T ∪ U) = segmentUnion T ∪ segmentUnion U := by
  classical
  ext x
  simp only [segmentUnion, mem_iUnion, mem_union, Finset.mem_union]
  aesop

private noncomputable def strictPreimageClosure (n : ℕ) (r : ℝ) (c : ℂ) (S : Set ℂ) : Set ℂ :=
  closure (ball c r ∩ rotation n c ⁻¹' S)

private theorem exists_segmentUnion_eq_strictPreimageClosure
    (n : ℕ) (r : ℝ) (c : ℂ) (T : Finset (ℂ × ℂ)) :
    ∃ U : Finset (ℂ × ℂ), strictPreimageClosure n r c (segmentUnion T) = segmentUnion U := by
  classical
  have hclip (e : ℂ × ℂ) : ∃ U : Finset (ℂ × ℂ),
      strictPreimageClosure n r c (segment ℝ e.1 e.2) = segmentUnion U := by
    rcases closure_ball_inter_rotation_preimage_segment n c r e.1 e.2 with h | ⟨p, q, h⟩
    · exact ⟨∅, by simpa [strictPreimageClosure, segmentUnion] using h⟩
    · exact ⟨{(p, q)}, by simpa [strictPreimageClosure, segmentUnion] using h⟩
  choose U hU using hclip
  refine ⟨T.biUnion U, ?_⟩
  unfold strictPreimageClosure segmentUnion
  rw [preimage_iUnion₂, inter_iUnion₂, T.closure_biUnion]
  change (⋃ e ∈ T, strictPreimageClosure n r c (segment ℝ e.1 e.2)) = _
  simp only [hU]
  ext x
  simp only [segmentUnion, mem_iUnion, Finset.mem_biUnion]
  aesop

/-- A minimal strict set with a relatively open patch on one of its segments is a finite
union of closed segments. -/
theorem IsMinimalStrictSet.exists_segmentUnion_of_segment_patch {n : ℕ} {r : ℝ}
    {K U : Set ℂ} {p q : ℂ} (hK : IsMinimalStrictSet n r K) (hU : IsOpen U)
    (hne : (K ∩ U).Nonempty) (hseg : segment ℝ p q ⊆ K) (hpatch : K ∩ U ⊆ segment ℝ p q) :
    ∃ T : Finset (ℂ × ℂ), K = ⋃ e ∈ T, segment ℝ e.1 e.2 := by
  classical
  let E : ℕ → Set ℂ := Nat.rec (segment ℝ p q) fun _ S ↦
    S ∪ strictPreimageClosure n r leftCenter S ∪ strictPreimageClosure n r rightCenter S
  have hpre {S : Set ℂ} (hS : S ⊆ K) {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
      strictPreimageClosure n r c S ⊆ K :=
    closure_minimal (fun x hx ↦ hK.invariant _ (hS hx.2)
      (mem_strictOrbit_comm.1 (rotation_mem_strictOrbit_of_mem_ball hc hx.1))) hK.compact.isClosed
  have hEK (j : ℕ) : E j ⊆ K := by
    induction j with
    | zero => exact hseg
    | succ j ih => exact union_subset (union_subset ih (hpre ih (by simp))) (hpre ih (by simp))
  have hT (j : ℕ) : ∃ T : Finset (ℂ × ℂ), E j = segmentUnion T := by
    induction j with
    | zero => exact ⟨{(p, q)}, by simp [E, segmentUnion]⟩
    | succ j ih =>
      obtain ⟨T, hT⟩ := ih
      obtain ⟨L, hL⟩ := exists_segmentUnion_eq_strictPreimageClosure n r leftCenter T
      obtain ⟨R, hR⟩ := exists_segmentUnion_eq_strictPreimageClosure n r rightCenter T
      refine ⟨T ∪ L ∪ R, ?_⟩
      change E j ∪ strictPreimageClosure n r leftCenter (E j) ∪
        strictPreimageClosure n r rightCenter (E j) = _
      rw [hT, hL, hR, segmentUnion_union, segmentUnion_union]
  have hmem_succ {j : ℕ} {x : ℂ} (hx : x ∈ E j) : x ∈ E (j + 1) :=
    Or.inl (Or.inl hx)
  have hmem_pre {j : ℕ} {x c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
      (hx : x ∈ ball c r) (hy : rotation n c x ∈ E j) : x ∈ E (j + 1) := by
    rcases hc with rfl | rfl
    · exact Or.inl (Or.inr (subset_closure ⟨hx, hy⟩))
    · exact Or.inr (subset_closure ⟨hx, hy⟩)
  have hreach {s : ℝ} (hs : s < r) {x : ℂ} (j : ℕ) {d : ℕ} {y : ℂ}
      (hy : y ∈ orbitWordBall n s j x) (hyE : y ∈ E d) : x ∈ E (d + j) := by
    induction j generalizing d y with
    | zero =>
      have he : y = x := Finset.mem_singleton.mp hy
      simpa only [he, Nat.add_zero] using hyE
    | succ j ih =>
      rcases mem_orbitWordBall_succ_iff.mp hy with hy | ⟨z, hz, c, hc, hzc, rfl⟩
      · simpa only [Nat.add_succ] using hmem_succ (ih hy hyE)
      · simpa only [Nat.succ_add, Nat.add_succ] using
          ih (d := d + 1) hz (hmem_pre hc (closedBall_subset_ball hs hzc) hyE)
  obtain ⟨j, hj⟩ := hK.exists_strictWordHits_of_infinite hU hne
  obtain ⟨T, hTE⟩ := hT j
  obtain ⟨x, hx, hinf⟩ := hK.exists_infinite
  have hsub : strictOrbit n r x ⊆ E j := by
    intro z hz
    have hzK := hK.invariant x hx hz
    have hzinf := (strictOrbit_eq_of_mem hz).symm ▸ hinf
    obtain ⟨s, hs, y, hy, hyU⟩ := hj z hzK hzinf
    have hyK : y ∈ K := hK.invariant z hzK ⟨s, hs,
      orbitWordBall_subset_orbit n s j z hy⟩
    simpa only [Nat.zero_add] using hreach hs j (d := 0) hy (hpatch ⟨hyK, hyU⟩)
  have hclosed : IsClosed (E j) := by
    rw [hTE]
    refine isClosed_biUnion_finset fun e _ ↦ ?_
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  refine ⟨T, ?_⟩
  have hEq : K = E j := ((hK.dense x hx hinf).symm.subset.trans
    (closure_minimal hsub hclosed)).antisymm (hEK j)
  exact hEq.trans hTE

/-- A minimal strict set covered by finitely many lines is a finite union of closed
segments. -/
theorem IsMinimalStrictSet.exists_segmentUnion_of_coveredByLines {n : ℕ} {r : ℝ} {K : Set ℂ}
    (hK : IsMinimalStrictSet n r K) (hline : CoveredByLines K) :
    ∃ T : Finset (ℂ × ℂ), K = ⋃ e ∈ T, segment ℝ e.1 e.2 := by
  obtain ⟨p, q, -, hseg, U, hU, hne, hpatch⟩ := hK.exists_segment_patch_of_coveredByLines hline
  exact hK.exists_segmentUnion_of_segment_patch hU hne hseg hpatch

end TDCSG.CriticalRadius

end

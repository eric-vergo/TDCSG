/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.SplitCubeMesh
import TDCSG.DiskUnion
import TDCSG.Family.WordCoverLimit

/-!
# Linear word bounds for thin split cubes

For a split cube with two arbitrarily short displacements, one word suffices on the
short face after a small increase in radius. Sampling the long edge suffices for each
of the remaining faces. The resulting bound on the number of words is linear in the
reciprocal of the increase in radius.
-/

@[expose] public section

namespace TDCSG.Family

variable {n M k : ℕ} {R s r L η : ℝ} {p v w d : ℂ}

/-- Split cubes of bounded word count with a lower bound on the first edge and
arbitrarily small total length of the other two edges. -/
def HasThinSplitCubes (n : ℕ) (r : ℝ) (M : ℕ) (L : ℝ) : Prop :=
  ∀ η > 0, ∃ p v w d : ℂ, L ≤ ‖v‖ ∧ ‖w‖ + ‖d‖ < η ∧ SplitCube n r M p v w d

/-- The long edge gives a lower bound on the total width. -/
theorem HasThinSplitCubes.hasSplitCube (h : HasThinSplitCubes n r M L) :
    HasSplitCube n r M L := by
  obtain ⟨p, v, w, d, hv, _, hc⟩ := h 1 one_pos
  exact ⟨p, v, w, d, hv.trans (le_add_of_nonneg_right (norm_nonneg _)), hc⟩

/-- A larger word bound works for the same thin cubes. -/
theorem HasThinSplitCubes.mono_card (h : HasThinSplitCubes n r M L) (hk : M ≤ k) :
    HasThinSplitCubes n r k L := by
  intro η hη
  obtain ⟨p, v, w, d, hv, hw, hc⟩ := h η hη
  exact ⟨p, v, w, d, hv, hw, hc.face_v.mono_card hk, hc.face_w.mono_card hk,
    hc.face_d.mono_card hk, hc.exists_smul_add_smul, hc.nat_smul_ne⟩

/-- One row of samples along the long edge covers each long face. The short face
admits a single word. -/
theorem SplitCube.thin_mesh (h : SplitCube n s M p v w d) (hk : 0 < k)
    (hgap : (s + 1) / k + (‖w‖ + ‖d‖) ≤ r - s) :
    HasWordCover n r 1 (cubeFace p w d) v ∧ SplitCube n r k p v w d := by
  have hbound (x : ℂ) (hx : x ∈ cubeFace p v w) : ‖x‖ ≤ s + 1 := by
    simpa only [max_self, add_comm] using
      norm_le_of_mem_diskUnion (h.face_d.mem_diskUnion hx h.displacement_ne_zero)
  have hv : ‖v‖ ≤ 2 * (s + 1) := by
    have h₁ := hbound p (self_mem_cubeFace _ _ _)
    have h₂ := hbound (p + v) ⟨1, 0, by simp, by simp, by simp⟩
    have h₃ := norm_sub_le (p + v) p
    rw [add_sub_cancel_left] at h₃
    linarith only [h₁, h₂, h₃]
  have hlen : ‖v‖ / (2 * k) ≤ (s + 1) / k := by
    rw [div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (by linarith only [hv]) (by positivity)
  have hshort : HasWordCover n r 1 (cubeFace p w d) v := by
    refine h.face_v.cubeFace_thin_mesh one_pos ?_
    rw [Nat.cast_one, mul_one]
    linarith only [hgap, hlen, show 0 ≤ ‖v‖ / (2 * k) by positivity, norm_nonneg w]
  exact ⟨hshort, hshort.mono_card hk,
    h.face_w.cubeFace_thin_mesh hk (by linarith only [hgap, hlen, norm_nonneg w]),
    h.face_d.cubeFace_thin_mesh hk (by linarith only [hgap, hlen, norm_nonneg d]),
    h.exists_smul_add_smul, h.nat_smul_ne⟩

/-- The mesh size may be prescribed as soon as its product with the radius gap
exceeds the bound on the distance of a seed from the origin. -/
theorem exists_thin_splitCube_mesh_of_forall_gt
    (h : ∀ s > R, ∀ δ > 0, ∃ (M : ℕ) (p v w d : ℂ),
      L ≤ ‖v‖ ∧ ‖w‖ + ‖d‖ < δ ∧ SplitCube n s M p v w d)
    (hk : 0 < k) (hgap : R + 1 < k * (r - R)) (hη : 0 < η) :
    ∃ p v w d : ℂ, L ≤ ‖v‖ ∧ ‖w‖ + ‖d‖ < η ∧
      HasWordCover n r 1 (cubeFace p w d) v ∧ SplitCube n r k p v w d := by
  have hden : 0 < (k : ℝ) + 1 := by positivity
  have hlt : R < (k * r - 1) / (k + 1) := (lt_div_iff₀ hden).2 (by linarith)
  obtain ⟨s, hRs, hs⟩ := exists_between hlt
  have hδ : 0 < r - s - (s + 1) / k := by
    rw [sub_pos, div_lt_iff₀ (by positivity : 0 < (k : ℝ))]
    linarith only [(lt_div_iff₀ hden).1 hs]
  obtain ⟨M, p, v, w, d, hv, hwd, hc⟩ := h s hRs _ (lt_min hη hδ)
  obtain ⟨hle, hsmall⟩ := lt_min_iff.1 hwd
  exact ⟨p, v, w, d, hv, hle, hc.thin_mesh hk (by linarith only [hsmall])⟩

/-- When the word count is unrestricted above the limiting radius, it can be
bounded linearly in the reciprocal of the radius gap while preserving thinness. -/
theorem hasThinSplitCubes_mesh_of_forall_gt
    (h : ∀ s > R, ∀ δ > 0, ∃ (M : ℕ) (p v w d : ℂ),
      L ≤ ‖v‖ ∧ ‖w‖ + ‖d‖ < δ ∧ SplitCube n s M p v w d) (hr : R < r) :
    HasThinSplitCubes n r (⌊(R + 1) / (r - R)⌋₊ + 1) L := by
  have hgap : R + 1 < ((⌊(R + 1) / (r - R)⌋₊ + 1 : ℕ) : ℝ) * (r - R) := by
    apply (div_lt_iff₀ (sub_pos.mpr hr)).mp
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((R + 1) / (r - R))
  intro η hη
  obtain ⟨p, v, w, d, hv, hw, _, hc⟩ :=
    exists_thin_splitCube_mesh_of_forall_gt h (Nat.succ_pos _) hgap hη
  exact ⟨p, v, w, d, hv, hw, hc⟩

end TDCSG.Family

end

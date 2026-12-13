/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.SplitCube
import TDCSG.DiskUnion
import TDCSG.Family.RepeatWord
import TDCSG.Family.WordCoverLimit

/-!
# Quantitative word bounds for split cubes

Subdivide the parameter square of a face into `k ^ 2` equal cells and select one word
at the center of each. Multiplying the displacement from the center by `2 * k` gives
the difference between two points of the full face. For a nonzero translation both
points lie in the disk union. This controls the radius increase needed to use the
selected word throughout its cell, independently of the original cover size.
-/

@[expose] public section

open Set

namespace TDCSG.Family

variable {n M k : ℕ} {R s r ε : ℝ} {p v w d : ℂ}

private noncomputable def cellMidpoint (i : Fin k) : ℝ :=
  ((i.val : ℝ) + 1 / 2) / k

private theorem cellMidpoint_mem (i : Fin k) : cellMidpoint i ∈ Icc 0 1 := by
  have hle : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
  have hk : 0 < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) i.val]
  delta cellMidpoint
  exact ⟨by positivity, (div_le_one hk).2 (by linarith)⟩

private theorem exists_cell {a : ℝ} (hk : 0 < k) (ha : a ∈ Icc 0 1) :
    ∃ i : Fin k, ∃ u ∈ Icc (0 : ℝ) 1,
      (2 * k : ℝ) * (a - cellMidpoint i) = u - (1 - u) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hex : ∃ i : Fin k, (i.val : ℝ) ≤ k * a ∧ (k : ℝ) * a ≤ (i.val : ℝ) + 1 := by
    rcases ha.2.lt_or_eq with h | h
    · have hlt : ⌊(k : ℝ) * a⌋₊ < k :=
        (Nat.floor_lt' hk.ne').2 (mul_lt_of_lt_one_right hk' h)
      exact ⟨⟨_, hlt⟩, Nat.floor_le (mul_nonneg hk'.le ha.1), (Nat.lt_floor_add_one _).le⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      exact ⟨Fin.last m, by simp [h]⟩
  obtain ⟨i, h₁, h₂⟩ := hex
  refine ⟨i, k * a - i.val, ⟨sub_nonneg.mpr h₁, by linarith⟩, ?_⟩
  delta cellMidpoint
  field_simp
  ring

private theorem exists_close_cell_center (hk : 0 < k) (hgap : s + 1 ≤ k * (r - s))
    (hbound : ∀ x ∈ cubeFace p v w, ‖x‖ ≤ s + 1) {x : ℂ} (hx : x ∈ cubeFace p v w) :
    ∃ i j : Fin k, ‖x - (p + cellMidpoint i • v + cellMidpoint j • w)‖ ≤ r - s := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hx
  obtain ⟨i, u, hu, hi⟩ := exists_cell hk ha
  obtain ⟨j, y, hy, hj⟩ := exists_cell hk hb
  refine ⟨i, j, ?_⟩
  have h₁ := hbound _ ⟨u, y, hu, hy, rfl⟩
  have h₂ := hbound _ ⟨1 - u, 1 - y, ⟨sub_nonneg.2 hu.2, sub_le_self _ hu.1⟩,
    ⟨sub_nonneg.2 hy.2, sub_le_self _ hy.1⟩, rfl⟩
  have he : (2 * k : ℝ) •
      (p + a • v + b • w - (p + cellMidpoint i • v + cellMidpoint j • w)) =
      p + u • v + y • w - (p + (1 - u) • v + (1 - y) • w) := by
    rw [show p + a • v + b • w - (p + cellMidpoint i • v + cellMidpoint j • w) =
        (a - cellMidpoint i) • v + (b - cellMidpoint j) • w by
          rw [sub_smul, sub_smul]
          abel,
      smul_add, smul_smul, smul_smul, hi, hj, sub_smul u (1 - u), sub_smul y (1 - y)]
    abel
  have hle := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  rw [← he, norm_smul, Real.norm_of_nonneg (by positivity)] at hle
  apply (mul_le_mul_iff_right₀ (show 0 < (k : ℝ) by positivity)).mp
  linarith only [hle, hgap]

/-- A grid of cell centers gives a new cover with at most one word per cell. -/
theorem HasWordCover.cubeFace_mesh (h : HasWordCover n s M (cubeFace p v w) d)
    (hk : 0 < k) (hgap : s + 1 ≤ k * (r - s)) :
    HasWordCover n r (k ^ 2) (cubeFace p v w) d := by
  classical
  by_cases hd : d = 0
  · refine ⟨{[]}, by simpa using Nat.one_le_pow 2 k hk, fun x _ ↦ ?_⟩
    exact ⟨[], Finset.mem_singleton_self _, fun z ↦ by simp [globalWord, hd], trivial⟩
  have hbound (x : ℂ) (hx : x ∈ cubeFace p v w) : ‖x‖ ≤ s + 1 := by
    simpa only [max_self, add_comm] using norm_le_of_mem_diskUnion (h.mem_diskUnion hx hd)
  obtain ⟨W, _, hcov⟩ := h
  let c (ij : Fin k × Fin k) := p + cellMidpoint ij.1 • v + cellMidpoint ij.2 • w
  choose A hA hglob hvalid using fun ij ↦
    hcov (c ij) ⟨_, _, cellMidpoint_mem ij.1, cellMidpoint_mem ij.2, rfl⟩
  refine ⟨Finset.univ.image A, Finset.card_image_le.trans ?_, fun x hx ↦ ?_⟩
  · simp [pow_two]
  obtain ⟨i, j, hdist⟩ := exists_close_cell_center hk hgap hbound hx
  refine ⟨A (i, j), Finset.mem_image_of_mem _ (Finset.mem_univ _), hglob (i, j), ?_⟩
  have hval := wordValid_add (v := x - c (i, j)) (hvalid (i, j))
  rw [add_sub_cancel] at hval
  exact hval.mono (by dsimp only [c]; linarith only [hdist])

/-- A row of cell centers along one edge suffices if the radius margin also covers
the short transverse edge. -/
theorem HasWordCover.cubeFace_thin_mesh (h : HasWordCover n s M (cubeFace p v w) d)
    (hk : 0 < k) (hgap : ‖v‖ / (2 * k) + ‖w‖ ≤ r - s) :
    HasWordCover n r k (cubeFace p v w) d := by
  classical
  obtain ⟨W, _, hcov⟩ := h
  let c (i : Fin k) := p + cellMidpoint i • v
  have hc (i : Fin k) : c i ∈ cubeFace p v w :=
    ⟨_, 0, cellMidpoint_mem i, by simp, by simp [c]⟩
  choose A hA hglob hvalid using fun i ↦ hcov (c i) (hc i)
  refine ⟨Finset.univ.image A, Finset.card_image_le.trans (by simp), ?_⟩
  rintro x ⟨a, b, ha, hb, hx⟩
  obtain ⟨i, u, hu, hi⟩ := exists_cell hk ha
  refine ⟨A i, Finset.mem_image_of_mem _ (Finset.mem_univ _), hglob i, ?_⟩
  have h₁ : ‖(a - cellMidpoint i) • v‖ ≤ ‖v‖ / (2 * k) := by
    have hpos : 0 < (2 * k : ℝ) := by positivity
    have habs : |(2 * k : ℝ) * (a - cellMidpoint i)| ≤ 1 := by
      rw [hi]
      exact abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [abs_mul, abs_of_pos hpos] at habs
    rw [norm_smul, Real.norm_eq_abs, le_div_iff₀ hpos, mul_comm _ (2 * k : ℝ), ← mul_assoc]
    exact mul_le_of_le_one_left (norm_nonneg _) habs
  have h₂ : ‖b • w‖ ≤ ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg hb.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hb.2
  have hdist : ‖x - c i‖ ≤ r - s := by
    rw [show x - c i = (a - cellMidpoint i) • v + b • w by
      dsimp only [c]
      rw [hx, sub_smul]
      abel]
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans hgap)
  have hval := wordValid_add (v := x - c i) (hvalid i)
  rw [add_sub_cancel] at hval
  exact hval.mono (by linarith only [hdist])

/-- After increasing the radius, a split cube can be covered by a bounded number of
words on each face, keeping the seed and three displacements unchanged. -/
theorem SplitCube.mesh (h : SplitCube n s M p v w d)
    (hk : 0 < k) (hgap : s + 1 ≤ k * (r - s)) :
    SplitCube n r (k ^ 2) p v w d :=
  ⟨h.face_v.cubeFace_mesh hk hgap, h.face_w.cubeFace_mesh hk hgap, h.face_d.cubeFace_mesh hk hgap,
    h.exists_smul_add_smul, h.nat_smul_ne⟩

/-- A mesh bound on the number of words depends only on the two radii. -/
theorem HasSplitCube.mesh (h : HasSplitCube n s M ε)
    (hk : 0 < k) (hgap : s + 1 ≤ k * (r - s)) :
    HasSplitCube n r (k ^ 2) ε := by
  obtain ⟨p, v, w, d, hwidth, hc⟩ := h
  exact ⟨p, v, w, d, hwidth, hc.mesh hk hgap⟩

/-- Choose an intermediate radius so that the mesh of size `k` works at `r`. -/
theorem hasSplitCube_mesh_of_forall_gt_of_lt_mul_sub
    (h : ∀ s > R, ∃ M, HasSplitCube n s M ε) (hk : 0 < k)
    (hgap : R + 1 < k * (r - R)) : HasSplitCube n r (k ^ 2) ε := by
  let s := (k * r - 1) / (k + 1)
  have hden : 0 < (k : ℝ) + 1 := by positivity
  have hRs : R < s := (lt_div_iff₀ hden).2 (by linarith)
  obtain ⟨M, hc⟩ := h s hRs
  apply hc.mesh hk
  have he : s * (k + 1) = k * r - 1 := div_mul_cancel₀ _ hden.ne'
  linarith only [he]

/-- A common width at all radii above `R` admits an explicit quadratic bound in the
reciprocal of the radius gap, independently of the original word counts. -/
theorem hasSplitCube_mesh_of_forall_gt
    (h : ∀ s > R, ∃ M, HasSplitCube n s M ε) (hr : R < r) :
    HasSplitCube n r ((⌊(R + 1) / (r - R)⌋₊ + 1) ^ 2) ε := by
  refine hasSplitCube_mesh_of_forall_gt_of_lt_mul_sub h (Nat.succ_pos _) ?_
  apply (div_lt_iff₀ (sub_pos.mpr hr)).mp
  simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((R + 1) / (r - R))

end TDCSG.Family

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.SplitCube
import TDCSG.Family.WordCoverLimit
import TDCSG.Family.WideWord

/-!
# Limits of split cubes

Near the critical radius, uniformly wide cubes with bounded covers have displacements
in a finite set. Once those displacements are fixed, the seeds have a limit and each
face retains a cover of the same size.
-/

@[expose] public section

open Metric Set

namespace TDCSG.Family

private theorem HasWordCover.segment_of_cubeFace {n M : ℕ} {r : ℝ} {p v w d : ℂ}
    (h : HasWordCover n r M (cubeFace p v w) d) :
    HasWordCover n r M (segment ℝ p (p + v)) d := by
  obtain ⟨W, hW, hcover⟩ := h
  exact ⟨W, hW, fun x hx ↦ hcover x (segment_subset_cubeFace p v w hx)⟩

private theorem exists_finite_displacements_of_hasSplitCube {n M : ℕ}
    (hn : (infiniteRadii n).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ s > criticalRadius n, ∃ D : Finset ℂ, ∀ {r : ℝ}, r ≤ s → ∀ {p v w d : ℂ},
      ε ≤ ‖v‖ + ‖w‖ → SplitCube n r M p v w d → v ∈ D ∧ w ∈ D ∧ d ∈ D := by
  classical
  obtain ⟨s₁, hs₁, D₁, hD₁⟩ :=
    exists_finite_displacements_of_hasWordCover_segment (M := M) hn (half_pos hε)
  obtain ⟨s₂, hs₂, δ, hδ, hgap⟩ := exists_pos_le_norm_of_wide_translation_word hn
    (div_pos (half_pos hε) (by positivity : 0 < (M : ℝ) + 1))
  obtain ⟨s₃, hs₃, D₃, hD₃⟩ :=
    exists_finite_displacements_of_hasWordCover_segment (M := M) hn hδ
  refine ⟨min s₁ (min s₂ s₃), lt_min hs₁ (lt_min hs₂ hs₃), D₁ ∪ D₃, ?_⟩
  intro r hr p v w d hwidth hc
  obtain ⟨hr₁, hr₂, hr₃⟩ : r ≤ s₁ ∧ r ≤ s₂ ∧ r ≤ s₃ := by
    simpa only [le_min_iff] using hr
  obtain ⟨u, hu, hcover⟩ : ∃ u : ℂ,
      ε / 2 ≤ ‖u‖ ∧ HasWordCover n r M (segment ℝ p (p + u)) d := by
    by_cases hv : ε / 2 ≤ ‖v‖
    · exact ⟨v, hv, hc.face_d.segment_of_cubeFace⟩
    · exact ⟨w, by linarith, (cubeFace_comm p v w ▸ hc.face_d).segment_of_cubeFace⟩
  obtain ⟨A, x, y, hxy, hglob, hx, hy⟩ := exists_valid_wide_word_of_hasWordCover_segment hu hcover
  have hd : δ ≤ ‖d‖ := hgap hr₂ hxy hx hy hc.displacement_ne_zero hglob
  exact ⟨Finset.mem_union_right _ (hD₃ hr₃ hd (cubeFace_comm p w d ▸
    hc.face_v).segment_of_cubeFace),
    Finset.mem_union_right _ (hD₃ hr₃ hd (cubeFace_comm p v d ▸ hc.face_w).segment_of_cubeFace),
    Finset.mem_union_left _ (hD₁ hr₁ hu hcover)⟩

private theorem hasWordCover_cubeFace_move {n M : ℕ} {r r' : ℝ} {p q v w d : ℂ}
    (h : HasWordCover n r M (cubeFace q v w) d) (hr : r + dist p q ≤ r') :
    HasWordCover n r' M (cubeFace p v w) d := by
  have he : (fun z : ℂ ↦ z + (p - q)) '' cubeFace q v w = cubeFace p v w := by
    ext z
    constructor
    · rintro ⟨_, ⟨a, b, ha, hb, rfl⟩, rfl⟩
      exact ⟨a, b, ha, hb, by abel_nf⟩
    · rintro ⟨a, b, ha, hb, rfl⟩
      exact ⟨_, ⟨a, b, ha, hb, rfl⟩, by abel_nf⟩
  simpa only [he] using (h.add (p - q)).mono (by rwa [dist_eq_norm] at hr)

private theorem convex_cubeFace (p v w : ℂ) : Convex ℝ (cubeFace p v w) := by
  let f : ℝ × ℝ →ₗ[ℝ] ℂ :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight v + (LinearMap.snd ℝ ℝ ℝ).smulRight w
  have he : cubeFace p v w = (fun z : ℂ ↦ p + z) '' (f '' (Icc 0 1 ×ˢ Icc 0 1)) := by
    ext z
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      exact ⟨_, ⟨(a, b), ⟨ha, hb⟩, rfl⟩, by simp [f, add_assoc]⟩
    · rintro ⟨_, ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩, rfl⟩
      exact ⟨a, b, ha, hb, by simp [f, add_assoc]⟩
  rw [he]
  exact (((convex_Icc (𝕜 := ℝ) 0 1).prod (convex_Icc 0 1)).linear_image f).translate p

private theorem preperfect_cubeFace_of_ne_zero (p : ℂ) {v w : ℂ} (h : v ≠ 0 ∨ w ≠ 0) :
    Preperfect (cubeFace p v w) := by
  have hnontrivial {v w : ℂ} (hv : v ≠ 0) : (cubeFace p v w).Nontrivial :=
    ⟨p, self_mem_cubeFace p v w, p + v, segment_subset_cubeFace p v w (right_mem_segment _ _ _),
      fun he ↦ hv (by simpa only [left_eq_add] using he)⟩
  apply (convex_cubeFace p v w).isPreconnected.preperfect_of_nontrivial
  rcases h with hv | hw
  · exact hnontrivial hv
  · rw [cubeFace_comm]
    exact hnontrivial hw

/-- Split cubes of uniformly positive width with at most `M` words per face pass to the
critical radius. -/
theorem hasSplitCube_criticalRadius_of_forall_gt {n M : ℕ}
    (hn : (infiniteRadii n).Nonempty) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ r : ℝ, criticalRadius n < r → HasSplitCube n r M ε) :
    HasSplitCube n (criticalRadius n) M ε := by
  classical
  let R := criticalRadius n
  obtain ⟨s, hs, D, hD⟩ := exists_finite_displacements_of_hasSplitCube (M := M) hn hε
  let A (v w d : ℂ) := {x : ℝ × ℂ | x.1 ∈ Ioc R s ∧ ε ≤ ‖v‖ + ‖w‖ ∧
    SplitCube n x.1 M x.2 v w d}
  let C := ⋃ v ∈ (D : Set ℂ), ⋃ w ∈ (D : Set ℂ), ⋃ d ∈ (D : Set ℂ),
    Prod.fst '' closure (A v w d)
  have hdisks : IsCompact (diskUnion s s) :=
    (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  have hcompact (v w d : ℂ) : IsCompact (closure (A v w d)) := by
    have hK : IsCompact (Icc R s ×ˢ diskUnion s s) := isCompact_Icc.prod hdisks
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    rintro ⟨r, p⟩ ⟨hr, _, hc⟩
    exact ⟨⟨hr.1.le, hr.2⟩,
      (hc.face_d.mono hr.2).mem_diskUnion (self_mem_cubeFace p v w) hc.displacement_ne_zero⟩
  have hC : IsClosed C := D.finite_toSet.isClosed_biUnion fun v _ ↦
    D.finite_toSet.isClosed_biUnion fun w _ ↦ D.finite_toSet.isClosed_biUnion fun d _ ↦
      ((hcompact v w d).image continuous_fst).isClosed
  have hsub : Ioc R s ⊆ C := by
    intro r hr
    obtain ⟨p, v, w, d, hwidth, hc⟩ := h r hr.1
    obtain ⟨hv, hw, hd⟩ := hD hr.2 hwidth hc
    exact mem_iUnion₂.2 ⟨v, hv, mem_iUnion₂.2 ⟨w, hw, mem_iUnion₂.2 ⟨d, hd,
      (r, p), subset_closure ⟨hr, hwidth, hc⟩, rfl⟩⟩⟩
  have hR : R ∈ closure (Ioc R s) := by
    rw [closure_Ioc hs.ne]
    exact ⟨le_rfl, hs.le⟩
  obtain ⟨v, _, hvC⟩ := mem_iUnion₂.1 (closure_minimal hsub hC hR)
  obtain ⟨w, _, hwC⟩ := mem_iUnion₂.1 hvC
  obtain ⟨d, _, ⟨⟨r, p⟩, hp, rfl⟩⟩ := mem_iUnion₂.1 hwC
  obtain ⟨_, ⟨_, hwidth, hc⟩, _⟩ := Metric.mem_closure_iff.1 hp 1 one_pos
  have hside : v ≠ 0 ∨ w ≠ 0 := by
    by_contra! hzero
    exact hε.not_ge (by simpa only [hzero.1, hzero.2, norm_zero, add_zero] using hwidth)
  have hnear (t : ℝ) (ht : R < t) :
      HasWordCover n t M (cubeFace p w d) v ∧ HasWordCover n t M (cubeFace p v d) w ∧
        HasWordCover n t M (cubeFace p v w) d := by
    obtain ⟨⟨t', q⟩, ⟨_, _, hc'⟩, hdist⟩ :=
      Metric.mem_closure_iff.1 hp ((t - R) / 2) (by linarith)
    rw [Prod.dist_eq, max_lt_iff] at hdist
    have hshift : t' + dist p q ≤ t := by
      have ht' : t' - R < (t - R) / 2 := calc
        t' - R ≤ dist R t' := by rw [dist_comm, Real.dist_eq]; exact le_abs_self _
        _ < (t - R) / 2 := hdist.1
      linarith [hdist.2]
    exact ⟨hasWordCover_cubeFace_move hc'.face_v hshift,
      hasWordCover_cubeFace_move hc'.face_w hshift,
      hasWordCover_cubeFace_move hc'.face_d hshift⟩
  exact ⟨p, v, w, d, hwidth,
    hasWordCover_criticalRadius_of_forall_gt hn
      (preperfect_cubeFace_of_ne_zero p (Or.inr hc.displacement_ne_zero))
      (fun t ht ↦ (hnear t ht).1),
    hasWordCover_criticalRadius_of_forall_gt hn
      (preperfect_cubeFace_of_ne_zero p (Or.inr hc.displacement_ne_zero))
      (fun t ht ↦ (hnear t ht).2.1),
    hasWordCover_criticalRadius_of_forall_gt hn (preperfect_cubeFace_of_ne_zero p hside)
      (fun t ht ↦ (hnear t ht).2.2),
    hc.exists_smul_add_smul, hc.nat_smul_ne⟩

end TDCSG.Family

end

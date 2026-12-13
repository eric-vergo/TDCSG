/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.WordCube
import TDCSG.Family.WideWord

/-!
# Limits of translation word cubes

A family of translation word cubes with two side displacements of uniformly positive total
norm reduces near the critical radius to a single finite library. The seed can then pass to
the limit while keeping the words and their displacement vectors fixed.
-/

@[expose] public section

open Metric Set

namespace TDCSG.Family

private theorem wordFace_of_replacement {n : ℕ} {r : ℝ} {p u v w : ℂ} {A A' : List Letter}
    (h : WordFace n r p u v w A) (hglob : ∀ z, globalWord n A' z = globalWord n A z)
    (hvalid : ∀ {a : ℝ} {z : ℂ}, WordValid n a A z z → WordValid n a A' z z) :
    WordFace n r p u v w A' :=
  ⟨fun z ↦ (hglob z).trans (h.translate z), hvalid h.base, hvalid h.first,
    hvalid h.second, hvalid h.both⟩

private theorem wordCube_displacement_ne_zero {n : ℕ} {r : ℝ} {p v w d : ℂ}
    {A B D : List Letter} (h : WordCube n r p v w d A B D) : d ≠ 0 := by
  intro hd
  exact h.nat_smul_ne 1 one_pos 0 0 (by simp [hd])

private theorem dist_self_add (p z : ℂ) : dist p (p + z) = ‖z‖ := by
  rw [dist_comm, dist_eq_norm, add_sub_cancel_left]

private theorem exists_finite_words_for_wordCubes {n : ℕ} (hn : (infiniteRadii n).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s > criticalRadius n, ∃ W : Finset (List Letter), ∀ {r : ℝ}, r ≤ s →
      ∀ {p v w d : ℂ} {A B D : List Letter}, ε ≤ ‖v‖ + ‖w‖ →
        WordCube n r p v w d A B D →
        ∃ A' ∈ W, ∃ B' ∈ W, ∃ D' ∈ W, WordCube n r p v w d A' B' D' := by
  classical
  obtain ⟨s₁, hs₁, W₁, hW₁⟩ := exists_finite_words_of_dist_le_of_criticalRadius hn (half_pos hε)
  obtain ⟨s₂, hs₂, δ, hδ, hgap⟩ := exists_pos_le_norm_of_wide_translation_word hn (half_pos hε)
  obtain ⟨s₃, hs₃, W₃, hW₃⟩ := exists_finite_words_of_dist_le_of_criticalRadius hn hδ
  refine ⟨min s₁ (min s₂ s₃), lt_min hs₁ (lt_min hs₂ hs₃), W₁ ∪ W₃, ?_⟩
  intro r hr p v w d A B D hwidth hc
  obtain ⟨hr₁, hr₂, hr₃⟩ : r ≤ s₁ ∧ r ≤ s₂ ∧ r ≤ s₃ := by
    simpa only [le_min_iff] using hr
  have hsep : ε / 2 ≤ ‖v‖ ∨ ε / 2 ≤ ‖w‖ := by
    by_contra! hsmall
    linarith [hsmall.1, hsmall.2]
  obtain ⟨q, hq, hqvalid⟩ : ∃ q : ℂ, ε / 2 ≤ dist p q ∧ WordValid n r D q q := by
    rcases hsep with hv | hw
    · exact ⟨p + v, by rwa [dist_self_add], hc.face_d.first⟩
    · exact ⟨p + w, by rwa [dist_self_add], hc.face_d.second⟩
  have hd : δ ≤ dist p (p + d) := by
    rw [dist_self_add]
    exact hgap hr₂ hq hc.face_d.base hqvalid (wordCube_displacement_ne_zero hc) hc.face_d.translate
  obtain ⟨D', hD', hDglob, hDvalid⟩ := hW₁ hr₁ hq hc.face_d.base hqvalid
  obtain ⟨A', hA', hAglob, hAvalid⟩ := hW₃ hr₃ hd hc.face_v.base hc.face_v.second
  obtain ⟨B', hB', hBglob, hBvalid⟩ := hW₃ hr₃ hd hc.face_w.base hc.face_w.second
  exact ⟨A', Finset.mem_union_right _ hA', B', Finset.mem_union_right _ hB',
    D', Finset.mem_union_left _ hD', wordFace_of_replacement hc.face_v hAglob (fun h ↦ hAvalid h),
    wordFace_of_replacement hc.face_w hBglob (fun h ↦ hBvalid h),
    wordFace_of_replacement hc.face_d hDglob (fun h ↦ hDvalid h),
    hc.exists_smul_add_smul, hc.nat_smul_ne⟩

private theorem isClosed_wordValid (n : ℕ) (A : List Letter) :
    IsClosed {x : ℝ × ℂ | WordValid n x.1 A x.2 x.2} := by
  induction A with
  | nil => exact isClosed_univ
  | cons l A ih =>
    let f (x : ℝ × ℂ) := (x.1, l.glob n x.2)
    have hf : Continuous f := by
      unfold f Letter.glob
      fun_prop
    have hball : IsClosed {x : ℝ × ℂ | dist x.2 l.center ≤ x.1} :=
      isClosed_le (continuous_snd.dist continuous_const) continuous_fst
    convert hball.inter (ih.preimage hf) using 1
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, f, WordValid, mem_closedBall]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h.1, h.2⟩⟩

private theorem isClosed_wordFace (n : ℕ) (u v w : ℂ) (A : List Letter) :
    IsClosed {x : ℝ × ℂ | WordFace n x.1 x.2 u v w A} := by
  have h (z : ℂ) : IsClosed {x : ℝ × ℂ | WordValid n x.1 A (x.2 + z) (x.2 + z)} :=
    (isClosed_wordValid n A).preimage (continuous_fst.prodMk (continuous_snd.add continuous_const))
  convert (isClosed_const (p := ∀ z, globalWord n A z = z + u)).inter
    ((isClosed_wordValid n A).inter ((h v).inter ((h w).inter (h (v + w))))) using 1
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, ← add_assoc]
  exact ⟨fun h ↦ ⟨h.translate, h.base, h.first, h.second, h.both⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

private theorem isClosed_wordCube (n : ℕ) (v w d : ℂ) (A B D : List Letter) :
    IsClosed {x : ℝ × ℂ | WordCube n x.1 x.2 v w d A B D} := by
  have hconst : IsClosed {x : ℝ × ℂ |
      (∃ a b : ℝ, a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 ∧ d = a • v + b • w) ∧
        ∀ k : ℕ, 0 < k → ∀ i j : ℤ, k • d ≠ i • v + j • w} := isClosed_const
  convert (isClosed_wordFace n v w d A).inter ((isClosed_wordFace n w v d B).inter
    ((isClosed_wordFace n d v w D).inter hconst)) using 1
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨h.face_v, h.face_w, h.face_d, h.exists_smul_add_smul, h.nat_smul_ne⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

private theorem isClosed_radii_wordCube (n : ℕ) (s ε : ℝ) (A B D : List Letter) :
    IsClosed {r : ℝ | r ≤ s ∧ ∃ p : ℂ,
      ε ≤ ‖globalWord n A 0‖ + ‖globalWord n B 0‖ ∧
        WordCube n r p (globalWord n A 0) (globalWord n B 0) (globalWord n D 0) A B D} := by
  let v := globalWord n A 0
  let w := globalWord n B 0
  let d := globalWord n D 0
  let T := {x : ℝ × ℂ | ε ≤ ‖v‖ + ‖w‖ ∧ WordCube n x.1 x.2 v w d A B D}
  let K := (Icc 0 s ×ˢ diskUnion s s) ∩ T
  have hT : IsClosed T := isClosed_const.inter (isClosed_wordCube n v w d A B D)
  have hdisks : IsCompact (diskUnion s s) :=
    (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  have hK : IsCompact K := (isCompact_Icc.prod hdisks).inter_right hT
  have hbound {r : ℝ} {p : ℂ} (hr : r ≤ s) (hc : WordCube n r p v w d A B D) :
      (r, p) ∈ Icc 0 s ×ˢ diskUnion s s := by
    cases D with
    | nil => exact (wordCube_displacement_ne_zero hc rfl).elim
    | cons l D =>
      have hp : p ∈ closedBall l.center r := hc.face_d.base.1
      have hm : p ∈ closedBall l.center s := closedBall_subset_closedBall hr hp
      refine ⟨⟨dist_nonneg.trans hp, hr⟩, ?_⟩
      cases l
      exacts [.inl hm, .inl hm, .inr hm, .inr hm]
  convert (hK.image continuous_fst).isClosed using 1
  ext r
  constructor
  · rintro ⟨hr, p, hp, hc⟩
    exact ⟨(r, p), ⟨hbound hr hc, hp, hc⟩, rfl⟩
  · rintro ⟨⟨r, p⟩, ⟨hbound, hp, hc⟩, rfl⟩
    exact ⟨hbound.1.2, p, hp, hc⟩

/-- Cubes of uniformly positive width that exist above the critical radius yield a cube
of the same width at the critical radius. -/
theorem hasWordCube_criticalRadius_of_forall_gt {n : ℕ} (hn : (infiniteRadii n).Nonempty)
    {ε : ℝ} (hε : 0 < ε) (h : ∀ r : ℝ, criticalRadius n < r → HasWordCube n r ε) :
    HasWordCube n (criticalRadius n) ε := by
  classical
  obtain ⟨s, hs, W, hW⟩ := exists_finite_words_for_wordCubes hn hε
  let C (A B D : List Letter) := {r : ℝ | r ≤ s ∧ ∃ p : ℂ,
    ε ≤ ‖globalWord n A 0‖ + ‖globalWord n B 0‖ ∧
      WordCube n r p (globalWord n A 0) (globalWord n B 0) (globalWord n D 0) A B D}
  let S := ⋃ A ∈ (W : Set (List Letter)), ⋃ B ∈ (W : Set (List Letter)),
    ⋃ D ∈ (W : Set (List Letter)), C A B D
  have hS : IsClosed S := W.finite_toSet.isClosed_biUnion fun A _ ↦
    W.finite_toSet.isClosed_biUnion fun B _ ↦
    W.finite_toSet.isClosed_biUnion fun D _ ↦ isClosed_radii_wordCube n s ε A B D
  have hsub : Ioc (criticalRadius n) s ⊆ S := by
    intro r hr
    obtain ⟨p, v, w, d, A, B, D, hwidth, hc⟩ := h r hr.1
    obtain ⟨A', hA', B', hB', D', hD', hc'⟩ := hW hr.2 hwidth hc
    have hv : globalWord n A' 0 = v := by simpa only [zero_add] using hc'.face_v.translate 0
    have hw : globalWord n B' 0 = w := by simpa only [zero_add] using hc'.face_w.translate 0
    have hd : globalWord n D' 0 = d := by simpa only [zero_add] using hc'.face_d.translate 0
    refine mem_iUnion₂.2 ⟨A', hA', mem_iUnion₂.2 ⟨B', hB', mem_iUnion₂.2 ⟨D', hD', ?_⟩⟩⟩
    exact ⟨hr.2, p, by simpa only [hv, hw] using hwidth, by simpa only [hv, hw, hd] using hc'⟩
  have hR : criticalRadius n ∈ closure (Ioc (criticalRadius n) s) := by
    rw [closure_Ioc hs.ne]
    exact ⟨le_rfl, hs.le⟩
  obtain ⟨A, _, hA⟩ := mem_iUnion₂.1 (closure_minimal hsub hS hR)
  obtain ⟨B, _, hB⟩ := mem_iUnion₂.1 hA
  obtain ⟨D, _, hD⟩ := mem_iUnion₂.1 hB
  obtain ⟨_, p, hp, hc⟩ := hD
  exact ⟨p, _, _, _, A, B, D, hp, hc⟩

end TDCSG.Family

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.WordCover
import TDCSG.Family.WideWord
import TDCSG.Family.WordCoverLimit

/-!
# Limits of split chords

A uniform bound on the number of words and a positive lower bound on the total length
of the two displacements allow split chords to pass to the critical radius.
-/

@[expose] public section

open Metric Set

namespace TDCSG.Family

private theorem exists_finite_displacements_of_hasSplitChord {n M : ℕ}
    (hn : (infiniteRadii n).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ s > criticalRadius n, ∃ D : Finset ℂ, ∀ {r : ℝ}, r ≤ s →
      ∀ {p u v : ℂ}, u ≠ 0 → v ≠ 0 → ε ≤ ‖u‖ + ‖v‖ →
        HasWordCover n r M (segment ℝ p (p + v)) u →
        HasWordCover n r M (segment ℝ p (p + u)) v → u ∈ D ∧ v ∈ D := by
  classical
  obtain ⟨s₁, hs₁, D₁, hD₁⟩ :=
    exists_finite_displacements_of_hasWordCover_segment (M := M) hn (half_pos hε)
  obtain ⟨s₂, hs₂, δ, hδ, hgap⟩ := exists_pos_le_norm_of_wide_translation_word hn
    (div_pos (half_pos hε) (by positivity : 0 < (M : ℝ) + 1))
  obtain ⟨s₃, hs₃, D₃, hD₃⟩ :=
    exists_finite_displacements_of_hasWordCover_segment (M := M) hn hδ
  refine ⟨min s₁ (min s₂ s₃), lt_min hs₁ (lt_min hs₂ hs₃), D₁ ∪ D₃, ?_⟩
  intro r hr p u v hu hv hwidth hU hV
  obtain ⟨hr₁, hr₂, hr₃⟩ : r ≤ s₁ ∧ r ≤ s₂ ∧ r ≤ s₃ := by
    simpa only [le_min_iff] using hr
  have hwide : ε / 2 ≤ ‖v‖ ∨ ε / 2 ≤ ‖u‖ := by
    by_contra! h
    linarith [h.1, h.2]
  have hpair {a b : ℂ} (ha : a ≠ 0) (hb : ε / 2 ≤ ‖b‖)
      (hA : HasWordCover n r M (segment ℝ p (p + b)) a)
      (hB : HasWordCover n r M (segment ℝ p (p + a)) b) :
      a ∈ D₁ ∪ D₃ ∧ b ∈ D₁ ∪ D₃ := by
    obtain ⟨w, x, y, hxy, hglob, hx, hy⟩ := exists_valid_wide_word_of_hasWordCover_segment hb hA
    have ha' : δ ≤ ‖a‖ := hgap hr₂ hxy hx hy ha hglob
    exact ⟨Finset.mem_union_left _ (hD₁ hr₁ hb hA), Finset.mem_union_right _ (hD₃ hr₃ ha' hB)⟩
  rcases hwide with hlarge | hlarge
  · exact hpair hu hlarge hU hV
  · exact (hpair hv hlarge hV hU).symm

private theorem hasWordCover_segment_move {n M : ℕ} {r r' : ℝ} {p q v d : ℂ}
    (h : HasWordCover n r M (segment ℝ q (q + v)) d) (hr : r + dist p q ≤ r') :
    HasWordCover n r' M (segment ℝ p (p + v)) d := by
  have he : (fun z : ℂ ↦ z + (p - q)) '' segment ℝ q (q + v) = segment ℝ p (p + v) := by
    simpa only [add_comm _ (p - q), ← add_assoc, sub_add_cancel] using
      segment_translate_image ℝ (p - q) q (q + v)
  simpa only [he] using (h.add (p - q)).mono (by rwa [dist_eq_norm] at hr)

private theorem preperfect_segment_of_ne_zero (p : ℂ) {v : ℂ} (hv : v ≠ 0) :
    Preperfect (segment ℝ p (p + v)) :=
  (convex_segment (𝕜 := ℝ) p (p + v)).isPreconnected.preperfect_of_nontrivial
    ⟨p, left_mem_segment ℝ p (p + v), p + v, right_mem_segment ℝ p (p + v),
      fun h ↦ hv (by simpa only [left_eq_add] using h)⟩

/-- Split chords of uniformly positive total displacement covered by at most `M`
words in each direction pass to the critical radius. -/
theorem hasSplitChord_criticalRadius_of_forall_gt {n M : ℕ}
    (hn : (infiniteRadii n).Nonempty) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ r : ℝ, criticalRadius n < r → HasSplitChord n r M ε) :
    HasSplitChord n (criticalRadius n) M ε := by
  classical
  let R := criticalRadius n
  obtain ⟨s, hs, D, hD⟩ := exists_finite_displacements_of_hasSplitChord (M := M) hn hε
  let A (u v : ℂ) := {x : ℝ × ℂ | x.1 ∈ Ioc R s ∧ u ≠ 0 ∧
    (∃ a : ℝ, 0 < a ∧ Irrational a ∧ v = a • u) ∧ ε ≤ ‖u‖ + ‖v‖ ∧
    HasWordCover n x.1 M (segment ℝ x.2 (x.2 + v)) u ∧
    HasWordCover n x.1 M (segment ℝ x.2 (x.2 + u)) v}
  let C := ⋃ u ∈ (D : Set ℂ), ⋃ v ∈ (D : Set ℂ), Prod.fst '' closure (A u v)
  have hdisks : IsCompact (diskUnion s s) :=
    (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  have hcompact (u v : ℂ) : IsCompact (closure (A u v)) := by
    have hK : IsCompact (Icc R s ×ˢ diskUnion s s) := isCompact_Icc.prod hdisks
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    rintro ⟨r, p⟩ ⟨hr, hu, _, _, hU, _⟩
    refine ⟨⟨hr.1.le, hr.2⟩, ?_⟩
    exact (hU.mono hr.2).mem_diskUnion (left_mem_segment ℝ p (p + v)) hu
  have hC : IsClosed C := D.finite_toSet.isClosed_biUnion fun u _ ↦
    D.finite_toSet.isClosed_biUnion fun v _ ↦ ((hcompact u v).image continuous_fst).isClosed
  have hsub : Ioc R s ⊆ C := by
    intro r hr
    obtain ⟨p, u, v, hu, hratio, hwidth, hU, hV⟩ := h r hr.1
    have hv : v ≠ 0 := by
      obtain ⟨a, ha, _, rfl⟩ := hratio
      exact smul_ne_zero ha.ne' hu
    obtain ⟨huD, hvD⟩ := hD hr.2 hu hv hwidth hU hV
    exact mem_iUnion₂.2 ⟨u, huD, mem_iUnion₂.2 ⟨v, hvD,
      (r, p), subset_closure ⟨hr, hu, hratio, hwidth, hU, hV⟩, rfl⟩⟩
  have hR : R ∈ closure (Ioc R s) := by
    rw [closure_Ioc hs.ne]
    exact ⟨le_rfl, hs.le⟩
  obtain ⟨u, _, huC⟩ := mem_iUnion₂.1 (closure_minimal hsub hC hR)
  obtain ⟨v, _, ⟨⟨r, p⟩, hp, rfl⟩⟩ := mem_iUnion₂.1 huC
  obtain ⟨_, ⟨_, hu, hratio, hwidth, _, _⟩, _⟩ := Metric.mem_closure_iff.1 hp 1 one_pos
  have hv : v ≠ 0 := by
    obtain ⟨a, ha, _, rfl⟩ := hratio
    exact smul_ne_zero ha.ne' hu
  have hnear (t : ℝ) (ht : R < t) :
      HasWordCover n t M (segment ℝ p (p + v)) u ∧
      HasWordCover n t M (segment ℝ p (p + u)) v := by
    obtain ⟨⟨t', q⟩, ⟨_, _, _, _, hU, hV⟩, hdist⟩ :=
      Metric.mem_closure_iff.1 hp ((t - R) / 2) (by linarith)
    rw [Prod.dist_eq, max_lt_iff] at hdist
    have hshift : t' + dist p q ≤ t := by
      have ht' : t' - R < (t - R) / 2 := calc
        t' - R ≤ dist R t' := by rw [dist_comm, Real.dist_eq]; exact le_abs_self _
        _ < (t - R) / 2 := hdist.1
      linarith [hdist.2]
    exact ⟨hasWordCover_segment_move hU hshift, hasWordCover_segment_move hV hshift⟩
  exact ⟨p, u, v, hu, hratio, hwidth,
    hasWordCover_criticalRadius_of_forall_gt hn (preperfect_segment_of_ne_zero p hv)
      (fun t ht ↦ (hnear t ht).1),
    hasWordCover_criticalRadius_of_forall_gt hn (preperfect_segment_of_ne_zero p hu)
      (fun t ht ↦ (hnear t ht).2)⟩

end TDCSG.Family

end

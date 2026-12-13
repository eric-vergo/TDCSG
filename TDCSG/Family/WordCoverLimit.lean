/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Topology.Perfect
public import TDCSG.Family.WordCover
import TDCSG.Family.WideWord

/-!
# Limits of bounded translation word covers

On a preperfect set, covers with a uniform bound on the number of words persist at the
critical radius. The finite word library for separated seeds supplies one word at a time.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace TDCSG.Family

/-- A covered point for a nonzero translation belongs to one of the two disks. -/
theorem HasWordCover.mem_diskUnion {n M : ℕ} {r : ℝ} {S : Set ℂ} {p d : ℂ}
    (h : HasWordCover n r M S d) (hp : p ∈ S) (hd : d ≠ 0) : p ∈ diskUnion r r := by
  obtain ⟨_, _, hcover⟩ := h
  obtain ⟨w, _, hglob, hw⟩ := hcover p hp
  cases w with
  | nil => exact (hd (by simpa only [globalWord, zero_add] using (hglob 0).symm)).elim
  | cons l w =>
    have hm : p ∈ closedBall l.center r := hw.1
    cases l
    exacts [.inl hm, .inl hm, .inr hm, .inr hm]

/-- A cover of a nonempty set needs at least one word. -/
theorem HasWordCover.card_pos {n M : ℕ} {r : ℝ} {S : Set ℂ} {d : ℂ}
    (h : HasWordCover n r M S d) (hS : S.Nonempty) : 0 < M := by
  obtain ⟨x, hx⟩ := hS
  obtain ⟨W, hW, hcover⟩ := h
  obtain ⟨w, hw, -⟩ := hcover x hx
  exact (Finset.card_pos.mpr ⟨w, hw⟩).trans_le hW

/-- Among the `M + 1` equally spaced points including both endpoints, one word of the
cover works at two points at least one step apart. -/
theorem HasWordCover.exists_valid_word_dist_ge_div {n M : ℕ} {r : ℝ} {p v d : ℂ}
    (h : HasWordCover n r M (segment ℝ p (p + v)) d) :
    ∃ (w : List Letter) (x y : ℂ), x ∈ segment ℝ p (p + v) ∧ y ∈ segment ℝ p (p + v) ∧
      ‖v‖ / M ≤ dist x y ∧ (∀ z, globalWord n w z = z + d) ∧
      WordValid n r w x x ∧ WordValid n r w y y := by
  have hden : 0 < (M : ℝ) := Nat.cast_pos.mpr (h.card_pos ⟨p, left_mem_segment ℝ _ _⟩)
  classical
  obtain ⟨W, hW, hcover⟩ := h
  let x (i : Fin (M + 1)) := p + ((i.val : ℝ) / (M : ℝ)) • v
  have hx (i : Fin (M + 1)) : x i ∈ segment ℝ p (p + v) := by
    rw [segment_eq_image' ℝ p (p + v)]
    refine ⟨(i.val : ℝ) / (M : ℝ), ⟨by positivity, ?_⟩, ?_⟩
    · apply (div_le_one hden).2
      exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    · simp only [add_sub_cancel_left, x]
  choose w hw hglob hvalid using fun i ↦ hcover (x i) (hx i)
  obtain ⟨i, _, j, _, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (Finset.univ : Finset (Fin (M + 1)))) (t := W)
    (by simpa only [Finset.card_univ, Fintype.card_fin, Nat.lt_succ_iff] using hW)
    (f := w) (fun i _ ↦ hw i)
  have hsep {i j : Fin (M + 1)} (hij : i < j) :
      ‖v‖ / (M : ℝ) ≤ dist (x i) (x j) := by
    have hstep : (1 : ℝ) ≤ (j.val : ℝ) - (i.val : ℝ) := by
      apply le_sub_iff_add_le.2
      rw [add_comm (1 : ℝ)]
      exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have hsub : 0 ≤ (j.val : ℝ) - (i.val : ℝ) := zero_le_one.trans hstep
    rw [dist_comm]
    simp only [dist_eq_norm, x, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, ← sub_div,
      Real.norm_of_nonneg (div_nonneg hsub hden.le)]
    calc
      ‖v‖ / (M : ℝ) = (1 / (M : ℝ)) * ‖v‖ := by ring
      _ ≤ ((j.val : ℝ) - (i.val : ℝ)) / (M : ℝ) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hstep hden.le) (norm_nonneg _)
  have hdist : ‖v‖ / (M : ℝ) ≤ dist (x i) (x j) := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hsep hlt
    · rw [dist_comm]
      exact hsep hgt
  exact ⟨w i, x i, x j, hx i, hx j, hdist,
    hglob i, hvalid i, he.symm ▸ hvalid j⟩

/-- Some word of a bounded cover of a segment is valid at two seeds separated by a
uniform fraction of the segment's length. -/
theorem exists_valid_wide_word_of_hasWordCover_segment {n M : ℕ} {r η : ℝ}
    {p v d : ℂ} (hη : η ≤ ‖v‖) (h : HasWordCover n r M (segment ℝ p (p + v)) d) :
    ∃ (w : List Letter) (x y : ℂ), η / ((M : ℝ) + 1) ≤ dist x y ∧
      (∀ z, globalWord n w z = z + d) ∧ WordValid n r w x x ∧ WordValid n r w y y := by
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (h.card_pos ⟨p, left_mem_segment ℝ _ _⟩)
  obtain ⟨w, x, y, -, -, hxy, hw⟩ := h.exists_valid_word_dist_ge_div
  refine ⟨w, x, y, ?_, hw⟩
  exact (div_le_div_of_nonneg_right hη (by positivity)).trans
    ((div_le_div_of_nonneg_left (norm_nonneg _) hM (le_add_of_nonneg_right zero_le_one)).trans hxy)

/-- Near the critical radius, the displacements of bounded word covers of segments of
uniformly positive length belong to a finite set. -/
theorem exists_finite_displacements_of_hasWordCover_segment {n M : ℕ}
    (hn : (infiniteRadii n).Nonempty) {η : ℝ} (hη : 0 < η) :
    ∃ s > criticalRadius n, ∃ D : Finset ℂ, ∀ {r : ℝ}, r ≤ s → ∀ {p v d : ℂ}, η ≤ ‖v‖ →
      HasWordCover n r M (segment ℝ p (p + v)) d → d ∈ D := by
  classical
  obtain ⟨s, hs, W, hW⟩ := exists_finite_words_of_dist_le_of_criticalRadius hn
    (div_pos hη (by positivity : 0 < (M : ℝ) + 1))
  refine ⟨s, hs, W.image (fun w ↦ globalWord n w 0), fun {r} hr {p v d} hv h ↦ ?_⟩
  obtain ⟨w, x, y, hxy, hglob, hx, hy⟩ := exists_valid_wide_word_of_hasWordCover_segment hv h
  obtain ⟨w', hw', he, _⟩ := hW hr hxy hx hy
  exact Finset.mem_image.2 ⟨w', hw', by rw [he, hglob, zero_add]⟩

private def wordCovered (n : ℕ) (d : ℂ) (W : Finset (List Letter)) (r : ℝ) (x : ℂ) : Prop :=
  ∃ w ∈ W, (∀ z, globalWord n w z = z + d) ∧ WordValid n r w x x

private theorem wordCovered_mono {n : ℕ} {d : ℂ} {W : Finset (List Letter)} {r s : ℝ}
    {x : ℂ} (h : wordCovered n d W r x) (hrs : r ≤ s) : wordCovered n d W s x := by
  obtain ⟨w, hw, ht, hv⟩ := h
  exact ⟨w, hw, ht, hv.mono hrs⟩

private theorem isClosed_wordValid (n : ℕ) (w : List Letter) :
    IsClosed {x : ℝ × ℂ | WordValid n x.1 w x.2 x.2} := by
  induction w with
  | nil => exact isClosed_univ
  | cons l w ih =>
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

private theorem isClosed_wordCovered (n : ℕ) (d : ℂ) (W : Finset (List Letter)) :
    IsClosed {x : ℝ × ℂ | wordCovered n d W x.1 x.2} := by
  let C (w : List Letter) := {x : ℝ × ℂ | (∀ z, globalWord n w z = z + d) ∧
    WordValid n x.1 w x.2 x.2}
  have hC : IsClosed (⋃ w ∈ (W : Set (List Letter)), C w) :=
    W.finite_toSet.isClosed_biUnion fun w _ ↦ isClosed_const.inter (isClosed_wordValid n w)
  convert hC using 1
  ext x
  delta wordCovered
  simp [C, and_left_comm]

private theorem exists_uncovered_seeds {n : ℕ} {d : ℂ} {F : Finset (List Letter)}
    {R : ℝ} {S : Set ℂ} (hS : Preperfect S) {x : ℂ} (hx : x ∈ S)
    (hmiss : ¬ wordCovered n d F R x) (k : ℕ) :
    ∃ T : Finset ℂ, (T : Set ℂ) ⊆ S ∧ T.card = k ∧
      ∀ᶠ r in 𝓝[>] R, ∀ y ∈ T, ¬ wordCovered n d F r y := by
  let U := {q : ℝ × ℂ | wordCovered n d F q.1 q.2}ᶜ
  have hU : U ∈ 𝓝 (R, x) := (isClosed_wordCovered n d F).isOpen_compl.mem_nhds hmiss
  obtain ⟨A, B, hAopen, hRA, hBopen, hxB, hAB⟩ := mem_nhds_prod_iff'.1 hU
  have hBS := hS.open_inter hBopen
  have hxBS : x ∈ B ∩ S := ⟨hxB, hx⟩
  have hinf : (B ∩ S).Infinite := by
    intro hfinite
    let V := ((B ∩ S) \ {x})ᶜ
    have hV : V ∈ 𝓝 x := (hfinite.sdiff.isClosed).isOpen_compl.mem_nhds (by simp)
    obtain ⟨y, hy, hne⟩ := preperfect_iff_nhds.1 hBS x hxBS V hV
    exact hy.1 ⟨hy.2, hne⟩
  obtain ⟨T, hT, hcard⟩ := hinf.exists_subset_card_eq k
  refine ⟨T, hT.trans inter_subset_right, hcard, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (t := Ioi R) (hAopen.mem_nhds hRA)] with r hr y hy
  exact hAB (show (r, y) ∈ A ×ˢ B from ⟨hr, (hT hy).1⟩)

private theorem exists_pos_le_dist_of_finset (T : Finset ℂ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ε ≤ dist x y := by
  classical
  let D := insert 1 (((T ×ˢ T).filter fun p ↦ p.1 ≠ p.2).image fun p ↦ dist p.1 p.2)
  have hD : D.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨D.min' hD, ?_, fun x hx y hy hxy ↦ ?_⟩
  · rcases Finset.mem_insert.1 (D.min'_mem hD) with he | hm
    · exact he.symm ▸ zero_lt_one
    · obtain ⟨⟨x, y⟩, hxy, he⟩ := Finset.mem_image.1 hm
      exact he ▸ dist_pos.2 (Finset.mem_filter.1 hxy).2
  · apply Finset.min'_le
    exact Finset.mem_insert_of_mem (Finset.mem_image.2
      ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, hxy⟩, rfl⟩)

/-- A preperfect set with uniformly bounded word covers at every radius above the critical
radius has a word cover of the same size at the critical radius. -/
theorem hasWordCover_criticalRadius_of_forall_gt {n M : ℕ} (hn : (infiniteRadii n).Nonempty)
    {S : Set ℂ} {d : ℂ} (hS : Preperfect S)
    (h : ∀ r : ℝ, criticalRadius n < r → HasWordCover n r M S d) :
    HasWordCover n (criticalRadius n) M S d := by
  classical
  let R := criticalRadius n
  let Extends (F : Finset (List Letter)) (m : ℕ) (r : ℝ) :=
    ∃ W : Finset (List Letter), W.card ≤ m ∧ ∀ x ∈ S, wordCovered n d (F ∪ W) r x
  have hgt : ∀ᶠ r in 𝓝[>] R, R < r := self_mem_nhdsWithin
  have hle {s : ℝ} (hs : R < s) : ∀ᶠ r in 𝓝[>] R, r ≤ s := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (t := Ioi R) (Iio_mem_nhds hs)] with r hr
    exact hr.le
  suffices ∀ m F, (∀ᶠ r in 𝓝[>] R, Extends F m r) → HasWordCover n R (F.card + m) S d by
    simpa only [Finset.card_empty, zero_add] using this M ∅ (hgt.mono fun r hr ↦ by
      dsimp only [Extends]
      delta wordCovered
      simpa only [Finset.empty_union, HasWordCover] using h r hr)
  intro m
  induction m with
  | zero =>
    intro F hF
    refine ⟨F, by simp, fun x hx ↦ ?_⟩
    have ht : Tendsto (fun r : ℝ ↦ (r, x)) (𝓝[>] R) (𝓝 (R, x)) :=
      (continuous_id.prodMk continuous_const).continuousWithinAt
    apply (isClosed_wordCovered n d F).mem_of_tendsto ht
    filter_upwards [hF] with r hr
    obtain ⟨W, hW, hcover⟩ := hr
    have hWempty : W = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hW)
    simpa only [hWempty, Finset.union_empty] using hcover x hx
  | succ m ih =>
    intro F hF
    by_cases hcover : ∀ x ∈ S, wordCovered n d F R x
    · exact ⟨F, Nat.le_add_right _ _, hcover⟩
    push Not at hcover
    obtain ⟨x, hx, hmiss⟩ := hcover
    obtain ⟨T, hTS, hTcard, hT⟩ := exists_uncovered_seeds hS hx hmiss (m + 2)
    obtain ⟨ε, hε, hsep⟩ := exists_pos_le_dist_of_finset T
    obtain ⟨s, hs, L, hL⟩ := exists_finite_words_of_dist_le_of_criticalRadius hn hε
    have he : ∀ᶠ r in 𝓝[>] R, ∃ v ∈ L, Extends (insert v F) m r := by
      filter_upwards [hF, hT, hle hs] with r hr havoid hrs
      obtain ⟨W, hW, hCW⟩ := hr
      have hTcover (y : {y // y ∈ T}) : wordCovered n d W r y := by
        obtain ⟨w, hw, ht, hv⟩ := hCW y (hTS y.property)
        rcases Finset.mem_union.1 hw with hw | hw
        · exact (havoid y y.property ⟨w, hw, ht, hv⟩).elim
        · exact ⟨w, hw, ht, hv⟩
      delta wordCovered at hTcover
      choose f hf hft hfv using hTcover
      have hcard : W.card < T.attach.card := by
        rw [Finset.card_attach, hTcard]
        omega
      obtain ⟨p, _, q, _, hpq, heq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := f) (fun y _ ↦ hf y)
      have hpq' : (p : ℂ) ≠ q := fun he ↦ hpq (Subtype.ext he)
      obtain ⟨v, hvL, hglob, hvalid⟩ :=
        hL hrs (hsep p p.property q q.property hpq') (hfv p) (heq.symm ▸ hfv q)
      refine ⟨v, hvL, W.erase (f p), ?_, fun y hy ↦ ?_⟩
      · have hcard := Finset.card_erase_add_one (hf p)
        omega
      obtain ⟨w, hw, ht, hv⟩ := hCW y hy
      rcases Finset.mem_union.1 hw with hw | hw
      · exact ⟨w, Finset.mem_union_left _ (Finset.mem_insert_of_mem hw), ht, hv⟩
      · rcases eq_or_ne w (f p) with rfl | hne
        · exact ⟨v, Finset.mem_union_left _ (Finset.mem_insert_self _ _),
            fun z ↦ (hglob z).trans (ht z), hvalid hv⟩
        · exact ⟨w, Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hne, hw⟩), ht, hv⟩
    obtain ⟨v, _, hv⟩ := L.frequently_exists.1 he.frequently
    have hv' : ∀ᶠ r in 𝓝[>] R, Extends (insert v F) m r := by
      filter_upwards [hgt] with r hr
      obtain ⟨a, ⟨W, hW, hcover⟩, har⟩ := (hv.and_eventually (hle hr)).exists
      exact ⟨W, hW, fun y hy ↦ wordCovered_mono (hcover y hy) har⟩
    obtain ⟨W, hW, hC⟩ := ih (insert v F) hv'
    refine ⟨W, ?_, hC⟩
    have hcard := Finset.card_insert_le v F
    omega

end TDCSG.Family

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalWalk

/-!
# Critical widths of interval walks

For any finite set of positive lengths admitting an infinite interval walk, the least
width with an infinite component lies in the rational span of the lengths. At that
width, the component of zero is infinite.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalWalk

open Set

/-- The infimum of the widths admitting an infinite component. -/
noncomputable def criticalWidth (S : Finset ℝ) : ℝ :=
  sInf {u | HasInfiniteComponent S u}

variable {S : Finset ℝ} {m u w : ℝ}

private structure Threshold (S : Finset ℝ) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  below : ∀ ⦃u⦄, u < w → ¬ HasInfiniteComponent S u
  above : ∀ ⦃u⦄, w < u → HasInfiniteComponent S u

private theorem widths_bddBelow : BddBelow {u | HasInfiniteComponent S u} :=
  ⟨0, fun _ hu ↦ hu.width_nonneg⟩

private theorem threshold_criticalWidth (h : HasInfiniteComponent S u) :
    Threshold S (criticalWidth S) := by
  have hne : {v | HasInfiniteComponent S v}.Nonempty := ⟨u, h⟩
  refine ⟨le_csInf hne (fun _ hv ↦ hv.width_nonneg), ?_, ?_⟩
  · exact fun _ hv h ↦ hv.not_ge (csInf_le widths_bddBelow h)
  · intro v hv
    obtain ⟨a, ha, hav⟩ := exists_lt_of_csInf_lt hne hv
    exact HasInfiniteComponent.mono ha (fun _ hd ↦ hd) hav.le

private theorem Threshold.nonempty (h : Threshold S w) : S.Nonempty :=
  (h.above (lt_add_of_pos_right w zero_lt_one)).nonempty

private theorem Threshold.filter (h : Threshold S w) : Threshold (S.filter (· ≤ w)) w := by
  refine ⟨h.nonneg, fun _ hv h' ↦ h.below hv (h'.mono (Finset.filter_subset _ _) le_rfl), ?_⟩
  intro v hv
  let T := S.filter (w < ·)
  by_cases hT : T.Nonempty
  · have hmin := Finset.isLeast_min' T hT
    have hwm := (Finset.mem_filter.mp hmin.1).2
    obtain ⟨a, hwa, hamin⟩ := exists_between (lt_min hv hwm)
    obtain ⟨hav, ham⟩ := lt_min_iff.mp hamin
    have hsub : S.filter (· ≤ a) ⊆ S.filter (· ≤ w) := by
      intro d hd
      obtain ⟨hdS, hda⟩ := Finset.mem_filter.mp hd
      refine Finset.mem_filter.mpr ⟨hdS, le_of_not_gt fun hwd ↦ ?_⟩
      have hmd := hmin.2 (Finset.mem_filter.mpr ⟨hdS, hwd⟩)
      exact (ham.trans_le hmd).not_ge hda
    exact (hasInfiniteComponent_filter_le_iff.mpr (h.above hwa)).mono hsub hav.le
  · apply (h.above hv).mono (fun d hd ↦ Finset.mem_filter.mpr ⟨hd, ?_⟩) le_rfl
    exact le_of_not_gt fun hwd ↦ hT ⟨d, Finset.mem_filter.mpr ⟨hd, hwd⟩⟩

private theorem Threshold.reduce (h : Threshold S w) (hm : IsLeast (S : Set ℝ) m)
    (hm₀ : 0 < m) (hmw : m ≤ w) : Threshold (reduce S m) (w - m) := by
  refine ⟨sub_nonneg.mpr hmw, ?_, ?_⟩
  · intro v hv h'
    apply h.below (lt_sub_iff_add_lt.mp hv)
    exact (hasInfiniteComponent_reduce_iff hm hm₀).mpr (by simpa only [add_sub_cancel_right])
  · intro v hv
    simpa only [add_sub_cancel_right] using
      (hasInfiniteComponent_reduce_iff hm hm₀).mp (h.above (sub_lt_iff_lt_add.mp hv))

/-- The amount by which to lower the width to count a finite component. This offset
is invariant under a reduction that preserves the number of lengths. -/
private noncomputable def widthOffset (S : Finset ℝ) (w : ℝ) : ℝ :=
  |((S.card : ℝ) - 1) * w - ∑ d ∈ S, d| / (2 * (S.card : ℝ) + 1)

private theorem widthOffset_nonneg (S : Finset ℝ) (w : ℝ) : 0 ≤ widthOffset S w := by
  unfold widthOffset
  positivity

private theorem widthOffset_le (hw : 0 ≤ w) (hS : ∀ d ∈ S, 0 < d ∧ d ≤ w) :
    widthOffset S w ≤ w := by
  unfold widthOffset
  have hden : 0 < 2 * (S.card : ℝ) + 1 := by positivity
  have hsum₀ : 0 ≤ ∑ d ∈ S, d := Finset.sum_nonneg fun d hd ↦ (hS d hd).1.le
  have hsum₁ : ∑ d ∈ S, d ≤ (S.card : ℝ) * w := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun d hd ↦ (hS d hd).2
  rw [div_le_iff₀ hden, abs_le]
  have hprod : 0 ≤ (S.card : ℝ) * w := by positivity
  constructor <;> nlinarith only [hw, hsum₀, hsum₁, hprod]

private theorem mem_of_widthOffset_eq_zero {K : Submodule ℚ ℝ} (hK : ∀ d ∈ S, d ∈ K)
    (hne : S.Nonempty) (hS : ∀ d ∈ S, 0 < d) (hz : widthOffset S w = 0) : w ∈ K := by
  have hden : 0 < 2 * (S.card : ℝ) + 1 := by positivity
  have heq : ((S.card : ℝ) - 1) * w = ∑ d ∈ S, d := by
    exact sub_eq_zero.mp (abs_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right hden.ne'))
  let q : ℚ := (S.card : ℚ) - 1
  have hqcast : (q : ℝ) = (S.card : ℝ) - 1 := by simp [q]
  have hq : q ≠ 0 := by
    intro hq
    rw [← hqcast, hq, Rat.cast_zero, zero_mul] at heq
    exact (Finset.sum_pos hS hne).ne' heq.symm
  apply (K.smul_mem_iff hq).mp
  rw [Rat.smul_def, hqcast, heq]
  exact K.sum_mem hK

private theorem card_reduce_le (hm : m ∈ S) : (reduce S m).card ≤ S.card := by
  classical
  have hinj : Function.Injective (fun d : ℝ ↦ d - m) := sub_left_injective
  calc
    (reduce S m).card ≤ ((S.erase m).image (fun d ↦ d - m)).card + 1 :=
      Finset.card_insert_le m _
    _ = S.card := by rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_add_one hm]

private theorem widthOffset_reduce (hm : m ∈ S) (hcard : (reduce S m).card = S.card) :
    widthOffset (reduce S m) (w - m) = widthOffset S w := by
  classical
  have hinj : Function.Injective (fun d : ℝ ↦ d - m) := sub_left_injective
  have herase : (S.erase m).card + 1 = S.card := Finset.card_erase_add_one hm
  have hnotMem : m ∉ (S.erase m).image (fun d ↦ d - m) := by
    intro hmem
    rw [reduce, Finset.insert_eq_of_mem hmem, Finset.card_image_of_injective _ hinj] at hcard
    omega
  have hsum : ∑ d ∈ reduce S m, d = (∑ d ∈ S, d) - ((S.card : ℝ) - 1) * m := by
    have hcast : ((S.erase m).card : ℝ) + 1 = S.card := by exact_mod_cast herase
    have hcast' : ((S.erase m).card : ℝ) = (S.card : ℝ) - 1 := by linarith only [hcast]
    rw [reduce, Finset.sum_insert hnotMem, Finset.sum_image hinj.injOn, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, hcast']
    rw [← add_sub_assoc, add_comm m, Finset.sum_erase_add S (fun d ↦ d) hm]
  unfold widthOffset
  rw [hcard, hsum]
  congr 2
  ring

private structure Counterexample (K : Submodule ℚ ℝ) (S : Finset ℝ) (w : ℝ) : Prop where
  threshold : Threshold S w
  lengths : ∀ d ∈ S, 0 < d ∧ d ≤ w
  mem : ∀ d ∈ S, d ∈ K
  bad : ¬ (w ∈ K ∧ {y | Reach S w 0 y}.Infinite)

private theorem Counterexample.finite {K : Submodule ℚ ℝ} (h : Counterexample K S w) :
    {y | Reach S (w - widthOffset S w) 0 y}.Finite := by
  rw [← not_infinite]
  intro hinf
  by_cases hz : widthOffset S w = 0
  · have hw := mem_of_widthOffset_eq_zero h.mem h.threshold.nonempty
      (fun d hd ↦ (h.lengths d hd).1) hz
    exact h.bad ⟨hw, by simpa only [hz, sub_zero] using hinf⟩
  · have hpos := lt_of_le_of_ne (widthOffset_nonneg S w) (Ne.symm hz)
    have hle := widthOffset_le h.threshold.nonneg h.lengths
    exact h.threshold.below (sub_lt_self w hpos) ⟨0, ⟨le_rfl, sub_nonneg.mpr hle⟩, hinf⟩

private theorem Counterexample.reduce {K : Submodule ℚ ℝ} (h : Counterexample K S w)
    (hm : IsLeast (S : Set ℝ) m) :
    Counterexample K ((reduce S m).filter (· ≤ w - m)) (w - m) := by
  have hm₀ := (h.lengths m hm.1).1
  have hmK := h.mem m hm.1
  refine ⟨(h.threshold.reduce hm hm₀ (h.lengths m hm.1).2).filter, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨hd', hdw⟩ := Finset.mem_filter.mp hd
    refine ⟨?_, hdw⟩
    rcases mem_reduce_iff.mp hd' with rfl | ⟨e, ⟨hne, he⟩, rfl⟩
    · exact hm₀
    · exact sub_pos.mpr (lt_of_le_of_ne (hm.2 he) hne.symm)
  · intro d hd
    rcases mem_reduce_iff.mp (Finset.mem_filter.mp hd).1 with rfl | ⟨e, ⟨_, he⟩, rfl⟩
    · exact hmK
    · exact K.sub_mem (h.mem e he) hmK
  · rintro ⟨hw, hinf⟩
    apply h.bad
    refine ⟨?_, hinf.mono fun _ hy ↦ reach_of_reduce hm hm₀ (reach_filter_le_iff.mp hy)⟩
    simpa only [sub_add_cancel] using K.add_mem hw hmK

private theorem no_counterexample (K : Submodule ℚ ℝ) : ¬ ∃ S w, Counterexample K S w := by
  classical
  rintro ⟨S, w, h⟩
  -- Minimize the number of lengths first, then the size of the finite component.
  have hcard : ∃ n : ℕ, ∃ T v, Counterexample K T v ∧ T.card = n :=
    ⟨S.card, S, w, h, rfl⟩
  obtain ⟨T, v, hT, hTcard⟩ := Nat.find_spec hcard
  have hncard : ∃ n : ℕ, ∃ T v, Counterexample K T v ∧ T.card = Nat.find hcard ∧
      {y | Reach T (v - widthOffset T v) 0 y}.ncard = n :=
    ⟨_, T, v, hT, hTcard, rfl⟩
  obtain ⟨U, a, hU, hUcard, hUncard⟩ := Nat.find_spec hncard
  let m := U.min' hU.threshold.nonempty
  have hm : IsLeast (U : Set ℝ) m := U.isLeast_min' _
  let V := (reduce U m).filter (· ≤ a - m)
  have hV : Counterexample K V (a - m) := hU.reduce hm
  -- Minimality forces both reduction and filtering to preserve the number of lengths.
  have hsub : V ⊆ reduce U m := Finset.filter_subset _ _
  have hcard₀ : U.card ≤ V.card := by
    rw [hUcard]
    exact Nat.find_min' hcard ⟨V, a - m, hV, rfl⟩
  have hcard₁ : (reduce U m).card ≤ U.card := card_reduce_le hm.1
  have heq : V = reduce U m := Finset.eq_of_subset_of_card_le hsub (hcard₁.trans hcard₀)
  have hcard₂ : (reduce U m).card = U.card :=
    hcard₁.antisymm (heq ▸ hcard₀)
  have hVcard : V.card = Nat.find hcard := by rw [heq, hcard₂, hUcard]
  have hoffset : widthOffset V (a - m) = widthOffset U a := by
    rw [heq, widthOffset_reduce hm.1 hcard₂]
  have hmw : m ≤ a - widthOffset U a := by
    have hle := widthOffset_le hV.threshold.nonneg hV.lengths
    rw [hoffset] at hle
    linarith only [hle]
  have hwidth : a - widthOffset U a - m = a - m - widthOffset V (a - m) := by
    rw [hoffset]
    ring
  have hlt := ncard_reachable_reduce_lt hm (hU.lengths m hm.1).1 hmw hU.finite
  rw [← heq, hwidth, hUncard] at hlt
  exact (Nat.find_min hncard hlt) ⟨V, a - m, hV, hVcard, rfl⟩

/-- The critical width is positive, lies in the rational span of the lengths, and has
an infinite component containing zero. -/
theorem criticalWidth_spec (hS : ∀ d ∈ S, 0 < d) (h : HasInfiniteComponent S u) :
    0 < criticalWidth S ∧ criticalWidth S ∈ Submodule.span ℚ (S : Set ℝ) ∧
      {y | Reach S (criticalWidth S) 0 y}.Infinite := by
  let w := criticalWidth S
  let T := S.filter (· ≤ w)
  have ht : Threshold T w := (threshold_criticalWidth h).filter
  have hT (d : ℝ) (hd : d ∈ T) : 0 < d ∧ d ≤ w :=
    ⟨hS d (Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2⟩
  obtain ⟨d, hd⟩ := ht.nonempty
  refine ⟨(hT d hd).1.trans_le (hT d hd).2, ?_⟩
  have hgood : w ∈ Submodule.span ℚ (S : Set ℝ) ∧ {y | Reach T w 0 y}.Infinite := by
    by_contra hbad
    exact no_counterexample _ ⟨T, w, ht, hT,
      fun _ he ↦ Submodule.subset_span (Finset.mem_filter.mp he).1, hbad⟩
  exact ⟨hgood.1, hgood.2.mono fun _ hy ↦ reach_filter_le_iff.mp hy⟩

/-- An infinite walk with algebraic lengths exists at a positive algebraic width at most
the given width. -/
theorem exists_pos_isAlgebraic_width_le (hS : ∀ d ∈ S, 0 < d)
    (halg : ∀ d ∈ S, IsAlgebraic ℚ d) (h : HasInfiniteComponent S u) :
    ∃ t, 0 < t ∧ t ≤ u ∧ IsAlgebraic ℚ t ∧ HasInfiniteComponent S t := by
  obtain ⟨hpos, hspan, hinf⟩ := criticalWidth_spec hS h
  have hcrit : HasInfiniteComponent S (criticalWidth S) := ⟨0, ⟨le_rfl, hpos.le⟩, hinf⟩
  refine ⟨criticalWidth S, hpos, csInf_le widths_bddBelow h, ?_, hcrit⟩
  refine Submodule.span_induction (p := fun d _ ↦ IsAlgebraic ℚ d)
    halg isAlgebraic_zero (fun _ _ _ _ ha hb ↦ ha.add hb) ?_ hspan
  intro q d _ ha
  rw [Rat.smul_def]
  exact (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q).mul ha

end TDCSG.CriticalRadius.IntervalWalk

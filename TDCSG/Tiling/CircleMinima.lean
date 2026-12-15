/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.CirclePlacement

/-! # Leftmost points of weak disk patterns -/

@[expose] public noncomputable section

open Set Metric Filter
open scoped Topology

namespace TDCSG.Tiling.CirclePatterns

/-- At every other point of the circle one can move left along the same circle. -/
private theorem leftmost {x c : ℂ} {r : ℝ} (hx : dist x c = r)
    (h : ∀ᶠ y : ℂ in 𝓝 x, dist y c = r → x.re ≤ y.re) : x = c - r := by
  have hr : 0 ≤ r := hx ▸ dist_nonneg
  have he : (x.re - c.re) ^ 2 + (x.im - c.im) ^ 2 = r ^ 2 := by
    rw [← hx, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  have hb := Complex.abs_re_le_norm (x - c)
  rw [← dist_eq_norm, hx, Complex.sub_re, abs_le] at hb
  suffices x.re = c.re - r by
    apply Complex.ext
    · simpa using this
    · simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
      nlinarith
  by_contra hne
  have hlt : c.re - r < x.re := lt_of_le_of_ne (by linarith [hb.1]) (Ne.symm hne)
  let s : ℝ := if 0 ≤ x.im - c.im then 1 else -1
  let y : ℝ → ℂ := fun t ↦ ⟨t, c.im + s * Real.sqrt (r ^ 2 - (t - c.re) ^ 2)⟩
  have hy : Continuous y := by
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (show Continuous (fun t : ℝ ↦ (t, c.im + s * Real.sqrt (r ^ 2 - (t - c.re) ^ 2))) by
        fun_prop)
  have hyx : y x.re = x := by
    refine Complex.ext rfl ?_
    change c.im + s * Real.sqrt (r ^ 2 - (x.re - c.re) ^ 2) = x.im
    rw [show r ^ 2 - (x.re - c.re) ^ 2 = (x.im - c.im) ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    unfold s
    split_ifs with h'
    · rw [abs_of_nonneg h']
      ring
    · rw [abs_of_neg (not_le.mp h')]
      ring
  have ht : Tendsto y (𝓝[<] x.re) (𝓝 x) := by
    simpa only [hyx] using (hy.continuousWithinAt (s := Iio x.re) (x := x.re)).tendsto
  obtain ⟨t, ht₁, ht₂, ht₃⟩ := ((ht.eventually h).and
    (((eventually_gt_nhds hlt).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[<] x.re, t ∈ Iio x.re))).exists
  apply (not_le.mpr ht₃)
  apply ht₁
  have hnonneg : 0 ≤ r ^ 2 - (t - c.re) ^ 2 := by
    have h₁ : -r ≤ t - c.re := by linarith
    have h₂ : t - c.re ≤ r := by linarith [hb.2, show t < x.re from ht₃]
    nlinarith
  rw [← sq_eq_sq₀ dist_nonneg hr, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  simp only [y, Complex.sub_re, Complex.sub_im, add_sub_cancel_left, ← sq, mul_pow]
  rw [Real.sq_sqrt hnonneg]
  unfold s
  split_ifs <;> ring

variable {I S : Type} {r : ℝ} {x : ℂ}

private def Trapped (c : I → ℂ) (r : ℝ) (x : ℂ) (P : I → Prop) : Prop :=
  ∀ᶠ y : ℂ in 𝓝 x, (∀ i, P i → dist y (c i) = r) → x.re ≤ y.re

private theorem Trapped.exists_contact {c : I → ℂ} {P : I → Prop}
    (h : Trapped c r x P) : ∃ i, P i := by
  by_contra! hn
  have he : Tendsto (fun t : ℝ ↦ x - t) (𝓝[>] 0) (𝓝 x) := by
    simpa using! ((continuous_const (y := x)).sub Complex.continuous_ofReal).continuousWithinAt
      (s := Ioi (0 : ℝ)) (x := 0) |>.tendsto
  obtain ⟨t, ht, ht'⟩ := ((he.eventually h).and
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ))).exists
  have := ht (fun i hi ↦ (hn i hi).elim)
  simp only [Complex.sub_re, Complex.ofReal_re] at this
  linarith [show 0 < t from ht']

private theorem Trapped.solo {c : I → ℂ} {P : I → Prop} {i : I}
    (h : Trapped c r x P) (hi : dist x (c i) = r) (hu : ∀ j, P j → j = i) :
    x = c i - r := by
  apply leftmost hi
  filter_upwards [h] with y hy
  exact fun he ↦ hy fun j hj ↦ by rw [hu j hj, he]

/-- Minimum distance to the two centers attached to a site. -/
def gap (c : S × Bool → ℂ) (i : S) (x : ℂ) : ℝ :=
  min (dist x (c (i, false))) (dist x (c (i, true)))

theorem continuous_gap (c : S × Bool → ℂ) (i : S) : Continuous (gap c i) := by
  unfold gap
  fun_prop

/-- Weak constraints allow a point of the rim to carry either bit. -/
def Weak (c : S × Bool → ℂ) (r : ℝ) (p : Finset S) : Set ℂ :=
  {x | ∀ i, (i ∈ p → gap c i x ≤ r) ∧ (i ∉ p → r ≤ gap c i x)}

private def Active (c : S × Bool → ℂ) (r : ℝ) (x : ℂ) (a : S × Bool) : Prop :=
  gap c a.1 x = r ∧ dist x (c a) = r

private def Minimum (c : S × Bool → ℂ) (r : ℝ) (p : Finset S) (x : ℂ) : Prop :=
  x ∈ Weak c r p ∧ IsMinOn Complex.re (Weak c r p) x

variable {c : S × Bool → ℂ} {p q : Finset S}

private theorem exists_minimum (hp : p.Nonempty) (hw : (Weak c r p).Nonempty) :
    ∃ x, Minimum c r p x := by
  have hc : IsClosed (Weak c r p) := by
    rw [Weak, ofPred_forall]
    refine isClosed_iInter fun i ↦ ?_
    by_cases hi : i ∈ p
    · simpa [hi] using isClosed_le (continuous_gap c i) (continuous_const (y := r))
    · simpa [hi] using isClosed_le (continuous_const (y := r)) (continuous_gap c i)
  obtain ⟨i, hi⟩ := hp
  have hcomp := (isCompact_closedBall (c (i, false)) r).union (isCompact_closedBall (c (i, true)) r)
  have hsub : Weak c r p ⊆ closedBall (c (i, false)) r ∪ closedBall (c (i, true)) r :=
    fun _ hx ↦ min_le_iff.mp ((hx i).1 hi)
  exact (hcomp.of_isClosed_subset hc hsub).exists_isMinOn hw Complex.continuous_re.continuousOn

private theorem active_of_gap {i : S} (hi : gap c i x = r) :
    ∃ b : Bool, Active c r x (i, b) := by
  rcases le_total (dist x (c (i, false))) (dist x (c (i, true))) with h | h
  · exact ⟨false, hi, (min_eq_left h).symm.trans hi⟩
  · exact ⟨true, hi, (min_eq_right h).symm.trans hi⟩

private theorem keep_gap {i : S} (hi : gap c i x = r) :
    ∀ᶠ y in 𝓝 x, (∀ b, Active c r x (i, b) → dist y (c (i, b)) = r) → gap c i y = r := by
  have hlow : ∀ᶠ y in 𝓝 x, ∀ b, (Active c r x (i, b) → dist y (c (i, b)) = r) →
      r ≤ dist y (c (i, b)) := by
    refine eventually_all.mpr fun b ↦ ?_
    have hle : r ≤ dist x (c (i, b)) := by
      rw [← hi]
      cases b
      · exact min_le_left ..
      · exact min_le_right ..
    rcases hle.eq_or_lt with he | he
    · exact Eventually.of_forall fun y hy ↦ (hy ⟨hi, he.symm⟩).ge
    · filter_upwards [((continuous_id.dist continuous_const).continuousAt.eventually
        (lt_mem_nhds he))] with y hy
      exact fun _ ↦ le_of_lt hy
  filter_upwards [hlow] with y hy h
  refine le_antisymm ?_ (le_min (hy false (h false)) (hy true (h true)))
  obtain ⟨b, hb⟩ := active_of_gap hi
  cases b
  · exact min_le_of_left_le (h false hb).le
  · exact min_le_of_right_le (h true hb).le

variable [Finite S]

private theorem stable (hx : x ∈ Weak c r p) :
    ∀ᶠ y in 𝓝 x, ∀ i, (∀ b, Active c r x (i, b) → dist y (c (i, b)) = r) →
      (i ∈ p → gap c i y ≤ r) ∧ (i ∉ p → r ≤ gap c i y) := by
  refine eventually_all.mpr fun i ↦ ?_
  rcases lt_trichotomy (gap c i x) r with hl | he | hg
  · filter_upwards [(continuous_gap c i).continuousAt.eventually (gt_mem_nhds hl)] with y hy
    exact fun _ ↦ ⟨fun _ ↦ le_of_lt hy, fun hn ↦ (hl.not_ge ((hx i).2 hn)).elim⟩
  · filter_upwards [keep_gap he] with y hy
    exact fun h ↦ ⟨fun _ ↦ (hy h).le, fun _ ↦ (hy h).ge⟩
  · filter_upwards [(continuous_gap c i).continuousAt.eventually (lt_mem_nhds hg)] with y hy
    exact fun _ ↦ ⟨fun hn ↦ (hg.not_ge ((hx i).1 hn)).elim, fun _ ↦ le_of_lt hy⟩

private theorem Minimum.trapped (hp : Minimum c r p x) :
    Trapped c r x (Active c r x) := by
  filter_upwards [stable hp.1] with y hy
  exact fun h ↦ hp.2 (show y ∈ Weak c r p from fun i ↦ hy i fun b ↦ h (i, b))

private theorem Minimum.free {i : S} (hp : Minimum c r p x) (hq : Minimum c r q x)
    (hip : i ∈ p) (hiq : i ∉ q) :
    Trapped c r x (fun a ↦ Active c r x a ∧ a.1 ≠ i) := by
  filter_upwards [stable hp.1, stable hq.1] with y hyp hyq h
  rcases le_total (gap c i y) r with hle | hle
  · refine hp.2 (show y ∈ Weak c r p from ?_)
    intro j
    by_cases hj : j = i
    · simpa [hj, hip] using hle
    exact hyp j fun b hb ↦ h (j, b) ⟨hb, hj⟩
  · refine hq.2 (show y ∈ Weak c r q from ?_)
    intro j
    by_cases hj : j = i
    · simpa [hj, hiq] using hle
    exact hyq j fun b hb ↦ h (j, b) ⟨hb, hj⟩

private theorem Minimum.subset (hc : Regular c r univ) (hp : Minimum c r p x)
    (hq : Minimum c r q x) : p ⊆ q := by
  intro i hip
  by_contra hiq
  have hi := le_antisymm ((hp.1 i).1 hip) ((hq.1 i).2 hiq)
  obtain ⟨b, hb⟩ := active_of_gap hi
  have hf := hp.free hq hip hiq
  obtain ⟨a, ha, hai⟩ := hf.exists_contact
  have hne : a ≠ (i, b) := fun h ↦ hai (congrArg Prod.fst h)
  have he : x = c a - r := by
    apply hf.solo ha.2
    intro j hj
    by_contra hn
    exact hc.triple a trivial j trivial (i, b) trivial (Ne.symm hn)
      (fun h ↦ hj.2 (congrArg Prod.fst h)) hne x ha.2 hj.1.2 hb.2
  exact hc.left a trivial (i, b) trivial hne (he ▸ hb.2)

private theorem Minimum.mem (hp : Minimum c r p x)
    {u t : Finset ℂ}
    (hu : ∀ a, gap c a.1 (c a - r) = r → c a - r ∈ u)
    (ht : ∀ i j, i ≠ j → ∀ y, dist y (c i) = r → dist y (c j) = r → y ∈ t) :
    x ∈ u ∪ t := by
  have hf := hp.trapped
  obtain ⟨a, ha⟩ := hf.exists_contact
  by_cases h : ∀ j, Active c r x j → j = a
  · have he := hf.solo ha.2 h
    exact Finset.mem_union_left _ (he.symm ▸ hu a (he ▸ ha.1))
  · push Not at h
    obtain ⟨j, hj, hne⟩ := h
    exact Finset.mem_union_right _ (ht j a hne x hj.2 ha.2)

/-- Count feasible weak patterns by their distinct minima, plus the empty pattern. -/
private theorem card_weak_le (hc : Regular c r univ) {u t : Finset ℂ}
    (hu : ∀ a, gap c a.1 (c a - r) = r → c a - r ∈ u)
    (ht : ∀ i j, i ≠ j → ∀ y, dist y (c i) = r → dist y (c j) = r → y ∈ t)
    {F : Finset (Finset S)} (hF : ∀ p ∈ F, (Weak c r p).Nonempty) :
    F.card ≤ 1 + u.card + t.card := by
  classical
  have hmin : ∀ p ∈ F.erase ∅, ∃ x, Minimum c r p x := by
    intro p hp
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hp
    exact exists_minimum (Finset.nonempty_iff_ne_empty.mpr hne) (hF p hm)
  choose! f hf using hmin
  have hcard : (F.erase ∅).card ≤ (u ∪ t).card :=
    Finset.card_le_card_of_injOn f (fun p hp ↦ (hf p hp).mem hu ht) (by
      intro p hp q hq he
      have hq' : Minimum c r q (f p) := he.symm ▸ hf q hq
      exact Finset.Subset.antisymm ((hf p hp).subset hc hq') (hq'.subset hc (hf p hp)))
  have hs := Finset.card_union_le u t
  have he : F.card - 1 ≤ (F.erase ∅).card := Finset.pred_card_le_card_erase
  omega

omit [Finite S] in
/-- When one leftmost point lies inside its partner, count just one per site. -/
theorem card_weak_overlap [Fintype S] (hc : Regular c r univ)
    (hide : ∀ i, dist (c (i, true) - r) (c (i, false)) < r)
    {F : Finset (Finset S)} (hF : ∀ p ∈ F, (Weak c r p).Nonempty) :
    F.card ≤ 1 + Fintype.card S + 2 * Fintype.card S * (2 * Fintype.card S - 1) := by
  classical
  obtain ⟨t, ht, hcross⟩ := crossings hc
  let u := Finset.univ.image (fun i ↦ c (i, false) - r)
  have hleft : ∀ a, gap c a.1 (c a - r) = r → c a - r ∈ u := by
    rintro ⟨i, _ | _⟩ hi
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    · exact ((hide i).not_ge (hi.ge.trans (min_le_left ..))).elim
  have hu : u.card ≤ Fintype.card S := Finset.card_image_le.trans (Finset.card_univ.le)
  have ht' : t.card ≤ 2 * Fintype.card S * (2 * Fintype.card S - 1) := by
    simpa only [Fintype.card_prod, Fintype.card_bool, mul_comm (Fintype.card S) 2] using ht
  exact (card_weak_le hc hleft hcross hF).trans (Nat.add_le_add (Nat.add_le_add_left hu _) ht')

omit [Finite S] in
/-- For separated pairs count both leftmost points but no crossing within one site. -/
theorem card_weak_separated [Fintype S] (hc : Regular c r univ)
    (hsep : ∀ i, 2 * r < dist (c (i, false)) (c (i, true)))
    {F : Finset (Finset S)} (hF : ∀ p ∈ F, (Weak c r p).Nonempty) :
    F.card ≤ 1 + 2 * Fintype.card S + Fintype.card S * (Fintype.card S - 1) * 4 := by
  classical
  obtain ⟨t, ht, hcross⟩ := crossings_separated hc hsep
  let u := Finset.univ.image (fun a ↦ c a - r)
  have hleft : ∀ a, gap c a.1 (c a - r) = r → c a - r ∈ u :=
    fun a _ ↦ Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
  have hu : u.card ≤ 2 * Fintype.card S := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]
  exact (card_weak_le hc hleft hcross hF).trans (Nat.add_le_add (Nat.add_le_add_left hu _) ht)

end TDCSG.Tiling.CirclePatterns

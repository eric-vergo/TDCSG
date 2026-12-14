/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.PolygonCutEdge

/-!
# The cycles of class vertices

At a supporting edge, all remaining directions lie in an open half-circle. The extremal
slopes in that half-circle give the next and preceding edges. This also distinguishes a
two-site component from a longer cycle using the observed graph alone.
-/

@[expose] public section

namespace TDCSG.Tensor.PolygonCut

noncomputable section

variable {F I : Type*} [Finite F] {z : F → ℂ} {i j k : F} {p : F → I}

/-- Order directions from a pivot by slope in a rotated frame. -/
private theorem sweep (z : F → ℂ) (i : F) (u : ℂ) {s : Set F} (hs : s.Nonempty)
    (hu : ∀ k ∈ s, 0 < u.re * ((z k).im - (z i).im) - u.im * ((z k).re - (z i).re)) :
    (∃ j ∈ s, ∀ k ∈ s, 0 ≤ turn z i j k) ∧ (∃ j ∈ s, ∀ k ∈ s, turn z i j k ≤ 0) := by
  let a (k : F) := u.re * ((z k).re - (z i).re) + u.im * ((z k).im - (z i).im)
  let b (k : F) := u.re * ((z k).im - (z i).im) - u.im * ((z k).re - (z i).re)
  have hb : ∀ k ∈ s, 0 < b k := hu
  have hn : 0 < Complex.normSq u := by
    apply Complex.normSq_pos.mpr
    rintro rfl
    obtain ⟨k, hk⟩ := hs
    simpa using hu k hk
  have key (j k : F) (hj : j ∈ s) (hk : k ∈ s) (h : a k / b k ≤ a j / b j) :
      0 ≤ turn z i j k := by
    have he : Complex.normSq u * turn z i j k = a j * b k - a k * b j := by
      simp only [Complex.normSq_apply, a, b, turn]
      ring
    apply nonneg_of_mul_nonneg_right _ hn
    rw [he]
    exact sub_nonneg.mpr ((div_le_div_iff₀ (hb k hk) (hb j hj)).mp h)
  have hf := s.toFinite
  have hs' : hf.toFinset.Nonempty := by simpa using hs
  obtain ⟨j, hj, hmax⟩ := hf.toFinset.exists_max_image (fun k ↦ a k / b k) hs'
  obtain ⟨l, hl, hmin⟩ := hf.toFinset.exists_min_image (fun k ↦ a k / b k) hs'
  simp only [Set.Finite.mem_toFinset] at hj hl hmax hmin
  refine ⟨⟨j, hj, fun k hk ↦ key j k hj hk (hmax k hk)⟩, l, hl, fun k hk ↦ ?_⟩
  rw [turn_flip]
  exact neg_nonpos.mpr (key k l hk hl (hmin k hk))

/-- A class other than a singleton has a supporting edge. -/
theorem exists_forward (z : F → ℂ) (h : i ≠ j) (hc : p i = p j) :
    ∃ a b, p a = p i ∧ Forward z p a b := by
  have hf := Set.toFinite {k | p k = p i}
  have hi : i ∈ hf.toFinset := by simp
  obtain ⟨a, ha, hm⟩ := hf.toFinset.exists_max_image (fun k ↦ (z k).re) ⟨i, hi⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ha hm
  by_cases ht : ∃ b, p b = p i ∧ b ≠ a ∧ (z b).re = (z a).re
  · obtain ⟨b, hb, hba, he⟩ := ht
    rcases le_total (z a).im (z b).im with hy | hy
    · refine ⟨a, b, ha, hba.symm, ha.trans hb.symm, fun k hk ↦ ?_⟩
      simp only [turn, he, sub_self, zero_mul, zero_sub, neg_nonneg]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy) (sub_nonpos.mpr (hm k (hk.trans ha)))
    · refine ⟨b, a, hb, hba, hb.trans ha.symm, fun k hk ↦ ?_⟩
      simp only [turn, he, sub_self, zero_mul, zero_sub, neg_nonneg]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy) (sub_nonpos.mpr (hm k (hk.trans hb)))
  let s := {k | p k = p i ∧ k ≠ a}
  have hs : s.Nonempty := by
    by_cases hi : i = a
    · exact ⟨j, hc.symm, hi ▸ h.symm⟩
    · exact ⟨i, rfl, hi⟩
  have hu : ∀ k ∈ s, 0 < Complex.I.re * ((z k).im - (z a).im) -
      Complex.I.im * ((z k).re - (z a).re) := by
    intro k hk
    have he := (hm k hk.1).lt_of_ne (fun he ↦ ht ⟨k, hk.1, hk.2, he⟩)
    simpa using sub_neg.mpr he
  obtain ⟨b, hb, hl⟩ := (sweep z a .I hs hu).1
  refine ⟨a, b, ha, hb.2.symm, ha.trans hb.1.symm, fun k hk ↦ ?_⟩
  by_cases hka : k = a
  · simp [hka]
  exact hl k ⟨hk.trans ha, hka⟩

/-- Follow a directed supporting edge in both directions. -/
theorem Forward.extend (e : Forward z p i j) (hz : General z) :
    (∃ a, Forward z p a i) ∧ (∃ b, Forward z p j b) := by
  let s := {k | p k = p i ∧ k ≠ i ∧ k ≠ j}
  by_cases hs : s.Nonempty
  · have hl (k : F) (hk : k ∈ s) := e.strict hz hk.1 hk.2.1 hk.2.2
    obtain ⟨a, ha, hmin⟩ := (sweep z i (z j - z i) hs hl).2
    obtain ⟨b, hb, hmax⟩ := (sweep z j (z j - z i) hs (by
      intro k hk
      have he : (z j - z i).re * ((z k).im - (z j).im) -
          (z j - z i).im * ((z k).re - (z j).re) = turn z i j k := by
        simp [turn]
        ring
      rw [he]
      exact hl k hk)).1
    constructor
    · refine ⟨a, ha.2.1, ha.1, fun k hk ↦ ?_⟩
      by_cases hki : k = i
      · simp [hki]
      by_cases hkj : k = j
      · rw [hkj, turn_rotate, turn_rotate]
        exact (hl a ha).le
      rw [turn_swap]
      exact neg_nonneg.mpr (hmin k ⟨hk.trans ha.1, hki, hkj⟩)
    · refine ⟨b, hb.2.2.symm, e.same.symm.trans hb.1.symm, fun k hk ↦ ?_⟩
      by_cases hki : k = i
      · rw [hki, turn_rotate]
        exact (hl b hb).le
      by_cases hkj : k = j
      · simp [hkj]
      exact hmax k ⟨hk.trans e.same.symm, hki, hkj⟩
  · have d := (e.pair_iff hz).mpr (by
      intro k hk
      by_contra! h
      exact hs ⟨k, hk, h⟩)
    exact ⟨⟨j, d⟩, ⟨i, d⟩⟩

variable [Fintype I] (hz : General z) (p : F → I) (w : I → ℕ)

/-- Each observed vertex has one incoming and one outgoing hull edge. These two
neighbours exhaust the graph at this vertex, and can coincide on a pair. -/
theorem neighbours (h : Adj hz (observe z (profile p w)) i j) :
    ∃ a b, Forward z p a i ∧ Forward z p i b ∧
      ∀ k, Adj hz (observe z (profile p w)) i k ↔ k = a ∨ k = b := by
  obtain ⟨hw, he⟩ := (adj_iff hz p w i j).mp h
  obtain ⟨a, b, ha, hb⟩ : ∃ a b, Forward z p a i ∧ Forward z p i b := by
    rcases he with e | e
    · obtain ⟨a, ha⟩ := (e.extend hz).1
      exact ⟨a, j, ha, e⟩
    · obtain ⟨b, hb⟩ := (e.extend hz).2
      exact ⟨j, b, e, hb⟩
  refine ⟨a, b, ha, hb, fun k ↦ ?_⟩
  rw [adj_iff, and_iff_right hw]
  constructor
  · rintro (e | e)
    · exact .inr (e.unique hz hb)
    · exact .inl (e.unique_in hz ha)
  · rintro (rfl | rfl)
    · exact .inr ha
    · exact .inl hb

/-- A measured edge belongs to an isolated pair exactly when the class is that pair. -/
theorem isolated_iff (h : Adj hz (observe z (profile p w)) i j) :
    (∀ k, Adj hz (observe z (profile p w)) i k → k = j) ↔
      Forward z p i j ∧ Forward z p j i := by
  obtain ⟨a, b, ha, hb, hn⟩ := neighbours hz p w h
  constructor
  · intro hs
    obtain rfl := hs a ((hn a).mpr (.inl rfl))
    obtain rfl := hs b ((hn b).mpr (.inr rfl))
    exact ⟨hb, ha⟩
  · rintro ⟨e, d⟩ k hk
    rcases (hn k).mp hk with rfl | rfl
    · exact ha.unique_in hz d
    · exact hb.unique hz e

open Classical in
/-- Undo the double payment on an isolated edge. -/
def weight (hz : General z) (R : Readings z) (i j : F) : ℕ :=
  if ∀ k, Adj hz R i k → k = j then query hz R i j / 2 else query hz R i j

theorem weight_eq (h : Adj hz (observe z (profile p w)) i j) :
    weight hz (observe z (profile p w)) i j = w (p i) := by
  classical
  obtain ⟨_, he⟩ := (adj_iff hz p w i j).mp h
  rw [weight, query_profile, if_congr (isolated_iff hz p w h) rfl rfl]
  split_ifs <;> grind

end

end TDCSG.Tensor.PolygonCut

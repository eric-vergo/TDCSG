/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.FrameEndpoints
public import TDCSG.Family.WordCover
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import TDCSG.Family.RepeatWord
import TDCSG.Family.ShiftWord

/-!
# Density on a split chord

A frame reaching the chord can be followed by translations with the same linear
factor. In coordinates along the first translation, a forward step adds one or
subtracts the irrational ratio of the two displacements. These steps agree modulo
the length of the chord.
-/

@[expose] public section

open Set

namespace TDCSG.Family

private theorem dense_of_wrapped_translation {a : ℝ} (ha : 0 < a) (hirr : Irrational a)
    {S : Set ℝ} (hS : S ⊆ Icc 0 (1 + a)) (hne : S.Nonempty)
    (hadd : ∀ t ∈ S, t ≤ a → t + 1 ∈ S) (hsub : ∀ t ∈ S, a ≤ t → t - a ∈ S) :
    Icc 0 (1 + a) ⊆ closure S := by
  let L := 1 + a
  have hL : 0 < L := add_pos one_pos ha
  let : Fact (0 < L) := ⟨hL⟩
  obtain ⟨s, hs⟩ := hne
  let q (t : ℝ) : AddCircle L := ↑(t - s)
  have hq : Continuous q := (AddCircle.continuous_mk' L).comp (continuous_id.sub continuous_const)
  have hd : DenseRange (fun k : ℕ ↦ k • ((1 : ℝ) : AddCircle L)) := by
    rw [← denseRange_zsmul_iff_nsmul, AddCircle.denseRange_zsmul_coe_iff]
    simpa only [L, one_div, Rat.cast_one] using (hirr.ratCast_add 1).inv
  have hstep (k : ℕ) : k • ((1 : ℝ) : AddCircle L) ∈ q '' S := by
    induction k with
    | zero => exact ⟨s, hs, by simp [q]⟩
    | succ k ih =>
      obtain ⟨t, ht, he⟩ := ih
      rw [succ_nsmul, ← he]
      rcases le_total t a with h | h
      · refine ⟨t + 1, hadd t ht h, ?_⟩
        simp only [q, show t + 1 - s = t - s + 1 by ring, AddCircle.coe_add]
      · refine ⟨t - a, hsub t ht h, ?_⟩
        change ((t - a - s : ℝ) : AddCircle L) = _
        rw [← AddCircle.coe_add_period L, show t - a - s + L = t - s + 1 by dsimp [L]; ring,
          AddCircle.coe_add]
  have hall (y : AddCircle L) : y ∈ q '' closure S :=
    hd.induction_on y ((isCompact_Icc.closure_of_subset hS).image hq).isClosed
      (fun k ↦ image_mono subset_closure (hstep k))
  change Icc 0 L ⊆ closure S
  rw [← closure_Ioo hL.ne, isClosed_closure.closure_subset_iff]
  intro t ht
  obtain ⟨u, hu, he⟩ := hall (q t)
  have hu' : u ∈ Icc 0 L := closure_minimal hS isClosed_Icc hu
  have he' : (u : AddCircle L) = t := by
    simp only [q, AddCircle.coe_sub, sub_left_inj] at he
    exact he
  have hut : u = t := by
    rcases lt_or_eq_of_le hu'.2 with h | h
    · apply (AddCircle.injOn_coe_Ico L 0) _ _ he'
      · rw [zero_add]; exact ⟨hu'.1, h⟩
      · rw [zero_add]; exact Ioo_subset_Ico_self ht
    · apply (AddCircle.coe_eq_coe_iff_of_mem_Ioc (a := 0) (p := L) _ _).1 he'
      · rw [zero_add]; exact ⟨h.symm ▸ hL, hu'.2⟩
      · rw [zero_add]; exact Ioo_subset_Ioc_self ht
  exact hut ▸ hu

private theorem add_mem_frameEndpoints_of_translation {n : ℕ} {r : ℝ}
    {x α y d : ℂ} {w : List Letter} (hy : y ∈ frameEndpoints n r x α)
    (hw : WordValid n r w y y) (hg : ∀ z, globalWord n w z = z + d) :
    y + d ∈ frameEndpoints n r x α := by
  obtain ⟨v, hv, he⟩ := hy
  refine ⟨v ++ w, (wordValid_append_iff _ _ _).2 ⟨hv, ?_⟩, fun z ↦ ?_⟩
  · simpa only [he, sub_self, mul_zero, zero_add] using hw
  · rw [globalWord_append, hg, he, add_assoc]

/-- If a frame reaches a split chord, frames with the same linear factor have dense
endpoints on the entire chord. -/
theorem segment_subset_closure_frameEndpoints_of_split_chord {n M : ℕ} {r a : ℝ}
    {p u x α z : ℂ} (ha : 0 < a) (hirr : Irrational a)
    (hU : HasWordCover n r M (segment ℝ p (p + a • u)) u)
    (hV : HasWordCover n r M (segment ℝ p (p + u)) (a • u))
    (hz : z ∈ segment ℝ p (p + (1 + a) • u)) (he : z ∈ frameEndpoints n r x α) :
    segment ℝ p (p + (1 + a) • u) ⊆
      closure (frameEndpoints n r x α ∩ segment ℝ p (p + (1 + a) • u)) := by
  let f (t : ℝ) := p + t • u
  have hseg (b : ℝ) (hb : 0 ≤ b) : f '' Icc 0 b = segment ℝ p (f b) := by
    have hmap := image_segment ℝ
      (AffineMap.const ℝ ℝ p + (LinearMap.toSpanSingleton ℝ ℂ u).toAffineMap) 0 b
    rw [segment_eq_Icc hb] at hmap
    change f '' Icc 0 b = segment ℝ (p + (0 : ℝ) • u) (f b) at hmap
    simpa only [zero_smul, add_zero] using hmap
  let S := Icc 0 (1 + a) ∩ f ⁻¹' frameEndpoints n r x α
  have hfull := hseg (1 + a) (add_pos one_pos ha).le
  rw [← hfull] at hz ⊢
  obtain ⟨s, hs, rfl⟩ := hz
  have hd : Icc 0 (1 + a) ⊆ closure S := by
    refine dense_of_wrapped_translation ha hirr inter_subset_left ⟨s, hs, he⟩ ?_ ?_
    · rintro t ⟨⟨ht, _⟩, ht'⟩ h
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      have hm : f t ∈ segment ℝ p (f a) := hseg a ha.le ▸ mem_image_of_mem f ⟨ht, h⟩
      obtain ⟨_, _, hU⟩ := hU
      obtain ⟨w, _, hg, hw⟩ := hU _ hm
      change f (t + 1) ∈ frameEndpoints n r x α
      rw [show f (t + 1) = f t + u by simp only [f, add_smul, one_smul, add_assoc]]
      exact add_mem_frameEndpoints_of_translation ht' hw hg
    · rintro t ⟨⟨_, ht⟩, ht'⟩ h
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      have hm : f (t - a) ∈ segment ℝ p (f 1) :=
        hseg 1 zero_le_one ▸ mem_image_of_mem f ⟨by linarith, by linarith⟩
      obtain ⟨_, _, hV⟩ := hV
      obtain ⟨w, _, hg, hw⟩ := hV _ (by simpa only [f, one_smul] using hm)
      have hi := wordValid_reverse_inverse hw
      have heq : f (t - a) + a • u = f t := by simp only [f, add_assoc, ← add_smul, sub_add_cancel]
      rw [hg, heq] at hi
      change f (t - a) ∈ frameEndpoints n r x α
      rw [show f (t - a) = f t + -(a • u) by rw [← heq, add_neg_cancel_right]]
      apply add_mem_frameEndpoints_of_translation ht' hi
      intro y
      have hy := globalWord_reverse_inverse n w (y + -(a • u))
      rwa [hg, neg_add_cancel_right] at hy
  have hmap : MapsTo f S (frameEndpoints n r x α ∩ f '' Icc 0 (1 + a)) :=
    fun _ ht ↦ ⟨ht.2, mem_image_of_mem _ ht.1⟩
  exact fun _ ⟨_, ht, he⟩ ↦ he ▸ hmap.closure (by unfold f; fun_prop) (hd ht)

end TDCSG.Family

end

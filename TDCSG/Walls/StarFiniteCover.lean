/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarLowerAffine
public import TDCSG.Continuation.Cost
import TDCSG.Walls.BranchExceptions
import TDCSG.Physics.BoundaryExact
import Mathlib.Data.Set.Finite.List

/-!
# Strict translation words off a finite set

Suppose a dense subset of an open region admits an actual word of length
at most `B` carrying `x` to `x + v`. Outside a finite exceptional set, each
point has a word of length at most `B` acting globally by that translation
and valid at a strictly smaller radius. On compact sets avoiding the exceptions
the smaller radius may be chosen uniformly.
-/

@[expose] public section

open Set Metric TDCSG.CriticalRadius TDCSG.Continuation

namespace TDCSG.Five.Label

private theorem finite_translation_coincidences (w : List Letter) (v : ℂ) :
    {x | globalWord 5 w ≠ (fun z ↦ z + v) ∧ globalWord 5 w x = x + v}.Finite := by
  apply Set.Subsingleton.finite
  intro x hx y hy
  by_contra hne
  apply hx.1
  funext z
  have he : x + ((z - x) / (y - x)) * (y - x) = z := by
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hne)), add_sub_cancel]
  rw [← he, Exterior.Branch.affine, hx.2, hy.2]
  ring

private theorem strict_or_contact {r : ℝ} (hr : 0 < r) {w : List Letter} {x : ℂ} {D : Finset ℂ}
    (hD : ∀ s, WordValid 5 s w x x ↔ ∀ a ∈ D, x ∈ closedBall a s)
    (hw : wordCost 5 w x ≤ r) (hn : ¬ wordCost 5 w x < r) :
    ∃ a ∈ D, x ∈ sphere a r := by
  rcases D.eq_empty_or_nonempty with h | h
  · exfalso
    have h₀ : wordCost 5 w x ≤ 0 := (wordCost_le_iff le_rfl).mpr ((hD 0).mpr (by simp [h]))
    exact hn (h₀.trans_lt hr)
  obtain ⟨a, ha, hmax⟩ := D.exists_max_image (dist x) h
  have hc : wordCost 5 w x ≤ dist x a :=
    (wordCost_le_iff dist_nonneg).mpr ((hD _).mpr fun b hb ↦ mem_closedBall.mpr (hmax b hb))
  exact ⟨a, ha, mem_sphere.mpr (le_antisymm
    (mem_closedBall.mp ((hD r).mp ((wordCost_le_iff hr.le).mp hw) a ha))
    ((not_lt.mp hn).trans hc))⟩

private theorem strict_of_finite_cover {U : Set ℂ} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    {W : Set (List Letter)} (hW : W.Finite)
    (hcov : ∀ x ∈ U, ∃ w ∈ W, wordCost 5 w x ≤ r) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ x ∈ U, x ∉ E → ∃ w ∈ W, wordCost 5 w x < r := by
  choose D _ _ hD using exists_prefix_centers 5
  let C : Set ℂ := ⋃ w ∈ W, (D w : Set ℂ)
  have hC : C.Finite := hW.biUnion fun w _ ↦ (D w).finite_toSet
  let E := ⋃ a ∈ C, ⋃ b ∈ C \ {a}, sphere a r ∩ sphere b r
  have hE : E.Finite := hC.biUnion fun a _ ↦ hC.sdiff.biUnion fun _ hb ↦
    Exterior.Branch.finite_crossing (Ne.symm hb.2) r
  refine ⟨E, hE, ?_⟩
  intro x hx hxe
  by_contra hn
  have hcontact (w : List Letter) (hw : w ∈ W) (hc : wordCost 5 w x ≤ r) :
      ∃ a ∈ D w, x ∈ sphere a r :=
    strict_or_contact hr (fun s ↦ hD w s x) hc (fun h ↦ hn ⟨w, hw, h⟩)
  obtain ⟨w, hw, hc⟩ := hcov x hx
  obtain ⟨a, ha, hxa⟩ := hcontact w hw hc
  let F := ⋃ u ∈ {u ∈ W | a ∉ D u}, {y | wordCost 5 u y ≤ r}
  have hF : IsClosed F := (hW.sep _).isClosed_biUnion fun u _ ↦
    isClosed_le (lipschitzWith_wordCost 5 u).continuous continuous_const
  have hsub : U \ F ⊆ closedBall a r := by
    rintro y ⟨hy, hyf⟩
    obtain ⟨u, hu, hc'⟩ := hcov y hy
    by_cases hau : a ∈ D u
    · exact (hD u r y).mp ((wordCost_le_iff hr.le).mp hc') a hau
    · exact (hyf (mem_iUnion₂.mpr ⟨u, ⟨hu, hau⟩, hc'⟩)).elim
  have hxf : x ∈ F := by
    by_contra h
    have hi : x ∈ interior (closedBall a r) := mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset ((hU.sdiff hF).mem_nhds ⟨hx, h⟩) hsub)
    rw [interior_closedBall a hr.ne', mem_ball, mem_sphere.mp hxa] at hi
    exact lt_irrefl _ hi
  obtain ⟨u, ⟨hu, hau⟩, hcu⟩ := mem_iUnion₂.mp hxf
  obtain ⟨b, hb, hxb⟩ := hcontact u hu hcu
  have hne : b ≠ a := by rintro rfl; exact hau hb
  exact hxe (mem_iUnion₂.mpr ⟨a, mem_iUnion₂.mpr ⟨w, hw, ha⟩,
    mem_iUnion₂.mpr ⟨b, ⟨mem_iUnion₂.mpr ⟨u, hu, hb⟩, hne⟩, hxa, hxb⟩⟩)

/-- A uniform word bound on a dense subset of an open region gives strictly
valid translation words of the same length bound off a finite set. -/
theorem bounded_translation_strict {U : Set ℂ} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (v : ℂ) (B : ℕ)
    (h : U ⊆ closure {x | ∃ w : List Letter, w.length ≤ B ∧ applyWord 5 r w x = x + v}) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ x ∈ U, x ∉ E → ∃ w : List Letter, w.length ≤ B ∧
      (∀ z, globalWord 5 w z = z + v) ∧ wordCost 5 w x < r := by
  let : Finite Letter := Finite.of_surjective (fun i : Fin 4 ↦ ![Letter.a, .aInv, .b, .bInv] i)
    (fun l ↦ by cases l; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩])
  let W : Set (List Letter) := {w | w.length ≤ B}
  let T := {w ∈ W | globalWord 5 w = (fun z ↦ z + v)}
  let Q := ⋃ w ∈ W, {x | globalWord 5 w ≠ (fun z ↦ z + v) ∧ globalWord 5 w x = x + v}
  have hW : W.Finite := List.finite_length_le Letter B
  have hT : T.Finite := hW.sep _
  have hQ : Q.Finite := hW.biUnion fun w _ ↦ finite_translation_coincidences w v
  have hcov : U ⊆ Q ∪ ⋃ w ∈ T, {x | wordCost 5 w x ≤ r} := by
    refine h.trans (closure_minimal ?_ (hQ.isClosed.union
      (hT.isClosed_biUnion fun w _ ↦ isClosed_le
        (lipschitzWith_wordCost 5 w).continuous continuous_const)))
    rintro x ⟨w, hw, he⟩
    obtain ⟨u, hu, hv, hu'⟩ := exists_short_globalWord r w x
    by_cases ht : globalWord 5 u = (fun z ↦ z + v)
    · exact .inr (mem_iUnion₂.mpr ⟨u, ⟨hu.trans hw, ht⟩, (wordCost_le_iff hr.le).mpr hv⟩)
    · exact .inl (mem_iUnion₂.mpr ⟨u, hu.trans hw, ht, hu'.trans he⟩)
  obtain ⟨E, hE, he⟩ := strict_of_finite_cover (hU.sdiff hQ.isClosed) hr hT
    (fun _ hx ↦ by
      obtain ⟨w, hw, hc⟩ := mem_iUnion₂.mp ((hcov hx.1).resolve_left hx.2)
      exact ⟨w, hw, hc⟩)
  refine ⟨Q ∪ E, hQ.union hE, ?_⟩
  intro x hx hxe
  obtain ⟨w, ⟨hw, ht⟩, hc⟩ := he x ⟨hx, fun h ↦ hxe (.inl h)⟩ (fun h ↦ hxe (.inr h))
  exact ⟨w, hw, congrFun ht, hc⟩

/-- Strict translation words on a compact set admit one common smaller radius.
The pointwise length bound is preserved. -/
theorem compact_translation_cost {K : Set ℂ} (hK : IsCompact K) {r : ℝ} (hr : 0 < r)
    (v : ℂ) (B : ℕ)
    (h : ∀ x ∈ K, ∃ w : List Letter, w.length ≤ B ∧
      (∀ z, globalWord 5 w z = z + v) ∧ wordCost 5 w x < r) :
    ∃ s < r, ∀ x ∈ K, ∃ w : List Letter, w.length ≤ B ∧
      (∀ z, globalWord 5 w z = z + v) ∧ wordCost 5 w x ≤ s := by
  refine hK.induction_on (p := fun S ↦ ∃ s < r, ∀ x ∈ S, ∃ w : List Letter, w.length ≤ B ∧
    (∀ z, globalWord 5 w z = z + v) ∧ wordCost 5 w x ≤ s)
    ⟨0, hr, by simp⟩ ?_ ?_ ?_
  · rintro A D hAD ⟨s, hs, hw⟩
    exact ⟨s, hs, fun x hx ↦ hw x (hAD hx)⟩
  · rintro A D ⟨s, hs, hA⟩ ⟨t, ht, hD⟩
    refine ⟨max s t, max_lt hs ht, ?_⟩
    rintro x (hx | hx)
    · obtain ⟨w, hw, hg, hc⟩ := hA x hx
      exact ⟨w, hw, hg, hc.trans (le_max_left ..)⟩
    · obtain ⟨w, hw, hg, hc⟩ := hD x hx
      exact ⟨w, hw, hg, hc.trans (le_max_right ..)⟩
  · intro x hx
    obtain ⟨w, hw, hg, hc⟩ := h x hx
    obtain ⟨s, hxs, hs⟩ := exists_between hc
    have ho : IsOpen {y | wordCost 5 w y < s} :=
      isOpen_lt (lipschitzWith_wordCost 5 w).continuous continuous_const
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hxs), s, hs,
      fun _ hy ↦ ⟨w, hw, hg, le_of_lt hy⟩⟩

end TDCSG.Five.Label

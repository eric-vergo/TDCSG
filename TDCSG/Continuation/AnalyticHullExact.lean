/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.AnalyticHullDensity
public import TDCSG.Continuation.AttainmentRecenter
import TDCSG.Continuation.AttainmentUpper

/-!
# Exact analytic hull above the inner radius

The domains in the hull are determined by the two endpoints and global
representability, with the empty word allowed everywhere.
-/

public section

open Metric TDCSG.Supercritical TDCSG.Family
open scoped Real

namespace TDCSG.Continuation

variable {n : ℕ} {r : ℝ} {x : ℂ} {g : ℂ → ℂ}

/-- Analytic extension realizes every represented motion with interior endpoints. -/
theorem hull_of_endpoints (hn : n = 5 ∨ 7 ≤ n) (hr : (Real.cos (π / n))⁻¹ < r)
    (hg : ∃ w, globalWord n w = g) (hx : x ∈ openUnion r) (hy : g x ∈ openUnion r) :
    Hull n r g x := by
  have hr' := one_lt_of_inner_lt (by omega) hr
  let δ := (r - 1) / 7
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨v, hv, hb, ht⟩ := hull_small_translations hn hr hδ (by unfold δ; linarith)
  obtain ⟨s, hs, hs'⟩ := hull_near_zero hn hr hx hδ
  obtain ⟨t, ht', ht''⟩ := hull_near_zero hn hr hy hδ
  have hsub {z u : ℂ} (h : Hull n r (fun w ↦ w + u) z) :
      Hull n r (fun w ↦ w - u) (z + u) :=
    h.inv (fun _ ↦ add_sub_cancel_right _ _) (fun _ ↦ sub_add_cancel _ _)
  have hd : RecenterRules n r (fun f ↦ {z | Hull n r f z}) := by
    refine ⟨Hull.strict, Hull.trans, ?_⟩
    intro z u h
    simpa using hsub h
  have hw : ∃ w, globalWord n w = (fun z ↦ g (z - s) + t) := by
    obtain ⟨a, ha⟩ := (hsub hs).word
    obtain ⟨w, hw⟩ := hg
    obtain ⟨b, hb⟩ := ht'.word
    refine ⟨a ++ w ++ b, ?_⟩
    funext z
    rw [globalWord_append, globalWord_append, ha, hw, hb]
  have hmid : Hull n r (fun z ↦ g (z - s) + t) (x + s) :=
    hd.of_small_endpoints (by omega) hδ (by unfold δ; linarith)
      (norm_pos_iff.mpr hv) hb ht hw hs'.le (by simpa using ht''.le)
  have he := hs.trans hmid
  simp only [Function.comp_def, add_sub_cancel_right] at he
  simpa only [Function.comp_def, add_sub_cancel_right] using he.trans (hsub ht')

theorem Hull.endpoints (h : Hull n r g x) (hne : g ≠ id) :
    x ∈ openUnion r ∧ g x ∈ openUnion r := by
  induction h with
  | strict h =>
    obtain ⟨s, hs, ha⟩ := h
    have hsub : closedUnion s ⊆ openUnion r :=
      Set.union_subset_union (closedBall_subset_ball hs) (closedBall_subset_ball hs)
    exact ⟨hsub (ha.endpoints hne).1, hsub (ha.endpoints hne).2⟩
  | @trans a b z _ _ ih ih' =>
    by_cases ha : a = id
    · subst a
      exact ih' hne
    by_cases hb : b = id
    · subst b
      exact ih ha
    exact ⟨(ih ha).1, (ih' hb).2⟩
  | @inv a b z _ hl _ ih =>
    have ha : a ≠ id := by
      rintro rfl
      exact hne (funext hl)
    exact ⟨(ih ha).2, by rw [hl z]; exact (ih ha).1⟩
  | extend _ _ _ hu _ hy _ => exact hu hy

/-- An exact description including the empty word and unrepresented labels. -/
theorem hull_iff (hn : n = 5 ∨ 7 ≤ n) (hr : (Real.cos (π / n))⁻¹ < r) :
    Hull n r g x ↔ g = id ∨ (∃ w, globalWord n w = g) ∧
      x ∈ openUnion r ∧ g x ∈ openUnion r := by
  constructor
  · intro h
    exact or_iff_not_imp_left.mpr fun hne ↦ ⟨h.word, h.endpoints hne⟩
  · rintro (rfl | ⟨hg, hx, hy⟩)
    · exact .strict ⟨r - 1, by linarith, [], rfl, trivial⟩
    · exact hull_of_endpoints hn hr hg hx hy

end TDCSG.Continuation

end

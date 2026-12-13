/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.RecordRay

/-!
# Unbounded record circles in a fixed exterior action

For any physical word, distance bound, and finite count, there is a literal
extension with the same action and at least that many distinct exposed prefix
circles lying outside the bound. The extension is all active at a common input.
-/

@[expose] public section

open Metric Set TDCSG.Family

namespace TDCSG.Exterior

variable {n : ℕ} {r : ℝ}

/-- Visibly discontinuous prefix tests of one literal word. -/
def WordCuts (n : ℕ) (r : ℝ) (w : List Letter) : Set ℂ :=
  Cuts n r fun _ ↦ w

theorem wordCuts_subset_walls (w : List Letter) : WordCuts n r w ⊆ walls n w := by
  rintro c ⟨_, u, l, v, x, he, hc, -⟩
  exact ⟨u, l, v, he, hc⟩

theorem wordCuts_mono {u v : List Letter} (h : u <+: v) :
    WordCuts n r u ⊆ WordCuts n r v := by
  obtain ⟨t, rfl⟩ := h
  rintro c ⟨k, a, l, b, x, rfl, hc, ha, hd, hdisc⟩
  exact ⟨k, a, l, b ++ t, x, by simp, hc, ha, hd, hdisc⟩

private theorem first_above (B : ℝ) {u : List Letter} (c : ℂ)
    (hc : c ∈ walls n u) (hB : B < ‖c‖) :
    ∃ p l q, u = p ++ l :: q ∧ B < ‖pull n p l‖ ∧ ∀ d ∈ walls n p, ‖d‖ ≤ B := by
  induction u using List.reverseRecOn generalizing c with
  | nil => simp at hc
  | append_singleton u l ih =>
    by_cases h : ∀ d ∈ walls n u, ‖d‖ ≤ B
    · rw [walls_snoc] at hc
      rcases hc with rfl | hc
      · exact ⟨u, l, [], rfl, hB, h⟩
      · exact (hB.not_ge (h c hc)).elim
    · push Not at h
      obtain ⟨d, hd, hd'⟩ := h
      obtain ⟨p, i, q, rfl, hi, hp⟩ := ih d hd hd'
      exact ⟨p, i, q ++ [l], by simp, hi, hp⟩

private theorem new_far_cut (hn : 1 < n) (hr : 0 < r) (u : List Letter) (B : ℝ) :
    ∃ t c, c ∈ WordCuts n r (u ++ t) ∧ c ∉ walls n u ∧ B + r < ‖c‖ := by
  obtain ⟨M, hM⟩ := ((finite_walls n u).image (‖·‖)).bddAbove
  let U := max 0 (max (B + r) M)
  obtain ⟨k, hk⟩ := ray_unbounded hn u U
  let t := rayWord n k ++ [Letter.a]
  have hm : pull n (u ++ rayWord n k) .a ∈ walls n (u ++ t) :=
    ⟨_, .a, [], by simp [t, List.append_assoc], rfl⟩
  obtain ⟨p, l, q, he, hfar, hprev⟩ := first_above U _ hm hk
  have hU : 0 ≤ U := le_max_left ..
  obtain ⟨x, hx, hc, -⟩ := record_contact hr (hU.trans_lt hfar)
    (fun d hd ↦ (hprev d hd).trans_lt hfar)
  refine ⟨t, pull n p l, ⟨0, p, l, q, x, he, rfl, hx, hc, discontinuous_snoc hn hr hx hc⟩,
    ?_, ?_⟩
  · intro hm
    exact hfar.not_ge ((hM (mem_image_of_mem _ hm)).trans
      ((le_max_right (B + r) M).trans (le_max_right 0 _)))
  · exact ((le_max_left (B + r) M).trans (le_max_right 0 _)).trans_lt hfar

private theorem many_far_cuts (hn : 1 < n) (hr : 0 < r) (p : List Letter) (B : ℝ) (m : ℕ) :
    ∃ (w : List Letter) (S : Finset ℂ), S.card = m ∧
      ∀ c ∈ S, c ∈ WordCuts n r (p ++ w) ∧ B + r < ‖c‖ := by
  classical
  induction m with
  | zero => exact ⟨[], ∅, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨w, S, hS, hcut⟩ := ih
    obtain ⟨t, c, hc, hnew, hfar⟩ := new_far_cut hn hr (p ++ w) B
    have hnS : c ∉ S := fun h ↦ hnew (wordCuts_subset_walls _ (hcut c h).1)
    refine ⟨w ++ t, insert c S, by rw [Finset.card_insert_of_notMem hnS, hS], ?_⟩
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact ⟨by simpa only [List.append_assoc] using hc, hfar⟩
    · have h := hcut d hd
      refine ⟨wordCuts_mono ?_ h.1, h.2⟩
      exact ⟨t, List.append_assoc ..⟩

/-- Arbitrarily many far exposed circles coexist with the original action and a single
all-active input. Every point of each indicated sphere is beyond the prescribed bound. -/
theorem far_record_excursion (hn : 1 < n) (hr : 0 < r) (p : List Letter) (B : ℝ) (m : ℕ) :
    ∃ (w : List Letter) (S : Finset ℂ), run n r (excursion p w) = run n r p ∧
      (∃ x, Active n r (excursion p w) x) ∧ S.card = m ∧
      ∀ c ∈ S, c ∈ WordCuts n r (excursion p w) ∧
        ∀ z ∈ sphere c r, B < ‖z‖ := by
  obtain ⟨w, S, hS, hcut⟩ := many_far_cuts hn hr p B m
  obtain ⟨R, hR⟩ := active_excursion n r p w
  let x : ℂ := ↑(max R 0 + 1)
  have hx : R < ‖x‖ := by
    dsimp [x]
    rw [Complex.norm_of_nonneg (by positivity)]
    linarith [le_max_left R 0]
  refine ⟨w, S, run_excursion .., ⟨x, hR x hx⟩, hS, fun c hc ↦ ?_⟩
  obtain ⟨h, hfar⟩ := hcut c hc
  refine ⟨wordCuts_mono (test_prefix_excursion p w) h, fun z hz ↦ ?_⟩
  have ht := norm_sub_norm_le c z
  rw [norm_sub_rev, ← dist_eq_norm, mem_sphere.mp hz] at ht
  linarith

end TDCSG.Exterior

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-!
# Independent controls for mixed phase samples
-/

open Polynomial Finset

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
namespace PhaseDistance.Review

/-- The same coefficient can change by any nonzero field element in every
neighborhood of every attainable reading of a single mixed mask. -/
theorem arbitrary_jump :
    ∃ S ⊆ times, S.card = 10 ∧ (∃ t ∈ S, t % 3 = 1) ∧ (∃ t ∈ S, t % 3 = 2) ∧
      ∃ k : Fin 9, k.val ≠ 0 ∧ ∀ p : E[X], Valid 8 p → ∀ c : E, c ≠ 0 → ∀ ε : ℝ, 0 < ε →
        ∃ q : E[X], Valid 8 q ∧ q.coeff k.val - p.coeff k.val = c ∧
          (∀ t ∈ S, ‖sample 512 (mapped q) (t : ℤ) - sample 512 (mapped p) (t : ℤ)‖ < ε) ∧
          ∃ t ∈ S, sample 512 (mapped q) (t : ℤ) ≠ sample 512 (mapped p) (t : ℤ) := by
  obtain ⟨S, hS, hcard, h₁, h₂, hinj, k, hk, h⟩ := exact_recovery_without_stability
  refine ⟨S, hS, hcard, h₁, h₂, k, hk, ?_⟩
  intro p hp c hc ε hε
  have hpos : 0 < ‖algebraMap E ℂ c‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff _ (algebraMap E ℂ).injective).mpr hc)
  obtain ⟨v, hv, hvk, hsmall⟩ := h _ (div_pos hε hpos)
  let q := C c * v + p
  have hcv : Valid 8 (C c * v) :=
    ⟨by simp [hv.1], (natDegree_C_mul_le _ _).trans hv.2⟩
  have hq : Valid 8 q :=
    ⟨by simp [q, hv.1, hp.1], (natDegree_add_le _ _).trans (max_le hcv.2 hp.2)⟩
  have hjump : q.coeff k.val - p.coeff k.val = c := by simp [q, hvk]
  refine ⟨q, hq, hjump, ?_, ?_⟩
  · intro t ht
    have hmap (w : E[X]) (hw : Valid 8 w) : Valid 8 (mapped w) :=
      ⟨by simp [hw.1], natDegree_map_le.trans hw.2⟩
    have hscale : sample 512 (mapped (C c * v)) t =
        algebraMap E ℂ c * sample 512 (mapped v) t := by
      rw [sample_at_cap (hmap _ hcv), sample_at_cap (hmap _ hv)]
      simp only [mapped, Polynomial.map_mul, map_C, coeff_C_mul, mul_assoc]
      rw [← mul_sum, mul_div_assoc]
    rw [← sample_sub, mapped, mapped, ← Polynomial.map_sub, show q - p = C c * v by
      simp [q], ← mapped, hscale, norm_mul, mul_comm]
    exact (lt_div_iff₀ hpos).mp (hsmall t ht)
  · by_contra! he
    have heq : q = p := hinj hq hp he
    rw [heq, sub_self] at hjump
    exact hc hjump.symm

/-- Four isolated starts and the last three entries in each of the two final rows. -/
def mask : Finset ℕ := {1, 2, 4, 5, 16, 25, 34, 17, 26, 35}

/-- On this incomplete mask the field result is exact and the four nonperiodic
coefficients satisfy a two-input perturbation bound even over the complex numbers. -/
theorem last_two_rows :
    mask ⊆ times ∧ mask.card = 10 ∧
      (∀ s ∈ starts, ∃ j : Fin 4, s + 9 * j.val ∉ mask) ∧
      (∀ p q : E[X], Valid 8 p → Valid 8 q →
        (∀ t ∈ mask, sample 512 (mapped p) (t : ℤ) = sample 512 (mapped q) (t : ℤ)) → p = q) ∧
      ∀ p q : ℂ[X], Valid 8 p → Valid 8 q → ∀ δ : ℝ, 0 ≤ δ →
        (∀ t ∈ mask, ‖sample 512 p (t : ℤ) - sample 512 q (t : ℤ)‖ ≤ δ) →
        ∀ j, ‖p.coeff (oddIndices j) - q.coeff (oddIndices j)‖ ≤ 768000 * Real.log 512 * δ := by
  have hS : mask ⊆ times := by decide
  refine ⟨hS, by decide, by decide, ?_, ?_⟩
  · exact fun _ _ hp hq ↦ recover_of_ten_mixed hS (by decide)
      ⟨1, by decide, by decide⟩ ⟨2, by decide, by decide⟩ hp hq
  intro p q hp hq δ hδ hsmall j
  have hv : Valid 8 (p - q) :=
    ⟨by simp [hp.1, hq.1], (natDegree_sub_le _ _).trans (max_le hp.2 hq.2)⟩
  have hm (i : Fin 4) : (pairTimes (![27, 28, 33, 34] i)).1.val ∈ mask ∧
      (pairTimes (![27, 28, 33, 34] i)).2.val ∈ mask :=
    (by decide : ∀ i : Fin 4, (pairTimes (![27, 28, 33, 34] i)).1.val ∈ mask ∧
      (pairTimes (![27, 28, 33, 34] i)).2.val ∈ mask) i
  rw [← coeff_sub]
  refine nonperiodic_coeff_bound hv (by decide) (by decide) (by decide)
    (by decide : GoodEdges 27 28 33 34) hδ ?_ j
  intro i
  rw [sample_sub, sample_sub]
  exact ⟨hsmall _ (hm i).1, hsmall _ (hm i).2⟩

/-- The first two Hamming weights above the minimum are impossible. -/
theorem distance_gap :
    ∀ p q : E[X], Valid 8 p → Valid 8 q → p ≠ q →
      sampleDistance p q = 12 ∨ 15 ≤ sampleDistance p q := by
  classical
  intro p q hp hq hne
  by_cases hd : 15 ≤ sampleDistance p q
  · exact Or.inr hd
  left
  let S := times.filter fun t : ℕ ↦ sample 512 (mapped p) t = sample 512 (mapped q) t
  have hS : S ⊆ times := filter_subset _ _
  have hcard : 10 ≤ S.card := by
    have h := card_filter_add_card_filter_not
      (s := times) (fun t : ℕ ↦ sample 512 (mapped p) t = sample 512 (mapped q) t)
    change S.card + sampleDistance p q = times.card at h
    rw [show times.card = 24 by decide] at h
    omega
  have hagree (t : ℕ) (ht : t ∈ S) :
      sample 512 (mapped p) t = sample 512 (mapped q) t := (mem_filter.mp ht).2
  have hclass : ∃ R ⊆ starts, R.card = 3 ∧ ∀ t ∈ S, t % 9 ∈ R := by
    by_cases h₁ : ∃ t ∈ S, t % 3 = 1
    · refine ⟨{1, 4, 7}, by decide, by decide, ?_⟩
      intro t ht
      have hm := (mem_filter.mp (hS ht)).2
      have hn : t % 3 ≠ 2 := fun h ↦ hne
        (recover_of_ten_mixed hS hcard h₁ ⟨t, ht, h⟩ hp hq hagree)
      simp only [mem_insert, mem_singleton]
      omega
    · refine ⟨{2, 5, 8}, by decide, by decide, ?_⟩
      intro t ht
      have hm := (mem_filter.mp (hS ht)).2
      have hn : t % 3 ≠ 1 := fun h ↦ h₁ ⟨t, ht, h⟩
      simp only [mem_insert, mem_singleton]
      omega
  obtain ⟨R, hR, hcardR, hmap⟩ := hclass
  obtain ⟨s, hs, hrow⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun t : ℕ ↦ t % 9) (n := 3) hmap (by omega)
  have hfull : S.filter (· % 9 = s) = times.filter (· % 9 = s) := by
    have h := (by decide : ∀ s ∈ starts, (times.filter (· % 9 = s)).card = 4) s (hR hs)
    exact eq_of_subset_of_card_le (filter_subset_filter _ hS) (by omega)
  obtain ⟨c, he, hc⟩ := whole_row_dichotomy hp hq (hR hs) (fun j ↦ by
    have hm := (by decide : ∀ s ∈ starts, ∀ j : Fin 4,
      s + 9 * j.val ∈ times.filter (· % 9 = s)) s (hR hs) j
    rw [← hfull] at hm
    exact_mod_cast hagree _ (mem_filter.mp hm).1)
  have hn : c ≠ 0 := fun h ↦ hne (sub_eq_zero.mp (by simpa [h] using he))
  simpa [hn] using hc

#print axioms distance_gap
#print axioms arbitrary_jump
#print axioms last_two_rows
#print axioms sample_distance_eq_twelve_iff
#print axioms twelve_survivors_ambiguous_iff
#print axioms determinant_coordinate_bound
#print axioms exact_determinant_bound
#print axioms exists_four_good_edges
#print axioms exact_recovery_without_stability

end PhaseDistance.Review
end TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512

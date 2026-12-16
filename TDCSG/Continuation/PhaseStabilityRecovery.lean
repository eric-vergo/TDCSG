/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.PhaseStabilityRows

/-!
# A uniform inverse bound for base-512 masks
-/

@[expose] public section

open Polynomial Finset

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
namespace PhaseStability

open PhaseDistance

noncomputable section

private theorem other_pair {S : Finset ℕ} (hS : S ⊆ times) (hc : 10 ≤ S.card)
    {s : ℕ} (hs : s ∈ starts) :
    ∃ u ∈ S, ∃ v ∈ S, u < v ∧ u % 9 = v % 9 ∧ s ≠ u % 9 := by
  let T := S.filter fun t ↦ ¬ t % 9 = s
  have ha : (S.filter fun t ↦ t % 9 = s).card ≤ 4 := by
    apply le_trans (card_le_card (filter_subset_filter (fun t ↦ t % 9 = s) hS))
    exact (by decide : ∀ j ∈ starts, (times.filter fun t ↦ t % 9 = j).card ≤ 4) s hs
  have hb : (starts.erase s).card < T.card := by
    rw [card_erase_of_mem hs, show starts.card = 6 by decide]
    have he := card_filter_add_card_filter_not (s := S) fun t ↦ t % 9 = s
    dsimp [T]
    omega
  have hf : Set.MapsTo (fun t ↦ t % 9) (↑T : Set ℕ) (↑(starts.erase s) : Set ℕ) := by
    intro t ht
    obtain ⟨ht', hn⟩ := mem_filter.mp ht
    exact mem_erase.mpr ⟨hn, (by decide : ∀ w ∈ times, w % 9 ∈ starts) t (hS ht')⟩
  obtain ⟨u, hu, v, hv, hn, hm⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hb hf
  obtain ⟨hu', hsu⟩ := mem_filter.mp hu
  obtain ⟨hv', hsv⟩ := mem_filter.mp hv
  rcases lt_or_gt_of_ne hn with h | h
  · exact ⟨u, hu', v, hv', h, hm, Ne.symm hsu⟩
  · exact ⟨v, hv', u, hu', h, hm.symm, Ne.symm hsv⟩

/-- Ten readings suffice to bound the nonperiodic coefficients even on unstable masks. -/
theorem odd_bound_of_ten {S : Finset ℕ} (hS : S ⊆ times) (hc : 10 ≤ S.card)
    {p : ℂ[X]} (hp : Valid 8 p) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ t ∈ S, ‖sample 512 p t‖ ≤ δ) : OddBound p (768000 * Real.log 512 * δ) := by
  let T := (univ : Finset (Fin 36)).filter fun t ↦ t.val ∈ S
  have hT (t : Fin 36) (ht : t ∈ T) : t.val ∈ S := (mem_filter.mp ht).2
  have hcard : 10 ≤ T.card := by
    apply hc.trans
    apply le_trans _ (card_image_le (s := T) (f := Fin.val))
    apply card_le_card
    intro t ht
    have hl := mem_range.mp (mem_filter.mp (hS ht)).1
    exact mem_image.mpr ⟨⟨t, hl⟩, mem_filter.mpr ⟨mem_univ _, ht⟩, rfl⟩
  by_cases hw : ∃ s ∈ starts, ∀ k : Fin 4, ∃ v ∈ T, v.val = s + 9 * k.val
  · obtain ⟨s, hs, hrow⟩ := hw
    obtain ⟨u, hu, v, hv, huv, hm, hn⟩ := other_pair hS hc hs
    have hs' := (by decide : ∀ j ∈ starts, j < 9) s hs
    apply row_pair_bound hp hδ hs' (mem_range.mp (mem_filter.mp (hS hv)).1) huv hm hn _
      (h u hu) (h v hv)
    intro k
    obtain ⟨t, ht, he⟩ := hrow k
    exact h _ (he ▸ hT t ht)
  obtain ⟨a, b, c, d, hab, hbc, hcd, he, hm⟩ :=
    exists_four_good_edges (fun t ht ↦ hS (hT t ht)) hcard
      (fun s hs hs' ↦ hw ⟨s, hs, hs'⟩)
  have hb := nonperiodic_coeff_bound hp hab hbc hcd he hδ
    (fun i ↦ ⟨h _ (hT _ (hm i).1), h _ (hT _ (hm i).2)⟩)
  exact ⟨hb 0, hb 1, hb 2, hb 3⟩

private theorem cubic_bound {p : ℂ[X]} (hp : Valid 8 p) {t : ℕ} {δ : ℝ}
    (h : ‖sample 512 p t‖ ≤ δ) (hb : OddBound p (768000 * Real.log 512 * δ)) :
    ‖cubic p (t % 9)‖ ≤ 3072001 * (Real.log 512 * δ) := by
  obtain ⟨h3, h5, h6, h7⟩ := hb
  rw [show cubic p (t % 9) = sample 512 p t * Real.log 512 - p.coeff 7 * node 512 7 ^ t -
      p.coeff 5 * node 512 5 ^ t - linear p (t % 9) * node 512 3 ^ t by
    rw [scaled_sample hp rfl, add_sub_cancel_right, add_sub_cancel_right, add_sub_cancel_right]]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) le_rfl).trans
  apply (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl).trans
  rw [norm_mul (p.coeff 7), norm_mul (p.coeff 5), norm_mul (linear _ _),
    unit_node, unit_node, unit_node, linear]
  have ha := norm_add_le (p.coeff 3) (p.coeff 6 * root 2 9 (t % 9))
  rw [norm_mul, unit_phase] at ha
  linarith only [h3, h5, h6, h7, ha, scaled_bound h]

/-- Once the nonperiodic coefficients are bounded, four occupied rows suffice. -/
theorem bound_of_odd {S : Finset ℕ} (hr : 4 ≤ (phases S).card)
    {p : ℂ[X]} (hp : Valid 8 p) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ t ∈ S, ‖sample 512 p t‖ ≤ δ) (hb : OddBound p (768000 * Real.log 512 * δ))
    (i : ℕ) : ‖p.coeff i‖ ≤ 54000000000 * Real.log 512 * δ := by
  obtain ⟨Q, hQ, hc⟩ := exists_subset_card_eq hr
  let f := Q.orderEmbOfFin hc
  have hf (i : Fin 4) : f i ∈ phases S := hQ (orderEmbOfFin_mem _ _ _)
  have hl (i : Fin 4) : f i < 9 := by
    obtain ⟨t, _, ht⟩ := mem_image.mp (hf i)
    rw [← ht]
    exact Nat.mod_lt _ (by decide)
  let x : Fin 4 → ℂ := fun i ↦ root 2 9 (f i)
  let A := Matrix.vandermonde x
  let v : Fin 4 → ℂ := ![p.coeff 1, p.coeff 2, p.coeff 4, p.coeff 8]
  have hu (j k) : ‖A j k‖ ≤ 1 := by
    simp only [A, x, Matrix.vandermonde_apply, norm_pow, unit_phase, one_pow, le_refl]
  have ha (j : Fin 4) : ‖A.mulVec v j‖ ≤ 3072001 * (Real.log 512 * δ) := by
    have he : A.mulVec v j = cubic p (f j) := by
      simp [A, v, x, Matrix.mulVec, dotProduct, Fin.sum_univ_four, cubic, mul_comm]
    obtain ⟨t, ht, hm⟩ := mem_image.mp (hf j)
    rw [he, ← hm]
    exact cubic_bound hp (h t ht) hb
  have hd : (1 / 3 : ℝ) ^ 6 ≤ ‖A.det‖ := vandermonde_bound (by norm_num)
    (fun j k hjk ↦ phase_gap (hl k) (hl j) (f.strictMono hjk).ne')
  have hL := mul_nonneg log_pos.le hδ
  have hv (k : Fin 4) : ‖v k‖ ≤ 54000000000 * Real.log 512 * δ := by
    linarith only [cramer_bound A v hu ha k, mul_le_mul_of_nonneg_right hd (norm_nonneg (v k)), hL]
  have he : 768000 * Real.log 512 * δ ≤ 54000000000 * Real.log 512 * δ := by linarith only [hL]
  have hz : (0 : ℝ) ≤ 54000000000 * Real.log 512 * δ := by linarith only [hL]
  by_cases hi : 8 < i
  · rwa [coeff_eq_zero_of_natDegree_lt (hp.2.trans_lt hi), norm_zero]
  obtain ⟨h3, h5, h6, h7⟩ := hb
  interval_cases i
  · rwa [hp.1, norm_zero]
  · exact hv 0
  · exact hv 1
  · exact h3.trans he
  · exact hv 2
  · exact h5.trans he
  · exact h6.trans he
  · exact h7.trans he
  · exact hv 3

/-- Explicit uniform coefficient error under a fixed mask and pairwise sample error. -/
theorem coefficient_bound {S : Finset ℕ} (hS : S ⊆ times) (hc : 10 ≤ S.card)
    (hr : 4 ≤ (phases S).card) {p q : ℂ[X]} (hp : Valid 8 p) (hq : Valid 8 q)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ t ∈ S, ‖sample 512 p t - sample 512 q t‖ ≤ δ)
    (i : ℕ) : ‖p.coeff i - q.coeff i‖ ≤ 54000000000 * Real.log 512 * δ := by
  have hd : Valid 8 (p - q) :=
    ⟨by simp [hp.1, hq.1], (natDegree_sub_le _ _).trans (max_le hp.2 hq.2)⟩
  have he (t) (ht : t ∈ S) : ‖sample 512 (p - q) t‖ ≤ δ := by
    rw [sample_sub]
    exact h t ht
  rw [← coeff_sub]
  exact bound_of_odd hr hd hδ he (odd_bound_of_ten hS hc hd hδ he) i


end
end PhaseStability
end TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512

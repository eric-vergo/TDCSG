/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SparsePowerLocal

/-!
# Sharp upper powers for a fixed set of integer taps

The support condition is closed on tuples of normalized factors.
Compactness therefore makes the local bound uniform in the weights.
-/

open Polynomial Finset Filter Topology

namespace TDCSG.Walls.SparsePower

noncomputable section

variable {D m : ℕ} {p : ℂ[X]} {K : ℝ}

private theorem rescale {r : ℂ} (hr : r ≠ 0) (h : Estimate m K p) :
    Estimate m (K / ‖r‖) (C r * p) := by
  intro d hd f M ε hf hm he x
  rw [div_mul_eq_mul_div, mul_div_assoc]
  refine h d hd _ _ _ hf hm ?_ x
  intro z
  specialize he z
  rw [act_mul, act_C, norm_mul] at he
  exact (le_div_iff₀' (norm_pos_iff.mpr hr)).mpr he

/-- With fixed coefficients, only high-order zeros on the unit circle obstruct the bound. -/
public theorem fixed_upper (hm : 0 < m) (hp : ∀ z : ℂ, ‖z‖ = 1 → ¬ (X - C z) ^ m ∣ p) :
    ∃ K : ℝ, 0 < K ∧ Estimate m K p := by
  have hn : p ≠ 0 := fun h ↦ hp 1 norm_one (h ▸ dvd_zero _)
  obtain ⟨r, u, hr, he⟩ := factors hn le_rfl
  rw [he] at hp ⊢
  obtain ⟨K, hK, hl⟩ := neighborhood (t := univ) (u := u) hm
    (fun z hz hd ↦ hp z hz (dvd_mul_of_dvd_right hd _))
  exact ⟨_, div_pos hK (norm_pos_iff.mpr hr), rescale hr hl.self_of_nhds⟩

/-- Compact sets of factorizations avoiding an order-`m` unit zero
have a common constant. -/
public theorem compact_upper (hm : 0 < m) {S : Set (Fin D → Factor)} (hs : IsCompact S)
    (h : ∀ u ∈ S, ∀ z : ℂ, ‖z‖ = 1 → ¬ (X - C z) ^ m ∣ block univ u) :
    ∃ K : ℝ, 0 < K ∧ ∀ u ∈ S, Estimate m K (block univ u) := by
  refine hs.induction_on (p := fun T ↦ ∃ K : ℝ, 0 < K ∧ ∀ u ∈ T,
    Estimate m K (block univ u)) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro _ _ ht ⟨K, hk, he⟩
    exact ⟨K, hk, fun u hu ↦ he u (ht hu)⟩
  · rintro _ _ ⟨K, hk, he⟩ ⟨L, hl, hf⟩
    refine ⟨max K L, by positivity, fun u hu ↦ ?_⟩
    rcases hu with hu | hu
    · exact (he u hu).mono (le_max_left ..)
    · exact (hf u hu).mono (le_max_right ..)
  · intro u hu
    obtain ⟨K, hk, he⟩ := neighborhood hm (h u hu)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds he, K, hk, fun _ hv ↦ hv⟩

private theorem sparse (s : Finset ℕ) (hs : s.Nonempty) (D : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : Fin D → Factor, (block univ u).support ⊆ s →
      Estimate s.card K (block univ u) := by
  let S := {u : Fin D → Factor | ∀ i : ℕ, i ∉ s → (block univ u).coeff i = 0}
  have hc : IsClosed S := by
    unfold S
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq (block_continuous univ i) continuous_const
  have h (u : Fin D → Factor) : u ∈ S ↔ (block univ u).support ⊆ s := by
    simp only [S, Set.mem_ofPred_eq, ← notMem_support_iff]
    exact ⟨fun ha i hi ↦ by_contra fun he ↦ ha i he hi, fun ht i hi hj ↦ hi (ht hj)⟩
  obtain ⟨K, hk, he⟩ := compact_upper (card_pos.mpr hs) hc.isCompact fun u hu _ hz ↦
    no_power (block_ne _ _) ((h u).mp hu) (norm_ne_zero_iff.mp (hz ▸ one_ne_zero))
  exact ⟨K, hk, fun u hu ↦ he u ((h u).mpr hu)⟩

private theorem uniform (s : Finset ℕ) (hs : s.Nonempty) :
    ∃ K : ℝ, 0 < K ∧ ∀ b ∈ s, ∀ p : ℂ[X], p.support ⊆ s → p.coeff b ≠ 0 →
      ∃ L : ℝ, 0 < L ∧ Estimate s.card L p ∧ ‖p.coeff b‖ * L ≤ K := by
  let D := s.sup id
  obtain ⟨K, hk, he⟩ := sparse s hs D
  let g (u : Fin D → Factor) := ∑ b ∈ s, ‖(block univ u).coeff b‖
  have hg : Continuous g := continuous_finsetSum s fun b _ ↦ (block_continuous univ b).norm
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hg.continuousOn
  refine ⟨max B 1 * K, by positivity, ?_⟩
  intro b hb p hp hc
  have hn : p ≠ 0 := support_nonempty.mp ⟨b, mem_support_iff.mpr hc⟩
  have hd : p.natDegree ≤ D := le_sup (f := id) (hp (natDegree_mem_support_of_ne_zero hn))
  obtain ⟨r, u, hr, hu⟩ := factors hn hd
  rw [hu] at hp ⊢
  have hq : (block univ u).support ⊆ s := by
    intro i hi
    apply hp
    rw [mem_support_iff, coeff_C_mul]
    exact mul_ne_zero hr (mem_support_iff.mp hi)
  refine ⟨_, div_pos hk (norm_pos_iff.mpr hr), rescale hr (he u hq), ?_⟩
  rw [coeff_C_mul, norm_mul, mul_div_assoc', mul_assoc, mul_div_cancel_left₀ _
    (norm_ne_zero_iff.mpr hr)]
  have hle : ‖(block univ u).coeff b‖ ≤ g u := single_le_sum (fun _ _ ↦ norm_nonneg _) hb
  exact mul_le_mul_of_nonneg_right
    ((hle.trans (hB ⟨u, Set.mem_univ _, rfl⟩)).trans (le_max_left ..)) hk.le

/-- Every fixed sparse integer pattern admits power equal to its number of slots,
uniformly over all complex weights, offsets and nonzero steps. -/
public theorem bound (s : Finset ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ b ∈ s, ∀ a d : ℂ, d ≠ 0 →
      MaskPower.Control (s.image fun j : ℕ ↦ a + j * d) (a + b * d) s.card K := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨K, hk, he⟩ := uniform s hs
  refine ⟨K, hk, ?_⟩
  intro b hb a d hd w f M ε hf hm h x
  have hM := (tsum_nonneg fun x ↦ norm_nonneg (f x)).trans hm
  have hε := (norm_nonneg _).trans (h 0)
  by_cases hz : w (a + b * d) = 0
  · rw [hz, norm_zero, zero_mul]
    positivity
  let P := ∑ j ∈ s, monomial j (w (a + j * d))
  have hc (i : ℕ) : P.coeff i = if i ∈ s then w (a + i * d) else 0 := by
    simp [P, coeff_monomial, Finsupp.single_apply]
  have hp : P.support ⊆ s := by
    intro i hi
    by_contra hn
    exact mem_support_iff.mp hi (by rw [hc, ite_eq_right hn])
  have hb' := hc b
  rw [ite_eq_left hb] at hb'
  obtain ⟨L, _, hl, hle⟩ := he b hb P hp (hb'.trans_ne hz)
  have hr (z) : ‖act d P f z‖ ≤ ε := by
    have hi : Function.Injective (fun i : ℕ ↦ a + i * d) := fun _ _ e ↦
      Nat.cast_injective (mul_right_cancel₀ hd (add_left_cancel e))
    simpa only [MaskPower.mask, sum_image hi.injOn, add_sub_add_left_eq_sub, P, act_sum,
      act_monomial] using h (a + z)
  rw [← hb']
  apply (mul_le_mul_of_nonneg_left (hl d hd f M ε hf hm hr x) (norm_nonneg _)).trans
  rw [← mul_assoc, ← mul_assoc]
  gcongr

end

end TDCSG.Walls.SparsePower

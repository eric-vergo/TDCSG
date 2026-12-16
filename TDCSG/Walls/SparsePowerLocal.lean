/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SparsePowerStep

/-!
# Local estimates near a given factorization

Induct on the number of factors without changing the target power. Only
a repeated unit root can obstruct both ways of removing one factor.
-/

open Polynomial Finset Filter Topology

namespace TDCSG.Walls.SparsePower

noncomputable section

variable {D m : ℕ} {t : Finset (Fin D)} {u : Fin D → Factor}

private theorem short (ht : t.card < m) (u : Fin D → Factor) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ v in 𝓝 u, Estimate m K (block t v) := by
  let b : Fin m := ⟨(block t u).natDegree, (block_degree t u).trans_lt ht⟩
  have hb : (block t u).coeff b.val ≠ 0 := leadingCoeff_ne_zero.mpr (block_ne t u)
  obtain ⟨δ, hδ, h⟩ := exists_between (norm_pos_iff.mpr hb)
  refine ⟨m * ((m - 1).choose b.val : ℝ) / δ, ?_, ?_⟩
  · have hpos := Nat.choose_pos (show b.val ≤ m - 1 by omega)
    have hm : 0 < m := by omega
    positivity
  filter_upwards [(block_continuous t b.val).norm.continuousAt.eventually
    (lt_mem_nhds h)] with v hv
  change δ < ‖(block t v).coeff b.val‖ at hv
  intro d hd f M ε hf hm he x
  let w (i : Fin m) := (block t v).coeff i.val
  have H : ∀ z, ‖∑ i, w i * f (z - (0 + i.val * d))‖ ≤ ε := by
    intro z
    specialize he z
    rw [act_eq_sum] at he
    simp only [w, zero_add, Fin.sum_univ_eq_sum_range
      (fun i : ℕ ↦ (block t v).coeff i * f (z - i * d))]
    rw [sum_subset (s₂ := range m) (fun i hi ↦ mem_range.mpr
      ((le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans_lt
        ((block_degree t v).trans_lt ht))) (fun i _ hi ↦ by
          simp [notMem_support_iff.mp hi])] at he
    exact he
  have hr := MaskProgression.plane b (a := 0) (w := w) hd hf hm H x
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm]
  exact (mul_le_mul_of_nonneg_right hv.le (by positivity)).trans hr

private theorem alternative (ht : m ≤ t.card) (hm : 0 < m)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ¬ (X - C z) ^ m ∣ block t u) :
    (∃ i ∈ t, ‖(u i).val.1‖ ≠ ‖(u i).val.2‖) ∨
    ∃ i ∈ t, ∃ j ∈ t, (u i).val.1 * (u j).val.2 - (u j).val.1 * (u i).val.2 ≠ 0 := by
  by_contra! he
  obtain ⟨i, hi⟩ := card_pos.mp (hm.trans_le ht)
  have hu := factor_norm (u i)
  rw [← he.1 i hi, max_self] at hu
  have hn := norm_ne_zero_iff.mp (show ‖(u i).val.1‖ ≠ 0 by rw [hu]; exact one_ne_zero)
  let z := -(u i).val.2 / (u i).val.1
  apply h z (by unfold z; rw [norm_div, norm_neg, ← he.1 i hi, hu, div_one])
  apply (pow_dvd_pow _ ht).trans
  rw [← prod_const]
  apply prod_dvd_prod_of_dvd
  intro j hj
  rw [dvd_iff_isRoot, IsRoot.def, lin, eval_add, eval_mul, eval_C, eval_C, eval_X]
  unfold z
  field_simp
  linear_combination he.2 i hi j hj

/-- The estimate holds in an open neighborhood of this entire factor tuple,
even if nearby products lose sparsity. -/
public theorem neighborhood (hm : 0 < m)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ¬ (X - C z) ^ m ∣ block t u) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ v in 𝓝 u, Estimate m K (block t v) := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases lt_or_ge t.card m with ht | ht
    · exact short ht u
    have aux (i) (hi : i ∈ t) := ih (t.erase i) (erase_ssubset hi)
      (fun z hz hd ↦ h z hz (hd.trans (prod_dvd_prod_of_subset _ _ _ (erase_subset i t))))
    rcases alternative ht hm h with ⟨i, hi, he⟩ | ⟨i, hi, j, hj, he⟩
    · obtain ⟨K, hK, hv⟩ := aux i hi
      let g (v : Fin D → Factor) := |‖(v i).val.1‖ - ‖(v i).val.2‖|
      have hg : Continuous g := by unfold g; fun_prop
      obtain ⟨δ, hδ, hl⟩ := exists_between (show 0 < g u from abs_pos.mpr (sub_ne_zero.mpr he))
      refine ⟨K * 2 ^ (m - 1) / δ ^ m, by positivity, ?_⟩
      filter_upwards [hv, hg.continuousAt.eventually (lt_mem_nhds hl)] with v hq hx
      exact step hδ fun d _ hf x ↦ ⟨i, hi, hq, dominant (v i) (le_of_lt hx) d hf x⟩
    · obtain ⟨K, hK, hv⟩ := aux i hi
      obtain ⟨L, hL, hw⟩ := aux j hj
      let g (v : Fin D → Factor) :=
        ‖(v i).val.1 * (v j).val.2 - (v j).val.1 * (v i).val.2‖
      have hg : Continuous g := by unfold g; fun_prop
      obtain ⟨δ, hδ, hl⟩ := exists_between (show 0 < g u from norm_pos_iff.mpr he)
      refine ⟨max K L * 2 ^ (m - 1) / (δ / 2) ^ m, by positivity, ?_⟩
      filter_upwards [hv, hw, hg.continuousAt.eventually (lt_mem_nhds hl)] with v hq hr hx
      refine step (show 0 < δ / 2 by positivity) fun d f _ x ↦ ?_
      have hd : 2 * (δ / 2) ≤ g v := (mul_div_cancel₀ _ two_ne_zero).le.trans hx.le
      rcases separated (v i) (v j) hd d f x with hy | hy
      · exact ⟨i, hi, hq.mono (le_max_left ..), x, hy⟩
      · exact ⟨j, hj, hr.mono (le_max_right ..), x, hy⟩

end

end TDCSG.Walls.SparsePower

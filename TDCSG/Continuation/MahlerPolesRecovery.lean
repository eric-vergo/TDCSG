/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MahlerPolesNodes
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Recovering chain totals from a consecutive block of residues
-/

@[expose] public section

open Polynomial Filter Set Topology

noncomputable section

namespace TDCSG.Continuation.Mahler.Poles

variable {b : ℕ} {p : ℚ[X]} {k : ℤ} {s : ℂ}

variable {S : Finset ℕ} {m : ℕ} {x : ℝ}

/-- The possible nonzero chain totals can be padded by any finite set of heads. -/
theorem dirichlet_mode_eq_sum (hb : 2 ≤ b) (hp : p.coeff 0 = 0)
    (hS : ∀ n ∈ S, ¬ b ∣ n) (hsub : (residual b p).support ⊆ S) (k : ℤ) :
    dirichlet p (mode b k) = ∑ n ∈ S, (chainCoeff b p n : ℂ) * term n (mode b k) := by
  rw [← dirichlet_residual hb hp k, dirichlet]
  refine (Finset.sum_subset hsub ?_).trans (Finset.sum_congr rfl ?_)
  · intro n _ hn
    rw [notMem_support_iff.mp hn, Rat.cast_zero, zero_mul]
  · intro n hn
    rw [coeff_residual hb (hS n hn)]

/-- Apply a polynomial in the forward shift of the sample sequence. -/
theorem dirichlet_filter (hb : 2 ≤ b) (hp : p.coeff 0 = 0)
    (hS : ∀ n ∈ S, ¬ b ∣ n) (hsub : (residual b p).support ⊆ S)
    (k : ℤ) {q : ℂ[X]} (hq : q.natDegree < S.card) :
    ∑ j ∈ Finset.range S.card, q.coeff j * dirichlet p (mode b (k + j)) =
      ∑ n ∈ S, (chainCoeff b p n : ℂ) * term n (mode b k) * q.eval (node b n) := by
  simp_rw [dirichlet_mode_eq_sum hb hp hS hsub, term_mode_add, eval_eq_sum_range' hq,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Decode one head from the numerators `log b * residue b p (k+j)`. -/
def decode (b : ℕ) (S : Finset ℕ) (m : ℕ) (k : ℤ) (y : ℕ → ℂ) : ℂ :=
  (∑ j ∈ Finset.range S.card, (Lagrange.basis S (node b) m).coeff j * y j) /
    term m (mode b k)

/-- Any consecutive block works, including blocks at negative indices. -/
theorem decode_dirichlet (hb : 2 ≤ b) (hp : p.coeff 0 = 0)
    (hS : ∀ n ∈ S, ¬ b ∣ n) (hsub : (residual b p).support ⊆ S)
    (hm : m ∈ S) (k : ℤ) :
    decode b S m k (fun j ↦ dirichlet p (mode b (k + j))) = chainCoeff b p m := by
  have hi := node_injOn hb hS
  have hd : (Lagrange.basis S (node b) m).natDegree < S.card := by
    rw [Lagrange.natDegree_basis hi hm]
    exact Nat.pred_lt (Finset.card_ne_zero_of_mem hm)
  rw [decode, dirichlet_filter hb hp hS hsub k hd, Finset.sum_eq_single_of_mem m hm]
  · rw [Lagrange.eval_basis_self hi hm, mul_one, mul_div_cancel_right₀ _ (term_ne_zero _ _)]
  · intro n hn hne
    rw [Lagrange.eval_basis_of_ne hne.symm hn, mul_zero]

theorem decode_residue (hb : 2 ≤ b) (hp : p.coeff 0 = 0)
    (hS : ∀ n ∈ S, ¬ b ∣ n) (hsub : (residual b p).support ⊆ S)
    (hm : m ∈ S) (k : ℤ) :
    decode b S m k (fun j ↦ residue b p (k + j) * Real.log b) = chainCoeff b p m := by
  simp only [residue, div_mul_cancel₀ _ (log_ne_zero hb)]
  exact decode_dirichlet hb hp hS hsub hm k

/-- The amplification bound is independent of the starting index. -/
theorem decode_error (hb : 2 ≤ b) (hp : p.coeff 0 = 0)
    (hS : ∀ n ∈ S, ¬ b ∣ n) (hsub : (residual b p).support ⊆ S)
    (hm : m ∈ S) {y : ℕ → ℂ} {ε : ℝ}
    (hy : ∀ j : ℕ, j < S.card → ‖y j - dirichlet p (mode b (k + j))‖ ≤ ε) :
    ‖decode b S m k y - (chainCoeff b p m : ℂ)‖ ≤
      (∑ j ∈ Finset.range S.card, ‖(Lagrange.basis S (node b) m).coeff j‖) * ε := by
  rw [← decode_dirichlet hb hp hS hsub hm k, decode, decode, ← sub_div, norm_div,
    norm_term_mode, div_one, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (hy j (Finset.mem_range.mp hj)) (norm_nonneg _)

/-- Spectral cancellation needs no assumption on an evaluation point. The block length
can be reduced to the number of nonzero chain totals. -/
theorem chainTest_iff_block (hb : 2 ≤ b) (hp : p.coeff 0 = 0) {N : ℕ}
    (hN : (residual b p).support.card ≤ N) (k : ℤ) :
    chainTest b p = true ↔ ∀ j : ℕ, j < N → Removable (quotient b p) (mode b (k + j)) := by
  refine ⟨fun ht _ _ ↦ (removable_iff hb).mpr (dirichlet_eq_zero_of_chainTest hb hp ht _),
    fun h ↦ (chainTest_eq_true_iff hb).mpr ?_⟩
  intro m _ hm
  by_cases hs : m ∈ (residual b p).support
  · have hd := decode_dirichlet hb hp (fun _ ↦ not_dvd_of_mem_residual hb hp)
      (Finset.Subset.refl _) hs k
    apply Rat.cast_injective (α := ℂ)
    rw [Rat.cast_zero, ← hd, decode, Finset.sum_eq_zero, zero_div]
    intro j hj
    rw [(removable_iff hb).mp (h j ((Finset.mem_range.mp hj).trans_le hN)), mul_zero]
  · rw [← coeff_residual hb hm]
    exact notMem_support_iff.mp hs

/-- A nonzero chain gives a genuine pole in every block of the indicated length. -/
theorem pole_in_block (hb : 2 ≤ b) (hp : p.coeff 0 = 0) (ht : chainTest b p = false)
    {N : ℕ} (hN : (residual b p).support.card ≤ N) (k : ℤ) :
    ∃ j : ℕ, j < N ∧ meromorphicOrderAt (quotient b p) (mode b (k + j)) = -1 ∧
      Tendsto (quotient b p) (𝓝[≠] mode b (k + j)) (Bornology.cobounded ℂ) := by
  have hh := (chainTest_iff_block hb hp hN k).not.mp (by simp [ht])
  push Not at hh
  obtain ⟨j, hj, h⟩ := hh
  have hn := (removable_iff hb).not.mp h
  exact ⟨j, hj, simple_pole hb hn, tendsto_cobounded hb hn⟩

/-- Algebraicity at one allowed input is equivalent to removability on any chosen block
as long as the original support. -/
theorem isAlgebraic_weighted_iff_removable (hb : 2 ≤ b) (hp : p.coeff 0 = 0)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hxa : IsAlgebraic ℚ x) (k : ℤ) :
    IsAlgebraic ℚ (weighted b p x) ↔
      ∀ j : ℕ, j < p.support.card → Removable (quotient b p) (mode b (k + j)) :=
  (isAlgebraic_weighted_iff_chainTest hb hp hx hxa).trans
    (chainTest_iff_block hb hp (card_residual_le hb hp) k)

/-- For a transcendental reading, every such block contains a genuine pole. -/
theorem pole_of_transcendental (hb : 2 ≤ b) (hp : p.coeff 0 = 0)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hxa : IsAlgebraic ℚ x)
    (ht : Transcendental ℚ (weighted b p x)) (k : ℤ) :
    ∃ j : ℕ, j < p.support.card ∧ meromorphicOrderAt (quotient b p) (mode b (k + j)) = -1 ∧
      Tendsto (quotient b p) (𝓝[≠] mode b (k + j)) (Bornology.cobounded ℂ) :=
  pole_in_block hb hp (Bool.eq_false_iff.mpr
    ((isAlgebraic_weighted_iff_chainTest hb hp hx hxa).not.mp ht)) (card_residual_le hb hp) k

/-- Entire extension is required to match only on the initial half-plane. -/
theorem chainTest_iff_entire (hb : 2 ≤ b) (hp : p.coeff 0 = 0) :
    chainTest b p = true ↔
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ z : ℂ, 0 < z.re → quotient b p z = f z := by
  constructor
  · intro h
    exact ⟨dirichlet (chainPrimitive b p), fun z ↦ (analyticAt_dirichlet _ z).differentiableAt,
      fun _ hz ↦ quotient_eq_dirichlet hb hp h (factor_ne_zero hb hz)⟩
  · rintro ⟨f, hf, he⟩
    have ha : AnalyticOnNhd ℂ (dirichlet p) univ := fun z _ ↦ analyticAt_dirichlet p z
    have hg : AnalyticOnNhd ℂ (f * factor b) univ :=
      fun z _ ↦ (hf.analyticAt z).mul (analyticAt_factor b z)
    have h : dirichlet p = f * factor b := by
      apply ha.eq_of_eventuallyEq hg (z₀ := 1)
      filter_upwards [Complex.continuous_re.continuousAt.eventually
        (lt_mem_nhds (by simp : 0 < (1 : ℂ).re))] with z hz
      exact (div_eq_iff (factor_ne_zero hb hz)).mp (he z hz)
    apply (chainTest_iff_block hb hp (card_residual_le hb hp) 0).mpr
    intro j _
    rw [removable_iff hb, h, Pi.mul_apply, factor_mode hb, mul_zero]

end TDCSG.Continuation.Mahler.Poles

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.CircleMajorant

/-!
# A coefficient estimate with an integrable error on the circle

Split the polynomial scaled by its degree into its two complementary derivative
terms. Keep the side that preserves at least half of the scaled coefficient.
Remove common powers of `X` freely. Every other step removes a term and costs
one copy of the logarithmic majorant.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace TDCSG.Continuation.TrigDistribution

open Polynomial Real CircleMajorant

private theorem card_X_mul (p : ℂ[X]) : (X * p).support.card = p.support.card := by
  have h : (X * p).support = p.support.image Nat.succ := by
    ext j
    cases j <;> simp [mem_support_iff]
  rw [h, Finset.card_image_of_injective _ Nat.succ_injective]

private def other (p : ℂ[X]) := C (p.natDegree : ℂ) * p - X * derivative p

private theorem coeff_other (p : ℂ[X]) (j : ℕ) :
    (other p).coeff j = ((p.natDegree : ℂ) - j) * p.coeff j := by
  rw [other, coeff_sub, coeff_C_mul]
  cases j with
  | zero => simp
  | succ j => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]; ring

private theorem support_other (p : ℂ[X]) :
    (other p).support = p.support.erase p.natDegree := by
  ext j
  rw [mem_support_iff, coeff_other, Finset.mem_erase, mem_support_iff, mul_ne_zero_iff,
    sub_ne_zero, Ne, Nat.cast_inj]
  exact and_congr_left' ne_comm

private theorem card_derivative {p : ℂ[X]} (hp : 0 ∈ p.support) :
    (derivative p).support.card = p.support.card - 1 := by
  have h : (X * derivative p).support = p.support.erase 0 := by
    ext j
    cases j with
    | zero => simp [mem_support_iff]
    | succ j =>
      rw [Finset.mem_erase, and_iff_right (Nat.succ_ne_zero _), ← mem_support_derivative (p := p),
        mem_support_iff, mem_support_iff, coeff_X_mul]
  rw [← card_X_mul, h, Finset.card_erase_of_mem hp]

private theorem choose_term {p : ℂ[X]} {j : ℕ} (hj : j ∈ p.support)
    (hp : 0 ∈ p.support) (hd : 0 < p.natDegree) :
    ∃ (q : ℂ[X]) (l : ℕ), l ∈ q.support ∧ q.natDegree < p.natDegree ∧
      q.support.card = p.support.card - 1 ∧
      p.natDegree * ‖p.coeff j‖ ≤ 2 * ‖q.coeff l‖ ∧
      ∀ z : ℂ, ‖z‖ = 1 →
        ‖q.eval z‖ ≤ max ‖z * eval z (derivative p)‖
          ‖(p.natDegree : ℂ) * p.eval z - z * eval z (derivative p)‖ := by
  have hpos : 0 < (p.natDegree : ℝ) * ‖p.coeff j‖ :=
    mul_pos (by positivity) (norm_pos_iff.mpr (mem_support_iff.mp hj))
  have h : p.natDegree * ‖p.coeff j‖ ≤
      ‖(other p).coeff j‖ + ‖(X * derivative p).coeff j‖ := by
    refine le_trans ?_ (norm_add_le _ _)
    rw [other, coeff_sub, sub_add_cancel, coeff_C_mul, norm_mul, Complex.norm_natCast]
  by_cases hq : p.natDegree * ‖p.coeff j‖ ≤ 2 * ‖(other p).coeff j‖
  · have hj' : j ∈ (other p).support :=
      mem_support_iff.mpr (norm_pos_iff.mp (by linarith))
    have hne : other p ≠ 0 := by
      intro he
      simp [he] at hj'
    have hne' : p ≠ 0 := by
      intro he
      simp [he] at hj
    refine ⟨other p, j, hj', ?_, ?_, hq, fun z _ ↦ ?_⟩
    · have hs := natDegree_mem_support_of_ne_zero hne
      rw [support_other, Finset.mem_erase] at hs
      exact lt_of_le_of_ne (le_natDegree_of_mem_supp _ hs.2) hs.1
    · rw [support_other, Finset.card_erase_of_mem (natDegree_mem_support_of_ne_zero hne')]
    · rw [other, eval_sub, eval_mul, eval_C, eval_mul, eval_X]
      exact le_max_right _ _
  · have hq' : p.natDegree * ‖p.coeff j‖ ≤ 2 * ‖(X * derivative p).coeff j‖ := by linarith
    cases j with
    | zero =>
      simp only [coeff_X_mul_zero, norm_zero, mul_zero] at hq'
      exact (hpos.not_ge hq').elim
    | succ j =>
      rw [coeff_X_mul] at hq'
      refine ⟨derivative p, j, mem_support_derivative.mpr hj,
        natDegree_derivative_lt hd.ne', card_derivative hp, hq', fun z hz ↦ ?_⟩
      rw [norm_mul z, hz, one_mul]
      exact le_max_left _ _

private theorem combine {c C d P Q x y δ : ℝ} {n : ℕ}
    (hd : 0 < d) (hδ : 0 < δ) (hc : d * c ≤ 2 * C)
    (hv : δ * Q ≤ 3 / 2 * d * P * exp x)
    (hi : δ ^ n * C ≤ 3 ^ n * Q * exp y) :
    δ ^ (n + 1) * c ≤ 3 ^ (n + 1) * P * exp (x + y) := by
  apply le_of_mul_le_mul_left _ hd
  calc
    _ = δ ^ (n + 1) * (d * c) := by ring
    _ ≤ δ ^ (n + 1) * (2 * C) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 2 * δ * (δ ^ n * C) := by ring
    _ ≤ 2 * δ * (3 ^ n * Q * exp y) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = 2 * 3 ^ n * exp y * (δ * Q) := by ring
    _ ≤ 2 * 3 ^ n * exp y * (3 / 2 * d * P * exp x) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by rw [exp_add]; ring

/-- The value of a single coefficient is controlled almost everywhere, with
a total logarithmic error proportional to the number of other coefficients. -/
theorem coefficient_majorant (p : ℂ[X]) (j : ℕ) (hj : j ∈ p.support)
    (δ : ℝ) (hδ : 0 < δ) (hle : δ ≤ 1) :
    let n := p.support.card - 1
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioc 0 (2 * π)) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 (2 * π)), 0 ≤ g t) ∧
      (∫ t in Ioc 0 (2 * π), g t) ≤ n * (2 * π * δ) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 (2 * π)),
        δ ^ n * ‖p.coeff j‖ ≤ 3 ^ n * ‖p.eval (circleMap 0 1 t)‖ * exp (g t) := by
  by_cases hd : p.natDegree = 0
  · have hj' := le_natDegree_of_mem_supp j hj
    have he : j = 0 := by omega
    subst j
    have hcard : p.support = {0} := by
      ext i
      constructor
      · intro hi
        exact Finset.mem_singleton.mpr (Nat.eq_zero_of_le_zero (hd ▸ le_natDegree_of_mem_supp i hi))
      · simpa only [Finset.mem_singleton] using (fun h : i = 0 ↦ h.symm ▸ hj)
    refine ⟨fun _ ↦ 0, integrableOn_zero, Eventually.of_forall fun _ ↦ le_rfl,
      by simp [hcard], Eventually.of_forall fun t ↦ ?_⟩
    have hv (z : ℂ) : p.eval z = p.coeff 0 := by
      conv_lhs => rw [eq_C_of_natDegree_eq_zero hd, eval_C]
    simp [hv, hcard]
  by_cases h₀ : 0 ∈ p.support
  · obtain ⟨q, l, hl, hq, hcard, hc, hv⟩ := choose_term hj h₀ (Nat.pos_of_ne_zero hd)
    have hcount : p.support.card - 1 = q.support.card - 1 + 1 := by
      have : 0 < q.support.card := Finset.card_pos.mpr ⟨l, hl⟩
      omega
    obtain ⟨g, hg, hg₀, hgi, hgv⟩ := derivative_majorant p (Nat.pos_of_ne_zero hd) δ hδ hle
    obtain ⟨f, hf, hf₀, hfi, hfv⟩ := coefficient_majorant q l hl δ hδ hle
    dsimp only
    rw [hcount]
    refine ⟨fun t ↦ g t + f t, hg.add hf, ?_, ?_, ?_⟩
    · filter_upwards [hg₀, hf₀] with t ht ht' using add_nonneg ht ht'
    · rw [integral_add hg hf, Nat.cast_add_one, add_mul, one_mul, add_comm _ (2 * π * δ)]
      exact add_le_add hgi hfi
    · filter_upwards [hgv, hfv] with t ht ht'
      exact combine (by exact_mod_cast Nat.pos_of_ne_zero hd) hδ hc
        ((mul_le_mul_of_nonneg_left (hv _ (by simp)) hδ.le).trans ht) ht'
  obtain ⟨q, hq⟩ := X_dvd_iff.mpr (not_ne_iff.mp (mt mem_support_iff.mpr h₀))
  have hne : q ≠ 0 := by
    intro he
    simp [hq, he] at hj
  have hlt : q.natDegree < p.natDegree := by rw [hq, natDegree_X_mul hne]; omega
  cases j with
  | zero => exact (h₀ hj).elim
  | succ j =>
    have hj' : j ∈ q.support := by
      rw [hq, mem_support_iff, coeff_X_mul] at hj
      exact mem_support_iff.mpr hj
    obtain ⟨g, hg, hg₀, hgi, hgv⟩ := coefficient_majorant q j hj' δ hδ hle
    rw [hq, card_X_mul]
    refine ⟨g, hg, hg₀, hgi, ?_⟩
    filter_upwards [hgv] with t ht
    simpa only [coeff_X_mul, eval_mul, eval_X, norm_mul, norm_circleMap_zero,
      abs_one, one_mul] using ht
termination_by p.natDegree

end TDCSG.Continuation.TrigDistribution

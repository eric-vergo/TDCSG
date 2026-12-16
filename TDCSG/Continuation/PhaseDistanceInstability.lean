/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.PhaseDistance
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Exact recovery without a continuous coefficient inverse
-/

@[expose] public section

open Complex Finset Polynomial IntermediateField

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
namespace PhaseDistance

noncomputable section

private theorem norm_node (n : ℕ) : ‖node 512 n‖ = 1 := by
  simp only [node, term, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
    Complex.ofReal_re, Complex.ofReal_im, mode_re, neg_zero, zero_mul, mul_zero, sub_zero,
    Real.exp_zero]

private theorem phase_pow (k : ℕ) : z ^ k = root 2 9 k := by
  have h (a b : ℕ) : root a b 1 ^ k = root a b k := by
    simpa [term, mode, node, root] using (term_mode_add (a ^ b) a 0 k).symm
  exact h 2 9

private theorem phase_im_ne_zero : (z ^ 3).im ≠ 0 := by
  intro h
  have hr : (↑(z ^ 3).re : ℂ) = z ^ 3 := by
    apply Complex.ext
    · rfl
    · simpa using h.symm
  have hpow : (z ^ 3) ^ 3 = 1 := by
    rw [← pow_mul, z, root_pow (by decide) (by decide)]
  have hreal : (z ^ 3).re ^ 3 = (1 : ℝ) := by
    exact_mod_cast (show (↑(z ^ 3).re : ℂ) ^ 3 = 1 by rw [hr, hpow])
  have heq : (z ^ 3).re = 1 := by
    apply (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).injective
    simpa using hreal
  have h1 : z ^ 3 = 1 := by rw [← hr, heq, ofReal_one]
  have h0 : root 2 9 0 = 1 := by simp [root, term, mode]
  have hn : (3 : ℕ) ≠ 0 := by decide
  apply hn
  apply root_injOn (by decide : 2 ≤ 2) (by decide : 0 < 9)
    (by decide : 3 ∈ Set.Iio 9) (by decide : 0 ∈ Set.Iio 9)
  rw [← phase_pow, h1, h0]

/-- The embedded coefficient field is dense in the complex numbers. -/
theorem denseRange_coefficient_field : DenseRange (algebraMap E ℂ) := by
  refine Metric.denseRange_iff.mpr fun v ε hε ↦ ?_
  let w : E := ⟨z ^ 3, mem_adjoin_simple_self _ _⟩
  let y : ℝ := v.im / (z ^ 3).im
  let x : ℝ := v.re - y * (z ^ 3).re
  have hy : y * (z ^ 3).im = v.im := div_mul_cancel₀ _ phase_im_ne_zero
  have hxy : (x : ℂ) + (y : ℂ) * z ^ 3 = v := by
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im, x, hy]
  obtain ⟨a, ha⟩ := Rat.denseRange_cast.exists_dist_lt x (show 0 < ε / 2 by positivity)
  obtain ⟨b, hb⟩ := Rat.denseRange_cast.exists_dist_lt y (show 0 < ε / 2 by positivity)
  refine ⟨(a : E) + (b : E) * w, ?_⟩
  have hw : ‖z ^ 3‖ = 1 := by
    have hz : ‖z‖ = 1 := norm_node 2
    simp [norm_pow, hz]
  have hmap : algebraMap E ℂ ((a : E) + (b : E) * w) =
      (↑(a : ℝ) : ℂ) + (↑(b : ℝ) : ℂ) * z ^ 3 := by
    simp only [map_add, map_mul, map_ratCast]
    rfl
  rw [dist_eq_norm, hmap, ← hxy]
  have he : (x : ℂ) + (y : ℂ) * z ^ 3 - ((↑(a : ℝ) : ℂ) + (↑(b : ℝ) : ℂ) * z ^ 3) =
      ((↑(x - (a : ℝ)) : ℂ)) + (↑(y - (b : ℝ)) : ℂ) * z ^ 3 := by
    push_cast
    ring
  rw [he]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, hw, mul_one, Complex.norm_real, Complex.norm_real]
  rw [Real.dist_eq] at ha hb
  simpa only [Real.norm_eq_abs, add_halves] using add_lt_add ha hb

private theorem normalize_kernel {S : Finset ℕ} {p : ℂ[X]} (hp : Valid 8 p) (hn : p ≠ 0)
    (hz : ∀ t ∈ S, sample 512 p (t : ℤ) = 0) :
    ∃ k : Fin 9, k.val ≠ 0 ∧ ∃ r : ℂ[X], Valid 8 r ∧ r.coeff k.val = 1 ∧
      ∀ t ∈ S, sample 512 r (t : ℤ) = 0 := by
  let k := p.natDegree
  have hk : p.coeff k ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have hk0 : k ≠ 0 := fun h ↦ hk (h ▸ hp.1)
  let r := C (p.coeff k)⁻¹ * p
  have hr : Valid 8 r := by
    refine ⟨by simp [r, hp.1], ?_⟩
    exact (show r.natDegree ≤ (C (p.coeff k)⁻¹).natDegree + p.natDegree from
      natDegree_mul_le).trans (by simpa using hp.2)
  refine ⟨⟨k, by have := hp.2; omega⟩, hk0, r, hr, by simp [r, hk], ?_⟩
  intro t ht
  have h : sample 512 r (t : ℤ) = (p.coeff k)⁻¹ * sample 512 p (t : ℤ) := by
    rw [sample_at_cap hr, sample_at_cap hp]
    simp only [r, coeff_C_mul, mul_assoc]
    rw [← mul_sum, mul_div_assoc]
  rw [h, hz t ht, mul_zero]

private theorem approximate_kernel {S : Finset ℕ} {k : Fin 9} (hk : k.val ≠ 0)
    {r : ℂ[X]} (hr : Valid 8 r) (hk1 : r.coeff k.val = 1)
    (hz : ∀ t ∈ S, sample 512 r (t : ℤ) = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : E[X], Valid 8 p ∧ p.coeff k.val = 1 ∧
      ∀ t ∈ S, ‖sample 512 (mapped p) (t : ℤ)‖ < ε := by
  classical
  let L := Real.log 512
  have hL : 0 < L := Real.log_pos (by norm_num)
  let η := ε * L / 10
  have hη : 0 < η := by positivity
  have happrox (i : Fin 9) : ∃ a : E, ‖algebraMap E ℂ a - r.coeff i.val‖ < η := by
    obtain ⟨a, ha⟩ := denseRange_coefficient_field.exists_dist_lt (r.coeff i.val) hη
    exact ⟨a, by simpa only [dist_eq_norm, norm_sub_rev] using ha⟩
  choose a ha using happrox
  let v : Fin 9 → E := fun i ↦ if i = 0 then 0 else if i = k then 1 else a i
  have hv (i : Fin 9) : ‖algebraMap E ℂ (v i) - r.coeff i.val‖ < η := by
    by_cases h0 : i = 0
    · subst i
      simpa [v, hr.1] using hη
    · by_cases h1 : i = k
      · subst i
        simpa [v, h0, hk1] using hη
      · simpa [v, h0, h1] using ha i
  let p := Polynomial.ofFn 9 v
  have hpcoeff (i : Fin 9) : p.coeff i.val = v i := ofFn_coeff_eq_val_of_lt _ i.isLt
  have hp : Valid 8 p := by
    refine ⟨?_, Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide) v)⟩
    simpa [v] using hpcoeff 0
  have hne : k ≠ 0 := fun he ↦ hk (congrArg Fin.val he)
  have hp1 : p.coeff k.val = 1 := by simp [hpcoeff, v, hne]
  refine ⟨p, hp, hp1, ?_⟩
  have hm : Valid 8 (mapped p) :=
    ⟨by simp [hp.1], natDegree_map_le.trans hp.2⟩
  intro t ht
  let s := sample 512 (mapped p) (t : ℤ)
  let w := sample 512 r (t : ℤ)
  have hw : w = 0 := hz t ht
  have hs : s - w = (∑ i ∈ range 9, ((mapped p).coeff i - r.coeff i) * node 512 i ^ t) / L := by
    simp only [s, w, sample_at_cap hm t, sample_at_cap hr t, L, ← sub_div,
      ← sum_sub_distrib, sub_mul]
  change ‖s‖ < ε
  rw [← sub_zero s, ← hw, hs, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hL, div_lt_iff₀ hL]
  apply (norm_sum_le _ _).trans_lt
  calc
    _ ≤ ∑ _ ∈ range 9, η := by
      apply sum_le_sum
      intro i hi
      let j : Fin 9 := ⟨i, mem_range.mp hi⟩
      rw [norm_mul, norm_pow, norm_node, one_pow, mul_one]
      have hc : (mapped p).coeff i = algebraMap E ℂ (v j) := by
        rw [mapped, coeff_map, hpcoeff j]
      exact (hc ▸ hv j).le
    _ < ε * L := by
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat, η]
      linarith only [mul_pos hε hL]

/-- A mixed ten-position mask recovers over the coefficient field, yet one coefficient
can stay equal to one while all ten readings approach zero. -/
theorem exact_recovery_without_stability :
    ∃ S ⊆ times, S.card = 10 ∧
      (∃ t ∈ S, t % 3 = 1) ∧ (∃ t ∈ S, t % 3 = 2) ∧
      (∀ {p q : E[X]}, Valid 8 p → Valid 8 q →
        (∀ t ∈ S, sample 512 (mapped p) (t : ℤ) = sample 512 (mapped q) (t : ℤ)) → p = q) ∧
      ∃ k : Fin 9, k.val ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
        ∃ p : E[X], Valid 8 p ∧ p.coeff k.val = 1 ∧
          ∀ t ∈ S, ‖sample 512 (mapped p) (t : ℤ)‖ < ε := by
  obtain ⟨S, hS, hcard, h₁, h₂, r, hr, hn, hz⟩ := ten_mixed_complex_collision
  obtain ⟨k, hk, v, hv, hv1, hvz⟩ := normalize_kernel hr hn hz
  refine ⟨S, hS, hcard, h₁, h₂, fun hp hq h ↦ recover_of_ten_mixed hS hcard.ge h₁ h₂ hp hq h,
    k, hk, fun ε hε ↦ approximate_kernel hk hv hv1 hvz ε hε⟩

end
end PhaseDistance
end TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512

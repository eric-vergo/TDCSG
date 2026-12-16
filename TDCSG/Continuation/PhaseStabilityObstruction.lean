/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.PhaseStabilityRows

/-!
# Prescribing the eighth coefficient on a mask with at most three phases
-/

@[expose] public section

open Polynomial Finset

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
namespace PhaseStability

open PhaseDistance

noncomputable section

private def sparse {K : Type*} [Field K] (a b c d : K) : K[X] :=
  C a * X + C b * X ^ 2 + C c * X ^ 4 + C d * X ^ 8

private theorem valid_sparse {K : Type*} [Field K] (a b c d : K) :
    Valid 8 (sparse a b c d) := by
  constructor
  · simp [sparse, coeff_X_pow, coeff_X]
  · unfold sparse
    compute_degree

private theorem top_sparse {K : Type*} [Field K] (a b c d : K) :
    (sparse a b c d).coeff 8 = d := by
  simp [sparse, coeff_X_pow]

private theorem sample_sparse (a b c d : ℂ) {t s : ℕ} (ht : s = t % 9) :
    sample 512 (sparse a b c d) t * Real.log 512 =
      a + b * root 2 9 s + c * root 2 9 s ^ 2 + d * root 2 9 s ^ 3 := by
  rw [scaled_sample (valid_sparse _ _ _ _) ht]
  simp [cubic, linear, sparse, coeff_X_pow]

private theorem exists_cubic {S : Finset ℕ} (h : (phases S).card ≤ 3) (d : ℂ) :
    ∃ a b c : ℂ, ∀ t ∈ S, sample 512 (sparse a b c d) t = 0 := by
  have hsub : phases S ⊆ range 9 := by
    intro s hs
    obtain ⟨t, _, rfl⟩ := mem_image.mp hs
    exact mem_range.mpr (Nat.mod_lt _ (by decide))
  obtain ⟨T, hT, _, hc⟩ := exists_subsuperset_card_eq hsub h (by decide)
  obtain ⟨i, j, k, _, _, _, rfl⟩ := card_eq_three.mp hc
  let x := root 2 9 i
  let y := root 2 9 j
  let w := root 2 9 k
  refine ⟨-d * x * y * w, d * (x * y + x * w + y * w), -d * (x + y + w), ?_⟩
  intro t ht
  apply (mul_eq_zero.mp _).resolve_right (Complex.ofReal_ne_zero.mpr log_pos.ne')
  rw [sample_sparse _ _ _ _ rfl]
  have hm : t % 9 ∈ ({i, j, k} : Finset ℕ) := hT (mem_image_of_mem _ ht)
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with hm | hm | hm <;> rw [hm] <;> dsimp only [x, y, w] <;> ring

/-- The obstruction over the complex numbers has leading coefficient one. -/
theorem complex_kernel {S : Finset ℕ} (h : (phases S).card ≤ 3) :
    ∃ p : ℂ[X], Valid 8 p ∧ p.coeff 8 = 1 ∧ ∀ t ∈ S, sample 512 p t = 0 := by
  obtain ⟨a, b, c, hz⟩ := exists_cubic h 1
  exact ⟨_, valid_sparse a b c 1, top_sparse _ _ _ _, hz⟩

private theorem approximate {S : Finset ℕ} (h : (phases S).card ≤ 3) (d : E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : E[X], Valid 8 p ∧ p.coeff 8 = d ∧ ∀ t ∈ S, ‖sample 512 (mapped p) t‖ < ε := by
  let f := algebraMap E ℂ
  let η := ε * Real.log 512 / 3
  have hη : 0 < η := div_pos (mul_pos hε log_pos) (by norm_num)
  obtain ⟨a, b, c, hz⟩ := exists_cubic h (f d)
  have hd (x : ℂ) : ∃ u : E, ‖f u - x‖ < η := by
    obtain ⟨u, hu⟩ := denseRange_coefficient_field.exists_dist_lt x hη
    exact ⟨u, by rw [dist_eq_norm, norm_sub_rev] at hu; exact hu⟩
  obtain ⟨u, hu⟩ := hd a
  obtain ⟨v, hv⟩ := hd b
  obtain ⟨w, hw⟩ := hd c
  refine ⟨_, valid_sparse u v w d, top_sparse _ _ _ _, ?_⟩
  intro t ht
  have hm : mapped (sparse u v w d) = sparse (f u) (f v) (f w) (f d) := by
    simp [mapped, sparse, f]
  let z' := root 2 9 (t % 9)
  have he : sample 512 (sparse (f u) (f v) (f w) (f d)) t * Real.log 512 =
      (f u - a) + (f v - b) * z' + (f w - c) * z' ^ 2 := by
    have hzero := sample_sparse a b c (f d) (t := t) rfl
    rw [hz t ht, zero_mul] at hzero
    rw [sample_sparse _ _ _ _ rfl]
    dsimp only [z']
    linear_combination -hzero
  rw [hm, ← mul_lt_mul_iff_left₀ log_pos]
  have hnorm : ‖(Real.log 512 : ℂ)‖ = Real.log 512 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos log_pos]
  rw [← hnorm, ← norm_mul, he, hnorm]
  apply (norm_add_le _ _).trans_lt
  apply (add_le_add (norm_add_le _ _) le_rfl).trans_lt
  rw [norm_mul, norm_mul, norm_pow, show ‖z'‖ = 1 from unit_phase _]
  dsimp only [η] at hu hv hw
  linarith only [hu, hv, hw]

/-- On at most three phases, every positive sample tolerance at any input permits
every value of the eighth coefficient. The number and size of the modes are unrestricted. -/
theorem prescribe_eighth {S : Finset ℕ} (h : (phases S).card ≤ 3)
    {p : E[X]} (hp : Valid 8 p) (a : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : E[X], Valid 8 q ∧ q.coeff 8 = a ∧
      ∀ t ∈ S, ‖sample 512 (mapped p) t - sample 512 (mapped q) t‖ < ε := by
  obtain ⟨r, hr, hd, he⟩ := approximate h (p.coeff 8 - a) hε
  refine ⟨p - r, ⟨by simp [hp.1, hr.1], (natDegree_sub_le _ _).trans (max_le hp.2 hr.2)⟩,
    by rw [coeff_sub, hd, sub_sub_cancel], ?_⟩
  intro t ht
  rw [mapped, mapped, Polynomial.map_sub, sample_sub, sub_sub_cancel]
  exact he t ht


end
end PhaseStability
end TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512

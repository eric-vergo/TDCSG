/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SpinReferenceBasic

/-!
# Sharp overlap on the occupied charge graph

The missing charges cut the cycle into a path. Multiplying each edge
difference square by the two neighbouring sine amplitudes gives the
Rayleigh bound and its equality case without a spectral theorem.
-/

@[expose] public noncomputable section

open TDCSG.CriticalRadius TDCSG.Family TDCSG.Supercritical
open scoped ComplexConjugate

namespace TDCSG.SpinDoublet.Reference

open GoldenBridge

variable {m : ℕ}

theorem Profile.shift_unit (A : Profile m) : ∑ j : Charge, A.a (j + 1) ^ 2 = 1 :=
  (Equiv.sum_comp (Equiv.addRight (1 : Charge)) (fun j ↦ A.a j ^ 2)).trans A.unit

theorem Profile.overlap_le_one (A : Profile m) : A.overlap ≤ 1 := by
  have h := Finset.sum_nonneg (s := Finset.univ)
    (fun j _ ↦ sq_nonneg (A.a j - A.a (j + 1)))
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_assoc (2 : ℝ), ← Finset.mul_sum, A.unit, A.shift_unit] at h
  unfold overlap
  linarith

private def wave (m : ℕ) (j : Charge) : ℝ :=
  if j.val ≤ m then
    if m < 9 then Real.sin ((j.val + 1) * (Real.pi / (m + 2))) else 1
  else 0

private theorem wave_pos (j : Charge) (h : j.val ≤ m) : 0 < wave m j := by
  rw [wave, ite_eq_left h]
  split
  · apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm]
    apply mul_lt_mul_of_pos_left _ Real.pi_pos
    have : (j.val : ℝ) ≤ m := by exact_mod_cast h
    linarith
  · exact one_pos

private theorem wave_nonneg (m : ℕ) (j : Charge) : 0 ≤ wave m j := by
  by_cases h : j.val ≤ m
  · exact (wave_pos j h).le
  · simp [wave, h]

private theorem neighbors (j : Charge) (hj : j.val ≤ m) :
    wave m (j - 1) + wave m (j + 1) = 2 * optimum m * wave m j := by
  by_cases h : m < 9
  · let t := Real.pi / (m + 2)
    let x := (j.val + 1 : ℝ) * t
    have hprev : wave m (j - 1) = Real.sin (x - t) := by
      by_cases h0 : j = 0
      · have h9 : ¬ ((0 : Charge) - 1).val ≤ m := by
          change ¬ 9 ≤ m
          omega
        rw [h0, wave, ite_eq_right h9]
        simp [x, h0]
      have he : (j - 1).val + 1 = j.val := by
        have hj1 : j.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
        have hj0 : 1 ≤ j := show 1 ≤ j.val by omega
        rw [Fin.sub_val_of_le hj0]
        change j.val - 1 + 1 = _
        omega
      rw [wave, ite_eq_left (by omega), ite_eq_left h]
      have he' : ((j - 1).val : ℝ) + 1 = j.val := by exact_mod_cast he
      rw [he']
      congr 1
      dsimp [x, t]
      ring
    have hnext : wave m (j + 1) = Real.sin (x + t) := by
      have he : (j + 1).val = j.val + 1 := by
        rw [Fin.val_add]
        change (j.val + 1) % 10 = _
        omega
      rw [wave, he]
      split
      · rw [Nat.cast_add, Nat.cast_one]
        congr 1
        dsimp [x, t]
        ring
      · have hm : j.val = m := by omega
        have ht : x + t = Real.pi := by
          dsimp [x, t]
          rw [hm]
          field_simp
          ring
        rw [ht, Real.sin_pi]
    rw [hprev, hnext, optimum, ite_eq_left h, wave, ite_eq_left hj, ite_eq_left h,
      Real.sin_sub, Real.sin_add]
    dsimp [x, t]
    ring
  · have hall (k : Charge) : k.val ≤ m := by omega
    norm_num [wave, hall, optimum, h]

private theorem edge_sum (w u : Charge → ℝ) :
    ∑ j, w j * w (j + 1) * (u j ^ 2 + u (j + 1) ^ 2) =
      ∑ j, w j * (w (j - 1) + w (j + 1)) * u j ^ 2 := by
  have h := Equiv.sum_comp (Equiv.addRight (1 : Charge)) (fun j ↦ w j * w (j - 1) * u j ^ 2)
  simp only [Equiv.coe_addRight, add_sub_cancel_right] at h
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  rw [← h, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem gap (A : Profile m) (u : Charge → ℝ) (hu : ∀ j, A.a j = wave m j * u j) :
    ∑ j, wave m j * wave m (j + 1) * (u j - u (j + 1)) ^ 2 =
      2 * (optimum m - A.overlap) := by
  have h1 (j : Charge) :
      wave m j * wave m (j + 1) * (u j - u (j + 1)) ^ 2 =
      wave m j * wave m (j + 1) * (u j ^ 2 + u (j + 1) ^ 2) -
        2 * (A.a j * A.a (j + 1)) := by rw [hu, hu]; ring
  have h2 (j : Charge) :
      wave m j * (wave m (j - 1) + wave m (j + 1)) * u j ^ 2 =
        2 * optimum m * A.a j ^ 2 := by
    rw [hu]
    by_cases h : j.val ≤ m
    · rw [neighbors j h]
      ring
    · simp [wave, h]
  simp only [h1, Finset.sum_sub_distrib, edge_sum, h2, ← Finset.mul_sum, A.unit, Profile.overlap]
  ring

/-- The cyclic overlap of any m-spin reference is bounded by the top
path eigenvalue below nine spins and by one thereafter. -/
theorem Profile.overlap_le_optimum (A : Profile m) : A.overlap ≤ optimum m := by
  let u := fun j ↦ A.a j / wave m j
  have hu (j) : A.a j = wave m j * u j := by
    by_cases h : j.val ≤ m
    · exact (mul_div_cancel₀ _ (wave_pos j h).ne').symm
    · simp [A.support j (by omega), u]
  have hg := gap A u hu
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun j _ ↦
    mul_nonneg (mul_nonneg (wave_nonneg m j) (wave_nonneg m (j + 1)))
      (sq_nonneg (u j - u (j + 1))))
  linarith

/-- The normalized sine wave, continued by zero, or uniform amplitudes
once every charge is available. -/
theorem exists_optimal (m : ℕ) : ∃ A : Profile m, A.overlap = optimum m := by
  let s := ∑ j, wave m j ^ 2
  have hs : 0 < s := Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨0, Finset.mem_univ _,
    pow_pos (wave_pos 0 (Nat.zero_le m)) _⟩
  let A : Profile m :=
    { a := fun j ↦ wave m j / Real.sqrt s
      nonneg := fun j ↦ div_nonneg (wave_nonneg m j) (Real.sqrt_nonneg _)
      unit := by
        simp only [div_pow, ← Finset.sum_div, Real.sq_sqrt hs.le]
        exact div_self hs.ne'
      support := fun j hj ↦ by simp [wave, not_le.mpr hj] }
  refine ⟨A, ?_⟩
  have hg := gap A (fun _ ↦ (Real.sqrt s)⁻¹) (fun j ↦ div_eq_mul_inv _ _)
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero] at hg
  linarith

theorem optimum_eq_one_iff (m : ℕ) : optimum m = 1 ↔ 9 ≤ m := by
  unfold optimum
  split
  · have h : Real.cos (Real.pi / (m + 2)) < Real.cos 0 := by
      apply Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by positivity, ?_⟩ (by positivity)
      exact div_le_self Real.pi_pos.le (by linarith [(Nat.cast_nonneg (α := ℝ) m)])
    rw [Real.cos_zero] at h
    simp [h.ne, show ¬9 ≤ m by omega]
  · simp [show 9 ≤ m by omega]

end TDCSG.SpinDoublet.Reference

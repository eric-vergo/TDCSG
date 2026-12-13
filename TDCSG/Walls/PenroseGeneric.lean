/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PenroseWindow
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Generic internal shifts for the pentagonal windows

The nonintegrality of all doubled components suffices to avoid every supporting
line. Reciprocal integer shifts supply explicit examples approaching zero.
-/

@[expose] public section

open Filter Topology Complex
open scoped goldenRatio ComplexConjugate Pointwise Real

namespace TDCSG.Five.Label

/-- A sufficient arithmetic condition for nonsingularity of the shifted windows. -/
def GenericShift (u : ℂ) : Prop :=
  ∀ (a : Label) (i : Fin 5) (m n : ℤ), 2 * ((internal a + u) * conj (dir i)).re ≠ m + n * φ

theorem GenericShift.neg {u : ℂ} (hu : GenericShift u) : GenericShift (-u) := by
  intro a i m n h
  apply hu (-a) i (-m) (-n)
  rw [internal_neg, show -internal a + u = -(internal a + -u) by ring, neg_mul, neg_re]
  push_cast
  linarith

theorem GenericShift.div_phi {u : ℂ} (hu : GenericShift u) : GenericShift (u / φ) := by
  intro a i m n h
  apply hu (-goldenStep a) i n (m + n)
  have hp : (φ : ℂ) ≠ 0 := by exact_mod_cast Real.goldenRatio_pos.ne'
  rw [internal_neg, internal_goldenStep, neg_mul, neg_neg,
    show (φ : ℂ) * internal a + u = φ * (internal a + u / φ) by rw [mul_add, mul_div_cancel₀ _ hp],
    mul_assoc, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Int.cast_add]
  linear_combination φ * h + (n : ℝ) * Real.goldenRatio_sq

private theorem dir_values (i : Fin 5) :
    2 * (dir i).re = 2 ∨ 2 * (dir i).re = φ - 1 ∨ 2 * (dir i).re = -φ := by
  fin_cases i
  · simp
  · right; left; change 2 * (dir 1).re = _; rw [show dir 1 = zeta by simp [dir], re_zeta]; ring
  · right; right; change 2 * (dir 2).re = _; rw [show dir 2 = zeta ^ 2 by rfl, re_zeta_sq]; ring
  · right; right
    change 2 * (dir 3).re = _
    rw [show dir 3 = zeta ^ 3 by rfl, re_zeta_pow_three]
    ring
  · right; left
    change 2 * (dir 4).re = _
    rw [show dir 4 = zeta ^ 4 by rfl, re_zeta_pow_four]
    ring

private theorem dir_integral (i : Fin 5) :
    ∃ m n : ℤ, 2 * (dir i).re = m + n * φ := by
  rcases dir_values i with h | h | h
  · exact ⟨2, 0, by simpa using h⟩
  · exact ⟨-1, 1, by push_cast; linarith⟩
  · exact ⟨0, -1, by simpa using h⟩

/-- Every unshifted label has doubled components in the golden integer ring. -/
theorem internal_component_integral (a : Label) (i : Fin 5) :
    ∃ m n : ℤ, 2 * (internal a * conj (dir i)).re = m + n * φ := by
  choose m n h using dir_integral
  refine ⟨∑ j, a j * m (j + j - i), ∑ j, a j * n (j + j - i), ?_⟩
  change 2 * ((∑ j, (a j : ℂ) * dir j ^ 2) * conj (dir i)).re = _
  rw [Finset.sum_mul, re_sum, Finset.mul_sum, Int.cast_sum, Int.cast_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [sq, ← dir_add, mul_assoc, dir_mul_conj_dir, mul_re, intCast_re, intCast_im,
    zero_mul, sub_zero, Int.cast_mul, Int.cast_mul]
  linear_combination (a j : ℝ) * h (j + j - i)

private theorem unique_coeff {m n u v : ℤ} (h : (m : ℝ) + n * φ = u + v * φ) :
    m = u ∧ n = v := by
  by_cases hn : n = v
  · subst v
    exact ⟨by exact_mod_cast add_right_cancel h, rfl⟩
  exfalso
  apply Real.goldenRatio_irrational.ne_rat (((u : ℚ) - m) / (n - v))
  push_cast
  exact (eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast hn))).mpr (by linarith)

private theorem small_multiple {N : ℕ} (hN : 3 ≤ N) (a : ℤ) {b : ℤ}
    (hb : b ≠ 0) (h : b.natAbs < 3) : (N : ℤ) * a ≠ b := by
  rintro rfl
  have ha : 0 < a.natAbs := Int.natAbs_pos.mpr (right_ne_zero_of_mul hb)
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h
  exact h.not_ge (hN.trans (Nat.le_mul_of_pos_right _ ha))

/-- The denominator exceeds the magnitude of every nonzero vertex coefficient. -/
theorem genericShift_inv_natCast {N : ℕ} (hN : 3 ≤ N) : GenericShift (N : ℂ)⁻¹ := by
  intro a i m n h
  obtain ⟨u, v, he⟩ := internal_component_integral a i
  rw [add_mul, add_re, mul_add, he, ← ofReal_natCast, ← ofReal_inv, mul_re _ (conj _),
    ofReal_re, ofReal_im, zero_mul, sub_zero, conj_re] at h
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx : ((N : ℤ) * (m - u) : ℤ) + (((N : ℤ) * (n - v) : ℤ) : ℝ) * φ = 2 * (dir i).re := by
    push_cast
    field_simp at h
    rw [Real.goldenRatio]; linarith
  rcases dir_values i with hi | hi | hi
  · have hh := unique_coeff (m := N * (m - u)) (n := N * (n - v)) (u := 2) (v := 0)
      (by rw [hx, hi]; norm_num)
    exact small_multiple hN _ (by decide) (by decide) hh.1
  · have hh := unique_coeff (m := N * (m - u)) (n := N * (n - v)) (u := -1) (v := 1)
      (by rw [hx, hi]; push_cast; ring)
    exact small_multiple hN _ (by decide) (by decide) hh.2
  · have hh := unique_coeff (m := N * (m - u)) (n := N * (n - v)) (u := 0) (v := -1)
      (by rw [hx, hi]; norm_num)
    exact small_multiple hN _ (by decide) (by decide) hh.2

theorem frequently_genericShift : ∃ᶠ ε : ℝ in 𝓝[>] 0, GenericShift (ε : ℂ) := by
  apply (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).frequently
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop 3] with N hN
  simpa using genericShift_inv_natCast hN

/-- The supporting lines of all four pentagons miss the shifted internal lattice. -/
theorem GenericShift.ne_side {u : ℂ} (hu : GenericShift u) (a : Label) (i : Fin 5)
    {c : ℝ} (hc : c = 1 ∨ c = -φ ∨ c = φ ∨ c = -1) :
    2 * ((internal a + u) * conj (dir i)).re ≠ -φ * c := by
  intro he
  rcases hc with rfl | rfl | rfl | rfl
  · apply hu a i 0 (-1); push_cast; linarith
  · apply hu a i 1 1; push_cast; linarith [Real.goldenRatio_sq]
  · apply hu a i (-1) (-1); push_cast; linarith [Real.goldenRatio_sq]
  · apply hu a i 0 1; push_cast; linarith

/-- A generic shift allows strict inequalities on all four normalized windows. -/
theorem GenericShift.mem_scaled_pentagon_iff {u : ℂ} (hu : GenericShift u) (a : Label)
    {c : ℝ} (hc : c = 1 ∨ c = -φ ∨ c = φ ∨ c = -1) :
    internal a + u ∈ (c : ℂ) • convexHull ℝ (Set.range dir) ↔
      ∀ i : Fin 5, -(φ / 2) < (((internal a + u) / c) * conj (dir i)).re := by
  have hn : (c : ℂ) ≠ 0 := by
    exact_mod_cast (show c ≠ 0 by rcases hc with rfl | rfl | rfl | rfl <;>
      linarith [Real.one_lt_goldenRatio])
  have he : internal a + u = (c : ℂ) * ((internal a + u) / c) :=
    (mul_div_cancel₀ _ hn).symm
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨w, hw, h⟩ i
    change c * w = internal a + u at h
    rw [← h, mul_div_cancel_left₀ _ hn]
    refine lt_of_le_of_ne (mem_pentagon_iff.mp hw i) ?_
    intro hx
    apply hu.ne_side a i hc
    rw [← h, mul_assoc, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, ← hx]
    ring
  · intro h
    exact ⟨_, mem_pentagon_iff.mpr (fun i ↦ (h i).le), he.symm⟩

theorem GenericShift.mem_pentagon_iff {u : ℂ} (hu : GenericShift u) (a : Label) :
    internal a + u ∈ convexHull ℝ (Set.range dir) ↔
      ∀ i : Fin 5, -(φ / 2) < ((internal a + u) * conj (dir i)).re := by
  simpa using hu.mem_scaled_pentagon_iff a (Or.inl rfl)

theorem GenericShift.decagon_iff {u : ℂ} (hu : GenericShift u) (a : Label) :
    internalGauge (internal a + u) ≤ 2 * (2 + (φ - 1)) ↔
      ∀ i : Fin 5, |((internal a + u) * conj (dir i)).re| < φ * √5 / 2 := by
  rw [internalGauge_le_budget_iff, decagon_apothem]
  refine forall_congr' fun i ↦ ⟨fun h ↦ lt_of_le_of_ne h ?_, fun h ↦ h.le⟩
  intro he
  rcases le_total 0 (((internal a + u) * conj (dir i)).re) with h | h
  · rw [abs_of_nonneg h] at he
    apply hu a i 2 1; push_cast; linarith
  · rw [abs_of_nonpos h] at he
    apply hu a i (-2) (-1); push_cast; linarith

end TDCSG.Five.Label

end

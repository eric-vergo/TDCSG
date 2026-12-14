/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ThermalTensorRigidity

/-!
# The unique optimal rates for both direction sets
-/

@[expose] public section

namespace TDCSG.Continuation.ThermalTensor

open Polynomial ThermalCover

noncomputable section

variable {m d : ℕ} {p : ℂ[X]} {a b ρ τ : ℝ}

/-- Tables with real nonnegative entries and a strictly positive
first harmonic. -/
structure Positive (p : ℂ[X]) (m : ℕ) : Prop where
  degree : p.natDegree < m
  zero : p.coeff 0 = 0
  real : ∀ j, j < m → (p.coeff j).im = 0
  band : Band p m 1 1

theorem Positive.first (h : Positive p m) (hm : 1 < m) : p.coeff 1 ≠ 0 := by
  intro hz
  have := h.band.pos 1 hm le_rfl le_rfl
  simp [hz] at this

open scoped Real

/-- The primitive pole cannot cancel for a positive table. -/
theorem Positive.pole (h : Positive p m) (hm : 1 < m) :
    p.eval (Complex.exp (phase m)) ≠ 0 := by
  have hp {j : ℕ} (hj : 0 < j) (hj' : j < m) :
      0 < (Complex.exp (phase m) ^ j).im := by
    rw [← Complex.exp_nat_mul,
      show j * phase m = ((j * π / m : ℝ) : ℂ) * Complex.I by
        unfold phase
        push_cast
        ring, Complex.exp_ofReal_mul_I_im]
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < m), mul_comm (j : ℝ)]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hj') Real.pi_pos
  have he : 0 < (p.eval (Complex.exp (phase m))).im := by
    rw [eval_eq_sum_range' h.degree, Complex.im_sum]
    refine Finset.sum_pos' ?_ ⟨1, Finset.mem_range.mpr hm, ?_⟩
    · intro j hj
      by_cases hj₀ : j = 0
      · simp [hj₀, h.zero]
      have hj' := Finset.mem_range.mp hj
      rw [Complex.mul_im, h.real j hj', zero_mul, add_zero]
      exact mul_nonneg (h.band.nonneg j hj') (hp (Nat.pos_of_ne_zero hj₀) hj').le
    · rw [Complex.mul_im, h.real 1 hm, zero_mul, add_zero]
      exact mul_pos (h.band.pos 1 hm le_rfl le_rfl) (hp one_pos hm)
  exact fun hz ↦ by simp [hz] at he

/-- The full optimum below or at the plain budget. Rates are sorted. -/
theorem plain_optimal (h : Positive p m) (hm : 1 < m) (hm' : Even m)
    (ha : 0 < a) (hab : a ≤ b) (hd : d ≤ m) :
    Bank a b 0 0 d (signal p m) ↔ a = 1 ∧ b = m ∧ d = m := by
  have hz : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have iff' : Bank 1 m 0 0 d (signal p m) ↔ m ≤ d := by
    rw [canonical, Complex.ofReal_zero]
    apply plain h.degree h.band hm' hm infinite_exterior
    simpa using regular_exterior (a := 0) (b := 0) le_rfl le_rfl m
  constructor
  · intro hf
    obtain ⟨rfl, rfl⟩ := hf.unique ha hab hz hz hm hm' h.degree h.zero (h.first hm) (h.pole hm)
      (by simpa using (Nat.sub_le d 1).trans hd)
    exact ⟨rfl, rfl, le_antisymm hd (iff'.mp hf)⟩
  rintro ⟨rfl, rfl, he⟩
  exact iff'.mpr he.ge

/-- A single reverse slow observation attains the new optimum. Even
allowing a reverse fast observation cannot improve it. -/
theorem quarter_optimal {l : ℕ} (h : Positive p (2 * l)) (hl : 0 < l)
    (ha : 0 < a) (hab : a ≤ b)
    (hr : ρ ∈ Set.Ioo (0 : ℝ) 1) (ht : τ ∈ Set.Ico (0 : ℝ) 1)
    (hd : d ≤ l + 1) :
    Bank a b ρ τ d (signal p (2 * l)) ↔ a = 1 ∧ b = (2 * l : ℕ) ∧ d = l + 1 := by
  have hm : 1 < 2 * l := by omega
  have iff' : Bank 1 (2 * l : ℕ) ρ τ d (signal p (2 * l)) ↔ l + 1 ≤ d := by
    rw [canonical]
    exact quarter hl h.degree h.band hr.1 hr.2.ne ht.1 infinite_exterior
      (regular_exterior hr.1.le ht.1 _)
  constructor
  · intro hf
    have hk : (frame ρ 1).natDegree = 2 := degree_two (by exact_mod_cast hr.1.ne')
    obtain ⟨rfl, rfl⟩ := hf.unique ha hab ⟨hr.1.le, hr.2⟩ ht hm (even_two_mul _)
      h.degree h.zero (h.first hm) (h.pole hm) (by rw [hk]; omega)
    exact ⟨rfl, rfl, le_antisymm hd (iff'.mp hf)⟩
  rintro ⟨rfl, rfl, he⟩
  exact iff'.mpr he.ge

end

end TDCSG.Continuation.ThermalTensor

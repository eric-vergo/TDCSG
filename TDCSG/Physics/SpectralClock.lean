/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.Entropy
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Arithmetic obstructions

On the image of the reduced matrix, ρ acts by exp(-c log 2), so its negative
logarithmic energy c log 2 gives a common phase period 2π/log 2 over all cuts.
No rescaled integer clock can include both log 2 and log 3 as lengths.
At any fixed spacing d > 0 the number of labels with d(k+b) ≤ T (k natural,
b ≥ 0) is eventually below a T log T for every a > 0.
-/

@[expose] public section

open TDCSG.PermutationWires Matrix Real Filter

noncomputable section

namespace TDCSG.Physics.Spectral

/-- Natural logarithmic energy of a cut with c directed crossings. -/
def energy (c : ℕ) : ℝ := c * log 2

theorem support_energy {X : Type*} [DecidableEq X] (f : Equiv.Perm X)
    {A B : Finset X} (hAB : Disjoint A B) (v : Configuration A → ℂ) :
    reduced (tensor f A B) *ᵥ v = (↑(exp (-energy (crossings f A B))) : ℂ) • v ↔
      v ∈ LinearMap.range (reduced (tensor f A B)).mulVecLin := by
  rw [energy, exp_neg, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
  push_cast
  exact reduced_tensor_eigenspace f hAB v

theorem log_energy (c : ℕ) : -log (((2 : ℝ) ^ c)⁻¹) = energy c := by
  rw [log_inv, log_pow, neg_neg, energy]

theorem energy_period (c : ℕ) :
    Function.Periodic (fun t : ℝ ↦ Complex.exp (t * energy c * Complex.I)) (2 * π / log 2) := by
  intro t
  have h : log 2 ≠ 0 := (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have he : 2 * π / log 2 * energy c = c * (2 * π) := by
    unfold energy
    field_simp
  change Complex.exp (↑(t + 2 * π / log 2) * ↑(energy c) * Complex.I) = _
  rw [← Complex.ofReal_mul, add_mul, he, Complex.ofReal_add, add_mul, Complex.exp_add,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, mul_assoc (c : ℂ), Complex.exp_nat_mul, Complex.exp_two_pi_mul_I,
    one_pow, mul_one]

/-- Multiplicative independence obstructs a single lattice of prime lengths. -/
theorem log_ratio_irrational {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hc : p.Coprime q) :
    Irrational (log p / log q) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  rintro ⟨r, hr⟩
  have hr' : 0 < (r : ℝ) := hr.symm ▸ div_pos (log_pos hp') (log_pos hq')
  have hn : 0 < r.num := Rat.num_pos.mpr (by exact_mod_cast hr')
  rw [Rat.cast_def, div_eq_div_iff (by exact_mod_cast r.den_pos.ne') (log_pos hq').ne'] at hr
  have h : p ^ r.den = q ^ r.num.toNat := by
    suffices (p : ℝ) ^ r.den = (q : ℝ) ^ r.num.toNat by exact_mod_cast this
    rw [← exp_log (show (0 : ℝ) < p by linarith), ← exp_log (show (0 : ℝ) < q by linarith),
      ← exp_nat_mul, ← exp_nat_mul, ← Int.cast_natCast r.num.toNat, Int.toNat_of_nonneg hn.le,
      hr, mul_comm]
  exact (Nat.one_lt_pow r.den_pos.ne' hp).ne'
    ((hc.pow r.den r.num.toNat).eq_one_of_dvd (dvd_of_eq h))

theorem no_prime_clock (s : ℝ) (m n : ℤ) (hm : log 2 = m * s) (hn : log 3 = n * s) :
    False := by
  have h : Irrational (log 2 / log 3) := by
    exact_mod_cast log_ratio_irrational (p := 2) (q := 3) (by decide) (by decide) (by decide)
  have hs : s ≠ 0 := by
    intro he
    rw [he, mul_zero] at hm
    exact (log_pos (by norm_num : (1 : ℝ) < 2)).ne' hm
  apply h.ne_rational m n
  rw [hm, hn, mul_div_mul_right _ _ hs]

/-- This counts labels once each, with no extra degeneracy. -/
theorem level_count {d b T : ℝ} (hd : 0 < d) (hb : 0 ≤ b) (hT : 0 ≤ T)
    (s : Finset ℕ) (hs : ∀ k ∈ s, d * (k + b) ≤ T) : (s.card : ℝ) ≤ T / d + 1 := by
  have h : s ⊆ Finset.range (⌊T / d⌋₊ + 1) := by
    intro k hk
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.le_floor
    rw [le_div_iff₀ hd]
    nlinarith [hs k hk]
  have hc := Finset.card_le_card h
  rw [Finset.card_range] at hc
  exact le_trans (by exact_mod_cast hc) (add_le_add_left (Nat.floor_le (div_nonneg hT hd.le)) 1)

theorem level_count_lt_log {d b a : ℝ} (hd : 0 < d) (hb : 0 ≤ b) (ha : 0 < a) :
    ∀ᶠ T : ℝ in atTop, ∀ s : Finset ℕ, (∀ k ∈ s, d * (k + b) ≤ T) →
      (s.card : ℝ) < a * T * log T := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    tendsto_log_atTop.eventually (eventually_gt_atTop ((d⁻¹ + 1) / a))] with T hT hl
  intro s hs
  have hT' : 0 < T := by linarith
  apply lt_of_le_of_lt (level_count hd hb hT'.le s hs)
  rw [div_eq_mul_inv]
  linarith [mul_lt_mul_of_pos_left ((div_lt_iff₀ ha).mp hl) hT']

end TDCSG.Physics.Spectral

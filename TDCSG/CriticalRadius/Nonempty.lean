/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.NumberTheory.Niven
public import TDCSG.CriticalRadius.Algebraicity
public import TDCSG.CriticalRadius.ChordReach
public import TDCSG.CriticalRadius.LensBranch

/-!
# Orders with a nonempty set of infinite-group radii

For every order at least seven, two words act on a bounded segment as translations by
incommensurable lengths in opposite directions. A sufficiently large radius lets us iterate these
translations to obtain an infinite orbit. Together with the fivefold result and the finite cases,
this identifies exactly the orders whose critical radius is the infimum of a nonempty set.
-/

@[expose] public section

open Complex Metric Relation Set
open scoped Real goldenRatio

namespace TDCSG.CriticalRadius

private def forwardWord : List Letter := [.aInv, .b]

private def backwardWord : List Letter := [.aInv, .bInv, .a, .a, .a, .bInv]

private theorem globalWord_forwardWord (n : ℕ) (z : ℂ) :
    globalWord n forwardWord z = z + 2 * (1 - Letter.factor n .a) := by
  have hi : exp (2 * π * I / n) = (exp (-(2 * π * I / n)))⁻¹ := by simp [Complex.exp_neg]
  have hne := exp_ne_zero (-(2 * π * I / n))
  simp only [forwardWord, globalWord, Letter.glob, Letter.center, Letter.factor, leftCenter,
    rightCenter, hi]
  generalize exp (-(2 * π * I / n)) = u at hne ⊢
  field_simp
  ring

private theorem globalWord_backwardWord (n : ℕ) (z : ℂ) :
    globalWord n backwardWord z =
      z - (Letter.factor n .a + (Letter.factor n .a)⁻¹) * (2 * (1 - Letter.factor n .a)) := by
  have hi : exp (2 * π * I / n) = (exp (-(2 * π * I / n)))⁻¹ := by simp [Complex.exp_neg]
  have hne := exp_ne_zero (-(2 * π * I / n))
  simp only [backwardWord, globalWord, Letter.glob, Letter.center, Letter.factor, leftCenter,
    rightCenter, hi]
  generalize exp (-(2 * π * I / n)) = u at hne ⊢
  field_simp
  ring

private theorem norm_letterCenter (l : Letter) : ‖l.center‖ = 1 := by
  cases l <;> simp [Letter.center, leftCenter, rightCenter]

private theorem norm_glob_le (n : ℕ) (l : Letter) (z : ℂ) : ‖l.glob n z‖ ≤ ‖z‖ + 2 := by
  calc
    ‖l.glob n z‖ ≤ ‖l.center‖ + ‖l.factor n * (z - l.center)‖ := norm_add_le _ _
    _ ≤ ‖z‖ + 2 := by
      have h := norm_sub_le z l.center
      rw [norm_letterCenter] at h
      rw [norm_letterCenter, norm_mul, Letter.norm_factor, one_mul]
      linarith

private theorem applyWord_eq_globalWord_of_norm_le {n : ℕ} {r : ℝ} (w : List Letter) (z : ℂ)
    (h : ‖z‖ + 2 * (w.length : ℝ) + 1 ≤ r) : applyWord n r w z = globalWord n w z := by
  induction w generalizing z with
  | nil => rfl
  | cons l w ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h
    have hz : z ∈ closedBall l.center r := by
      rw [mem_closedBall, dist_eq_norm]
      have hb := norm_sub_le z l.center
      rw [norm_letterCenter] at hb
      linarith [Nat.cast_nonneg (α := ℝ) w.length]
    rw [applyWord, globalWord, Letter.perm_apply_of_mem hz]
    exact ih _ (by linarith [norm_glob_le n l z])

/-- At radius `29`, two fixed words translate a common segment by incommensurable steps. -/
theorem translations_twentyNine_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    let τ : ℝ := 2 * Real.cos (2 * π / n)
    let v : ℂ := 2 * (1 - Letter.factor n .a)
    1 < τ ∧ Irrational τ ∧ v ≠ 0 ∧
      (∀ x ∈ Ico (0 : ℝ) (τ + 1),
        applyWord n 29 [.aInv, .b] (x * v) = ((x + 1 : ℝ) : ℂ) * v) ∧
      (∀ x ∈ Ico (0 : ℝ) (τ + 1),
        applyWord n 29 [.aInv, .bInv, .a, .a, .a, .bInv] (x * v) = ((x - τ : ℝ) : ℂ) * v) := by
  let θ : ℝ := 2 * π / n
  let τ : ℝ := 2 * Real.cos θ
  let u : ℂ := Letter.factor n .a
  let v : ℂ := 2 * (1 - u)
  have hnR : (6 : ℝ) < n := by exact_mod_cast (show 6 < n by omega)
  have hθ₀ : 0 < θ := by dsimp [θ]; positivity
  have hθ₁ : θ < π / 3 := by
    calc
      θ < 2 * π / 6 := div_lt_div_of_pos_left (by positivity) (by norm_num) hnR
      _ = π / 3 := by ring
  have hτ₁ : 1 < τ := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hθ₀.le (by linarith [Real.pi_pos]) hθ₁
    rw [Real.cos_pi_div_three] at this
    dsimp [τ]
    linarith
  have hτ₂ : τ < 2 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0)
      (hθ₁.le.trans (by linarith [Real.pi_pos])) hθ₀
    rw [Real.cos_zero] at this
    dsimp [τ]
    linarith
  have hτalg : IsIntegral ℤ τ := by
    have hcast : ((2 / (n : ℚ) : ℚ) : ℝ) * π = θ := by
      push_cast
      dsimp [θ]
      ring
    rw [show τ = 2 * Real.cos θ from rfl, ← hcast]
    exact Real.isIntegral_two_mul_cos_rat_mul_pi _
  have hτirr : Irrational τ := by
    intro hrat
    obtain ⟨j, hj⟩ : τ ∈ range (Int.cast : ℤ → ℝ) := hτalg.mem_range_ratCast_iff.1 hrat
    have hj₁ : (1 : ℤ) < j := by exact_mod_cast (show (1 : ℝ) < j from hj.symm ▸ hτ₁)
    have hj₂ : j < (2 : ℤ) := by exact_mod_cast (show (j : ℝ) < 2 from hj.symm ▸ hτ₂)
    omega
  have hτu : (τ : ℂ) = u + u⁻¹ := by
    have hue : u = exp (-((θ : ℂ) * I)) := by
      simp only [u, Letter.factor, θ, ofReal_div, ofReal_mul, ofReal_ofNat, ofReal_natCast]
      congr 2
      ring
    rw [hue, Complex.exp_neg, inv_inv]
    simp only [τ, ofReal_mul, ofReal_ofNat, ofReal_cos, Complex.cos]
    rw [neg_mul, Complex.exp_neg]
    ring
  have hv : v ≠ 0 := by
    refine mul_ne_zero (by norm_num) (sub_ne_zero.2 fun h ↦ hτ₂.ne ?_)
    rw [← Complex.ofReal_inj, hτu, ← h]
    norm_num
  have hvnorm : ‖v‖ ≤ 4 := by
    have h := norm_sub_le (1 : ℂ) u
    rw [norm_one, show ‖u‖ = 1 from Letter.norm_factor n .a] at h
    simp only [v, norm_mul, norm_ofNat]
    linarith
  have hnorm (x : ℝ) (hx : x ∈ Ico (0 : ℝ) (τ + 1)) : ‖(x : ℂ) * v‖ ≤ 12 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1]
    have hx' : x ≤ 3 := by linarith [hx.2]
    calc
      x * ‖v‖ ≤ 3 * 4 := mul_le_mul hx' hvnorm (norm_nonneg _) (by norm_num)
      _ = 12 := by norm_num
  have hfwd (x : ℝ) (hx : x ∈ Ico (0 : ℝ) (τ + 1)) :
      applyWord n 29 forwardWord (x * v) = ((x + 1 : ℝ) : ℂ) * v := by
    rw [applyWord_eq_globalWord_of_norm_le, globalWord_forwardWord]
    · change (x : ℂ) * v + v = _
      push_cast
      ring
    · have hlen : forwardWord.length = 2 := rfl
      rw [hlen]
      norm_num only [Nat.cast_ofNat]
      linarith only [hnorm x hx]
  have hbwd (x : ℝ) (hx : x ∈ Ico (0 : ℝ) (τ + 1)) :
      applyWord n 29 backwardWord (x * v) = ((x - τ : ℝ) : ℂ) * v := by
    rw [applyWord_eq_globalWord_of_norm_le, globalWord_backwardWord]
    · change (x : ℂ) * v - (u + u⁻¹) * v = _
      push_cast
      rw [hτu]
      ring
    · have hlen : backwardWord.length = 6 := rfl
      rw [hlen]
      norm_num only [Nat.cast_ofNat]
      linarith only [hnorm x hx]
  exact ⟨hτ₁, hτirr, hv, hfwd, hbwd⟩

/-- At radius `29`, orders at least seven have infinitely many reachable parameters on
the chord through zero directed by the forward translation. -/
theorem exists_infinite_chordReach_twentyNine_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    ∃ W : List (List Letter), 2 * (1 - Letter.factor n .a) ≠ 0 ∧
      {s | ChordReach n 29 0 (2 * (1 - Letter.factor n .a)) W 0 s}.Infinite := by
  let τ : ℝ := 2 * Real.cos (2 * π / n)
  obtain ⟨hτ₁, hτirr, hv, hfwd, hbwd⟩ := translations_twentyNine_of_seven_le hn
  refine ⟨[forwardWord, backwardWord], hv, ?_⟩
  refine infinite_chordReach_of_wrapped_translation (a := 0) (b := τ + 1) (δ := 1)
    ⟨le_rfl, by linarith⟩ zero_lt_one (by linarith) ?_ ?_ ?_
  · intro x hx _
    exact ReflTransGen.single ⟨forwardWord, by simp, by
      simpa only [zero_add, forwardWord] using hfwd x hx⟩
  · intro x hx _
    exact ReflTransGen.single ⟨backwardWord, by simp, by
      simpa only [zero_add, backwardWord, show x + 1 - (τ + 1 - 0) = x - τ by ring] using hbwd x hx⟩
  · intro k m hmixed
    simp only [mul_one, sub_zero] at hmixed
    by_contra hk
    have hm : m ≠ 0 := by
      rintro rfl
      exact hk (by exact_mod_cast (show (k : ℝ) = 0 by simpa using hmixed))
    have hτ' : Irrational (τ + 1) := by simpa using hτirr.add_intCast 1
    apply hτ'.ne_rational (-k) m
    push_cast
    rw [eq_div_iff (by exact_mod_cast hm : (m : ℝ) ≠ 0)]
    linear_combination hmixed

/-- For every matching rotation order at least seven, the orbit of zero is infinite at radius
`29`. -/
theorem infinite_orbit_zero_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    (orbit n n 29 29 0).Infinite := by
  obtain ⟨_, hv, hreach⟩ := exists_infinite_chordReach_twentyNine_of_seven_le hn
  exact infinite_orbit_of_infinite_chordReach hv hreach

/-- Orders at least seven have an infinite group at radius `29`. -/
theorem twentyNine_mem_infiniteRadii_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    29 ∈ infiniteRadii n :=
  infinite_GG_of_infinite_orbit (infinite_orbit_zero_of_seven_le hn)

/-- There exists an infinite group at some radius exactly for order five and the orders at
least seven. -/
theorem infiniteRadii_nonempty_iff {n : ℕ} : (infiniteRadii n).Nonempty ↔ n = 5 ∨ 7 ≤ n := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra h'
    have hn₆ : n ≤ 6 := by omega
    have hn₅ : n ≠ 5 := fun e ↦ h' (.inl e)
    have hsmall : n ∈ ({0, 1, 2, 3, 4, 6} : Finset ℕ) := by interval_cases n <;> simp_all
    exact h.ne_empty (infiniteRadii_eq_empty_of_mem_small_orders hsmall)
  · rcases h with rfl | hn
    · exact ⟨√(3 + φ), infinite_GG_five le_rfl⟩
    · exact ⟨29, twentyNine_mem_infiniteRadii_of_seven_le hn⟩

/-- Universal algebraicity reduces to the rotation orders at least seven. -/
theorem algebraicity_iff_of_seven_le :
    Algebraicity ↔ ∀ n : ℕ, 7 ≤ n → IsAlgebraic ℚ (criticalRadius n) := by
  rw [algebraicity_iff_of_nonempty]
  refine ⟨fun h n hn ↦ h n (infiniteRadii_nonempty_iff.2 (.inr hn)), fun h n hn ↦ ?_⟩
  rcases infiniteRadii_nonempty_iff.1 hn with rfl | hn
  · exact isAlgebraic_criticalRadius_five
  · exact h n hn

/-- Universal algebraicity reduces to orders at least seven other than eight, ten, and twelve. -/
theorem algebraicity_iff_remaining_orders :
    Algebraicity ↔ ∀ n : ℕ, 7 ≤ n → n ∉ ({8, 10, 12} : Finset ℕ) →
      IsAlgebraic ℚ (criticalRadius n) := by
  rw [algebraicity_iff_of_seven_le]
  refine ⟨fun h n hn _ ↦ h n hn, fun h n hn ↦ ?_⟩
  by_cases hm : n ∈ ({8, 10, 12} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact isAlgebraic_criticalRadius_eight
    · exact isAlgebraic_criticalRadius_ten
    · exact isAlgebraic_criticalRadius_twelve
  · exact h n hn hm

/-- Among the remaining orders it suffices to consider those whose origin orbit is finite at
the lower bound `‖2 - exp (-2πi / n)‖`. -/
theorem algebraicity_iff_remaining_orders_of_finite_origin_orbit :
    Algebraicity ↔ ∀ n : ℕ, 7 ≤ n → n ∉ ({8, 10, 12} : Finset ℕ) →
      let g := ‖(2 : ℂ) - exp (-(2 * π * I / (n : ℂ)))‖
      (orbit n n g g 0).Finite → IsAlgebraic ℚ (criticalRadius n) := by
  rw [algebraicity_iff_remaining_orders]
  refine ⟨fun h n hn hm _ ↦ h n hn hm, fun h n hn hm ↦ ?_⟩
  let g := ‖(2 : ℂ) - exp (-(2 * π * I / (n : ℂ)))‖
  by_cases hfin : (orbit n n g g 0).Finite
  · exact h n hn hm hfin
  · exact isAlgebraic_criticalRadius_of_infinite_origin_orbit_at_norm_two_sub_exp hfin

end TDCSG.CriticalRadius

end

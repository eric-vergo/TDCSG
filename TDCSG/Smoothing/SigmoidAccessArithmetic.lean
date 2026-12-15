/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.Profiles
import TDCSG.Physics.ExponentialGramSix

/-! # Eight opposite readings on a rotation orbit

An open region of starting points avoids the low orders and guarantees
a nonzero middle increment in the opposite squared radius.
-/

public section

open Set

namespace TDCSG.Smoothing.SigmoidAccess

private noncomputable def rationals : Subfield ℝ := (Rat.castHom ℝ).fieldRange

private theorem mem_rationals {x : ℝ} : x ∈ rationals ↔ ¬Irrational x :=
  RingHom.mem_fieldRange.trans ⟨fun ⟨q, hq⟩ h ↦ h.ne_rat q hq.symm,
    fun h ↦ (exists_rat_of_not_irrational h).imp fun _ hq ↦ hq.symm⟩

/-- Seven consecutive exponentials of a second-order recurrence detect
irrationality when the middle increment is nonzero and the trace has three
rationally independent powers. -/
theorem exists_irrational_exp_of_recurrence {u : ℝ} {a : ℕ → ℝ}
    (hu : LinearIndependent ℚ ![(1 : ℝ), u, u ^ 2]) (ha : a 3 ≠ 0)
    (hr : ∀ j < 5, u * a (j + 1) = a j + a (j + 2)) :
    ∃ j : ℕ, j ≤ 6 ∧ Irrational (Real.exp (a j)) := by
  by_contra! h
  have hq (j : ℕ) (hj : j ≤ 6) : Real.exp (a j) ∈ rationals :=
    mem_rationals.mpr (h j hj)
  have hadd {x y : ℝ} (hx : Real.exp x ∈ rationals) (hy : Real.exp y ∈ rationals) :
      Real.exp (x + y) ∈ rationals := by
    rw [Real.exp_add]
    exact rationals.mul_mem hx hy
  have hmul (k : ℕ) {x : ℝ} (hx : Real.exp x ∈ rationals) :
      Real.exp (k * x) ∈ rationals := by
    rw [Real.exp_nat_mul]
    exact rationals.pow_mem hx k
  have h1 : u * a 3 = a 2 + a 4 := hr 2 (by decide)
  have h2 : u ^ 2 * a 3 = a 1 + 2 * a 3 + a 5 := by
    linear_combination u * h1 + hr 1 (by decide) + hr 3 (by decide)
  have h3 : u ^ 3 * a 3 = a 0 + 3 * a 2 + 3 * a 4 + a 6 := by
    linear_combination u * h2 + hr 0 (by decide) + 2 * h1 + hr 4 (by decide)
  have hexp (j : ℕ) (hj : j ≤ 3) : Real.exp (a 3 * u ^ j) ∈ rationals := by
    interval_cases j
    · simpa using hq 3 (by decide)
    · rw [pow_one, mul_comm, h1]
      exact hadd (hq 2 (by decide)) (hq 4 (by decide))
    · rw [mul_comm, h2]
      exact hadd (hadd (hq 1 (by decide)) (hmul 2 (hq 3 (by decide)))) (hq 5 (by decide))
    · rw [mul_comm, h3]
      exact hadd (hadd (hadd (hq 0 (by decide)) (hmul 3 (hq 2 (by decide))))
        (hmul 3 (hq 4 (by decide)))) (hq 6 (by decide))
  obtain ⟨j, hj, hi⟩ := TDCSG.Physics.ExponentialGram.irrational_pow_le_three
    (abs_pos.mpr ha) hu
  apply mem_rationals.mp _ hi
  by_cases hp : 0 ≤ a 3
  · simpa only [abs_of_nonneg hp] using hexp j hj
  · rw [abs_of_neg (lt_of_not_ge hp), neg_mul, Real.exp_neg]
    exact rationals.inv_mem (hexp j hj)

private theorem sq_norm_sub_one (z : ℂ) : ‖z - 1‖ ^ 2 = ‖z‖ ^ 2 + 1 - 2 * z.re := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq]
  simp

private theorem radius_increment_recurrence {ξ z : ℂ} (hξ : ‖ξ‖ = 1) (h : ℝ) (j : ℕ) :
    let r := fun k : ℕ ↦ ‖ξ ^ k * z - 1‖ ^ 2
    let a := fun k : ℕ ↦ (r (k + 1) - r k) / h
    (2 * ξ.re) * a (j + 1) = a j + a (j + 2) := by
  have hne : ξ ≠ 0 := by intro he; simp [he] at hξ
  have htrace : ((2 * ξ.re : ℝ) : ℂ) * ξ = ξ ^ 2 + 1 := by
    rw [← Complex.add_conj, ← Complex.inv_eq_conj hξ, add_mul, inv_mul_cancel₀ hne, pow_two]
  have hre (k : ℕ) :
      (2 * ξ.re) * (ξ ^ (k + 1) * z).re = (ξ ^ k * z).re + (ξ ^ (k + 2) * z).re := by
    have he : ((2 * ξ.re : ℝ) : ℂ) * (ξ ^ (k + 1) * z) =
        ξ ^ k * z + ξ ^ (k + 2) * z := by
      rw [show k + 1 = 1 + k by omega, pow_add, pow_one, mul_assoc ξ, ← mul_assoc, htrace,
        pow_add]
      ring
    simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using congrArg Complex.re he
  dsimp only
  simp only [sq_norm_sub_one, norm_mul, norm_pow, hξ, one_pow, one_mul, ← add_div, ← mul_div_assoc]
  congr 1
  linear_combination 2 * hre j - 2 * hre (j + 1)

/-- A rational logistic reading with a nonzero rational multiplier has
rational odds. -/
private theorem exp_mem_rationals_of_reading {s R h r : ℝ} {n : ℕ}
    (hs : s ∈ rationals) (hs₀ : s ≠ 0) (hn : n ≠ 0)
    (hr : logisticTurns (· ^ 2) s n R h r ∈ rationals) :
    Real.exp ((r ^ 2 - R ^ 2) / h) ∈ rationals := by
  let x := logisticTurns (· ^ 2) s n R h r
  let E := Real.exp ((r ^ 2 - R ^ 2) / h)
  have hn₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hd : (n : ℝ) * (1 + E) ≠ 0 := mul_ne_zero hn₀ (by dsimp [E]; positivity)
  have hx : x ≠ 0 := div_ne_zero hs₀ hd
  have he : E = s / ((n : ℝ) * x) - 1 := by
    have hx' : x * ((n : ℝ) * (1 + E)) = s := div_mul_cancel₀ s hd
    apply eq_sub_of_add_eq
    rw [eq_div_iff (mul_ne_zero hn₀ hx)]
    linear_combination hx'
  change E ∈ rationals
  rw [he]
  exact rationals.sub_mem (rationals.div_mem hs (rationals.mul_mem (natCast_mem rationals n) hr))
    rationals.one_mem

/-- One of eight consecutive opposite squared-radius logistic readings is
irrational under a nondegenerate middle increment and an independent trace.
The signed multiplier may be any nonzero rational. -/
theorem exists_irrational_logistic_reading {ξ z : ℂ} {n : ℕ} {s R h : ℝ}
    (hξ : ‖ξ‖ = 1) (hs : ¬Irrational s) (hs₀ : s ≠ 0) (hn : n ≠ 0) (hh : h ≠ 0)
    (hd : ‖ξ ^ 3 * z - 1‖ ≠ ‖ξ ^ 4 * z - 1‖)
    (hu : LinearIndependent ℚ ![(1 : ℝ), 2 * ξ.re, (2 * ξ.re) ^ 2]) :
    ∃ j : ℕ, j ≤ 7 ∧ Irrational (logisticTurns (· ^ 2) s n R h ‖ξ ^ j * z - 1‖) := by
  let r (j : ℕ) := ‖ξ ^ j * z - 1‖
  let a (j : ℕ) := (r (j + 1) ^ 2 - r j ^ 2) / h
  have ha : a 3 ≠ 0 := by
    refine div_ne_zero (sub_ne_zero.mpr ?_) hh
    exact fun he ↦ hd ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.symm)
  obtain ⟨j, hj, hi⟩ := exists_irrational_exp_of_recurrence hu ha
    (fun k _ ↦ radius_increment_recurrence hξ h k)
  by_contra! hq
  have hE (k : ℕ) (hk : k ≤ 7) : Real.exp ((r k ^ 2 - R ^ 2) / h) ∈ rationals :=
    exp_mem_rationals_of_reading (mem_rationals.mpr hs) hs₀ hn (mem_rationals.mpr (hq k hk))
  apply mem_rationals.mp _ hi
  rw [show a j = (r (j + 1) ^ 2 - R ^ 2) / h - (r j ^ 2 - R ^ 2) / h by
    dsimp [a]; rw [← sub_div]; ring_nf, Real.exp_sub]
  exact rationals.div_mem (hE (j + 1) (by omega)) (hE j (by omega))

private theorem phase_pow_ne_one_of_irrational {t : ℝ} (ht : Irrational t)
    {j : ℕ} (hj : 1 ≤ j) : phase t ^ j ≠ 1 := by
  rw [← phase_nat_mul]
  intro he
  obtain ⟨m, hm⟩ := phase_eq_one_iff.mp he
  have hj₀ : (j : ℝ) ≠ 0 := by positivity
  have he : t = (m : ℝ) / j := (eq_div_iff hj₀).mpr (by rwa [mul_comm])
  exact ht.ne_rat ((m : ℚ) / j) (by simpa using he)

private theorem exists_irrational_radius {f : ℝ → ℝ} (hcf : Continuous f)
    (hif : InjOn f (Ioi 0)) :
    ∃ r : ℝ, 1 < r ∧ Irrational (f r) := by
  have hne : f 2 ≠ f 3 := fun he ↦ (by norm_num : (2 : ℝ) ≠ 3)
    (hif (by norm_num) (by norm_num) he)
  obtain ⟨t, ht, hmin, hmax⟩ :=
    exists_irrational_btwn (min_lt_max.mpr hne)
  obtain ⟨r, hr, rfl⟩ := intermediate_value_uIcc
    (a := (2 : ℝ)) (b := 3) hcf.continuousOn
    (show t ∈ uIcc (f 2) (f 3) from ⟨hmin.le, hmax.le⟩)
  have hr₂ : 2 ≤ r := by
    rw [uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hr
    exact hr.1
  exact ⟨r, by linarith, ht⟩

/-- There is a nonempty open set where the left radius is neither zero nor
one, the left phase avoids orders up to twelve, and the third and fourth
opposite radii differ. -/
theorem exists_open_region {f : ℝ → ℝ} (hcf : Continuous f) (hif : InjOn f (Ioi 0)) :
    ∃ U : Set ℂ, IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U,
      let ξ := phase (f ‖z‖)
      z ≠ 0 ∧ ‖z‖ ≠ 1 ∧ (∀ j : ℕ, 1 ≤ j → j ≤ 12 → ξ ^ j ≠ 1) ∧
        ‖ξ ^ 3 * z - 1‖ ≠ ‖ξ ^ 4 * z - 1‖ := by
  let P (z : ℂ) := phase (f ‖z‖)
  let U : Set ℂ := {z | z ≠ 0} ∩ {z | ‖z‖ ≠ 1} ∩
    (⋂ j ∈ Finset.Icc 1 12, {z : ℂ | P z ^ j ≠ 1}) ∩
    {z | ‖P z ^ 3 * z - 1‖ ≠ ‖P z ^ 4 * z - 1‖}
  have hP : Continuous P := continuous_phase.comp (hcf.comp continuous_norm)
  have hU : IsOpen U := by
    apply IsOpen.inter
    · exact (isOpen_ne.inter (isOpen_ne_fun continuous_norm continuous_const)).inter
        (isOpen_biInter_finset fun j _ ↦ isOpen_ne_fun (hP.pow j) continuous_const)
    · exact isOpen_ne_fun
        ((((hP.pow 3).mul continuous_id).sub continuous_const).norm)
        ((((hP.pow 4).mul continuous_id).sub continuous_const).norm)
  refine ⟨U, hU, ?_, ?_⟩
  · obtain ⟨r, hr, hir⟩ := exists_irrational_radius hcf hif
    let ξ := phase (f r)
    let z : ℂ := (r : ℂ) / ξ ^ 3
    have hr₀ : 0 < r := zero_lt_one.trans hr
    have hz : ‖z‖ = r := by simp [z, ξ, norm_pow, abs_of_pos hr₀]
    have hξ : ξ ≠ 0 := by
      intro he
      have hn := norm_phase (f r)
      change ‖ξ‖ = 1 at hn
      simp [he] at hn
    have h3 : ξ ^ 3 * z = (r : ℂ) := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ (pow_ne_zero _ hξ)
    have h4 : ξ ^ 4 * z = ξ * (r : ℂ) := by rw [pow_succ', mul_assoc, h3]
    have hξ₁ : ξ ≠ 1 := by simpa using phase_pow_ne_one_of_irrational hir (j := 1) le_rfl
    have hre : ξ.re < 1 := by
      have hp := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hξ₁)) 2
      rw [sq_norm_sub_one, show ‖ξ‖ = 1 from norm_phase _] at hp
      linarith
    have hnorm : ‖(r : ℂ) - 1‖ ≠ ‖ξ * (r : ℂ) - 1‖ := by
      intro he
      have he' := congrArg (· ^ 2 : ℝ → ℝ) he
      simp only [sq_norm_sub_one, norm_mul, show ‖ξ‖ = 1 from norm_phase _, one_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at he'
      nlinarith [mul_pos (sub_pos.mpr hre) hr₀]
    refine ⟨z, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    · exact fun he ↦ hr₀.ne' (by simpa [he] using hz.symm)
    · exact hz.trans_ne hr.ne'
    · exact mem_iInter₂.mpr fun j hj ↦ by
        have hj₁ : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        simpa only [mem_ofPred_eq, P, hz] using phase_pow_ne_one_of_irrational hir hj₁
    · simpa only [mem_ofPred_eq, P, hz, ← show ξ = phase (f r) from rfl, h3, h4] using hnorm
  · intro z hz
    exact ⟨hz.1.1.1, hz.1.1.2,
      fun j hj₁ hj₁₂ ↦ mem_iInter₂.mp hz.1.2 j (Finset.mem_Icc.mpr ⟨hj₁, hj₁₂⟩), hz.2⟩

end TDCSG.Smoothing.SigmoidAccess

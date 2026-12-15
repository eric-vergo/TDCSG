/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ExceptionalReadingPrincipal

/-!
# A collision of two principal rows

Inclusion-exclusion gives a four-term formula comparing a prime with a product of two
distinct primes. The levels five and seventy-seven reverse order inside the open disk.
-/

@[expose] public section

noncomputable section

namespace TDCSG.Continuation.ExceptionalReading

open Finset

variable {n m p q s : ℕ} {r x y : ℝ}

/-- A single strict separation witnesses inequivalence at the level of rows. -/
theorem inequivalent_of_ne {χ : DirichletCharacter ℂ n} {ψ : DirichletCharacter ℂ m}
    (h : reading χ r ≠ reading ψ r) : Inequivalent χ ψ := by
  refine fun he ↦ h ?_
  rw [reading, reading]
  rcases he with he | he
  · simp only [he]
  conv_rhs => rw [← Complex.conj_re, Complex.conj_tsum]
  simp only [he, map_mul, map_pow, Complex.conj_ofReal]

/-- Strictly opposite signs give an interior crossing. -/
theorem crossing (hn : 0 < n) (hm : 0 < m) (hx : 0 < x) (hy : y < 1) (hxy : x < y)
    (h : (principal n x - principal m x) * (principal n y - principal m y) < 0) :
    ∃ r ∈ Set.Ioo x y, principal n r = principal m r := by
  let f (r : ℝ) := principal n r - principal m r
  have hc : ContinuousOn f (Set.Icc x y) :=
    ((continuousOn_principal hn).sub (continuousOn_principal hm)).mono
      (fun _ hr ↦ ⟨hx.trans_le hr.1, hr.2.trans_lt hy⟩)
  change f x * f y < 0 at h
  suffices (0 : ℝ) ∈ f '' Set.Ioo x y by
    obtain ⟨r, hr, he⟩ := this
    exact ⟨r, hr, sub_eq_zero.mp he⟩
  rcases lt_or_ge (f x) 0 with hl | hl
  · have hu : 0 < f y := by
      by_contra! hle
      exact h.not_ge (mul_nonneg_of_nonpos_of_nonpos hl.le hle)
    exact intermediate_value_Ioo hxy.le hc ⟨hl, hu⟩
  have h' : f x ≠ 0 := fun he ↦ by simp [he] at h
  have hu : f y < 0 := by
    by_contra! hle
    exact h.not_ge (mul_nonneg hl hle)
  exact intermediate_value_Ioo' hxy.le hc ⟨hu, hl.lt_of_ne h'.symm⟩

/-- Total weight of the positive multiples of `p`. -/
def multiples (p : ℕ) (r : ℝ) : ℝ := r ^ p / (1 - r ^ p)

theorem hasSum_multiples (hp : 0 < p) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun i : ℕ ↦ if p ∣ i + 1 then r ^ (i + 1) else 0) (multiples p r) := by
  let f (i : ℕ) := if p ∣ i then r ^ i else 0
  have hi : Function.Injective (fun i : ℕ ↦ p * i) := fun _ _ ↦ Nat.mul_left_cancel hp
  have hz (i : ℕ) (h : i ∉ Set.range fun j : ℕ ↦ p * j) : f i = 0 := by
    have hd : ¬ p ∣ i := fun ⟨j, hj⟩ ↦ h ⟨j, hj.symm⟩
    simp [f, hd]
  have hl := pow_lt_one₀ hr.1.le hr.2 hp.ne'
  have hs : HasSum f (1 - r ^ p)⁻¹ := by
    apply (hi.hasSum_iff hz).mp
    apply (hasSum_geometric_of_lt_one (pow_nonneg hr.1.le _) hl).congr_fun
    intro i
    simp [f, pow_mul]
  have he : (1 - r ^ p)⁻¹ - ∑ i ∈ range 1, f i = multiples p r := by
    simp [f, multiples]
    field_simp
    ring
  exact he ▸ (hasSum_nat_add_iff' 1).mpr hs

/-- Compare a prime level with a product of two distinct prime levels. -/
theorem prime_comparison (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hne : q ≠ s) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    principal p r - principal (q * s) r =
      multiples q r + multiples s r - multiples (q * s) r - multiples p r := by
  have hc := (Nat.coprime_primes hq hs).mpr hne
  have hu := Nat.mul_pos hq.pos hs.pos
  have hd (i : ℕ) : q * s ∣ i ↔ q ∣ i ∧ s ∣ i :=
    ⟨fun h ↦ ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
      fun h ↦ hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  have ht := (((hasSum_multiples hq.pos hr).add (hasSum_multiples hs.pos hr)).sub
    (hasSum_multiples hu hr)).sub (hasSum_multiples hp.pos hr)
  apply ((hasSum_principal hp.pos hr).sub (hasSum_principal hu hr)).unique
  apply ht.congr_fun
  intro i
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_comm (n := i + 1),
    hp.coprime_iff_not_dvd, hq.coprime_iff_not_dvd, hs.coprime_iff_not_dvd, hd]
  by_cases h₁ : p ∣ i + 1 <;> by_cases h₂ : q ∣ i + 1 <;> by_cases h₃ : s ∣ i + 1 <;>
    simp [h₁, h₂, h₃]

theorem five_seventySeven_signs :
    principal 5 (9 / 10) < principal 77 (9 / 10) ∧
      principal 77 (19 / 20) < principal 5 (19 / 20) := by
  have h (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :=
    prime_comparison (p := 5) (q := 7) (s := 11) (by decide) (by decide) (by decide)
      (by decide) hx
  constructor
  · apply sub_neg.mp
    rw [show 77 = 7 * 11 by decide, h _ (by norm_num)]
    norm_num [multiples]
  · apply sub_pos.mp
    rw [show 77 = 7 * 11 by decide, h _ (by norm_num)]
    norm_num [multiples]

/-- An algebraic irrational tie between principal rows with different supports. -/
theorem five_seventySeven :
    ∃ r ∈ Set.Ioo (9 / 10 : ℝ) (19 / 20), principal 5 r = principal 77 r ∧
      IsAlgebraic ℚ r ∧ Irrational r := by
  obtain ⟨hl, hu⟩ := five_seventySeven_signs
  obtain ⟨r, hr, he⟩ := crossing (n := 5) (m := 77) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num)
    (mul_neg_of_neg_of_pos (sub_neg.mpr hl) (sub_pos.mpr hu))
  have hi := inequivalent_of_ne (χ := (1 : DirichletCharacter ℂ 5))
    (ψ := (1 : DirichletCharacter ℂ 77)) (r := 9 / 10) hl.ne
  exact ⟨r, hr, he, algebraic_irrational hi ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, he⟩⟩

end TDCSG.Continuation.ExceptionalReading

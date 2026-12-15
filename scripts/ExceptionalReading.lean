/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Continuation
import Mathlib.Algebra.AlgebraicCard

open ComplexConjugate TDCSG.Continuation TDCSG.Continuation.ExceptionalReading

namespace ExceptionalReadingChecks

noncomputable section

variable {n m p : ℕ} {r : ℝ}

/-- One transcendental weight works simultaneously for all pairs of positive levels. -/
theorem transcendental_reading_iff [NeZero n] [NeZero m] (χ : DirichletCharacter ℂ n)
    (ψ : DirichletCharacter ℂ m) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (ht : Transcendental ℚ r) :
    reading χ r = reading ψ r ↔ (∀ i : ℕ, χ i = ψ i) ∨ ∀ i : ℕ, χ i = conj (ψ i) := by
  constructor
  · intro he
    by_contra h
    exact ht (algebraic_irrational (χ := χ) (ψ := ψ) h (r := r) ⟨hr, he⟩).1
  · intro h
    by_contra he
    exact inequivalent_of_ne he h

def globalTies := {r : ℝ | ∃ (n m : ℕ) (_ : NeZero n) (_ : NeZero m)
    (χ : DirichletCharacter ℂ n) (ψ : DirichletCharacter ℂ m),
    Inequivalent χ ψ ∧ r ∈ ties χ ψ}

theorem global_size : globalTies.Countable ∧ globalTies.Infinite ∧
    ∀ a : ℝ, 0 ≤ a → a < 1 → (globalTies ∩ Set.Ioo a 1).Infinite := by
  have hi (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1) : (globalTies ∩ Set.Ioo a 1).Infinite := by
    let s := globalTies ∩ Set.Ioo a 1
    intro hf
    obtain ⟨n, m, hn, hm, h, z, hz, he⟩ := unbounded_ties (s.ncard + 1) ha ha'
    have hs : Set.range z ⊆ s := by
      rintro _ ⟨i, rfl⟩
      obtain ⟨hr, hu, _⟩ := he i
      exact ⟨⟨n, m, ⟨hn.ne'⟩, ⟨hm.ne'⟩, 1, 1, h, ⟨ha.trans_lt hr.1, hr.2⟩, hu⟩, hr⟩
    have hc := Set.ncard_le_ncard hs hf
    rw [Set.ncard_range_of_injective hz.injective, Nat.card_fin] at hc
    exact (Nat.lt_succ_self _).not_ge hc
  refine ⟨(Algebraic.countable ℚ ℝ).mono ?_,
    (hi 0 le_rfl zero_lt_one).mono Set.inter_subset_left, hi⟩
  rintro r ⟨n, m, hn, hm, χ, ψ, h, hr⟩
  exact (algebraic_irrational h hr).1

/-- The level-24 example gives an algebraic irrational tie of genuinely inequivalent rows. -/
theorem same_level :
    ∃ (χ ψ : DirichletCharacter ℂ 24) (t : ℝ),
      Inequivalent χ ψ ∧ t ∈ ties χ ψ ∧ IsAlgebraic ℚ t ∧ Irrational t := by
  obtain ⟨χ, ψ, t, ht, ht', h₅, he⟩ := RationalRow.level_collision
  have hsq : ψ 5 ^ 2 = 1 := by
    rw [← map_pow, show (5 : ZMod 24) ^ 2 = 1 by decide, map_one]
  have hi : Inequivalent χ ψ := by
    rintro (h | h)
    · exact h₅ (by simpa using h 5)
    have hconj : conj (ψ 5) = ψ 5 := by
      rcases sq_eq_one_iff.mp hsq with hu | hu <;> simp [hu]
    exact h₅ (by simpa [hconj] using h 5)
  have hr : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu : t ∈ ties χ ψ := ⟨hr, by rw [reading_eq χ hr, reading_eq ψ hr, he]⟩
  exact ⟨χ, ψ, t, hi, hu, algebraic_irrational hi hu⟩

/-- Removing the multiples of a fresh prime is an exact dilation in the weight. -/
theorem add_prime (hp : p.Prime) (hn : 0 < n) (hc : Nat.Coprime p n)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    principal (p * n) r = principal n r - principal n (r ^ p) := by
  let j (i : ℕ) := (p * (i + 1)).pred
  have hj (i : ℕ) : j i + 1 = p * (i + 1) :=
    Nat.succ_pred_eq_of_pos (Nat.mul_pos hp.pos (Nat.succ_pos i))
  have hinj : Function.Injective j := by
    intro i k he
    exact Nat.succ.inj (Nat.mul_left_cancel hp.pos (by rw [← hj, ← hj, he]))
  let f (i : ℕ) := if p ∣ i + 1 ∧ (i + 1).Coprime n then r ^ (i + 1) else 0
  have hz (i : ℕ) (hi : i ∉ Set.range j) : f i = 0 := by
    have hd : ¬ p ∣ i + 1 := by
      rintro ⟨_ | k, hk⟩
      · simp at hk
      exact hi ⟨k, Nat.succ.inj ((hj k).trans hk.symm)⟩
    simp [f, hd]
  have ht : HasSum f (principal n (r ^ p)) := by
    apply (hinj.hasSum_iff hz).mp
    apply (hasSum_principal hn ⟨pow_pos hr.1 _, pow_lt_one₀ hr.1.le hr.2 hp.ne_zero⟩).congr_fun
    intro i
    simp only [Function.comp_apply, f, hj, dvd_mul_right, true_and,
      Nat.coprime_mul_iff_left, and_iff_right hc, pow_mul]
  apply (hasSum_principal (Nat.mul_pos hp.pos hn) hr).unique
  apply ((hasSum_principal hn hr).sub ht).congr_fun
  intro i
  have h : (i + 1).Coprime p ↔ ¬p ∣ i + 1 := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
  by_cases hd : p ∣ i + 1 <;> simp [f, Nat.coprime_mul_iff_right, h, hd]

theorem one_eq (hr : r ∈ Set.Ioo (0 : ℝ) 1) : principal 1 r = multiples 1 r := by
  apply (hasSum_principal (by decide : 0 < 1) hr).unique
  simpa using hasSum_multiples (by decide : 0 < 1) hr

theorem two_sign_formula (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    principal 105 r - principal 22 r =
      multiples 2 r + multiples 11 r - multiples 22 r - multiples 3 r - multiples 5 r -
        multiples 7 r + multiples 15 r + multiples 21 r + multiples 35 r - multiples 105 r := by
  have h (p : ℕ) (hp : p.Prime) (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      x ^ p ∈ Set.Ioo (0 : ℝ) 1 := ⟨pow_pos hx.1 _, pow_lt_one₀ hx.1.le hx.2 hp.ne_zero⟩
  have h₃ := h 3 (by decide) r hr
  have h₂₃ := prime_comparison (p := 3) (q := 2) (s := 11) (by decide) (by decide)
    (by decide) (by decide) hr
  have h₃₅ (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :=
    prime_comparison (p := 3) (q := 5) (s := 7) (by decide) (by decide)
      (by decide) (by decide) hx
  have h₉ := add_prime (p := 3) (n := 1) (by decide) (by decide) (by decide) h₃
  rw [one_eq h₃, one_eq (h 3 (by decide) _ h₃), mul_one] at h₉
  have hv := h₃₅ _ h₃
  simp only [multiples, ← pow_mul, pow_one] at hv h₉ h₂₃
  have hw := h₃₅ _ hr
  rw [show 105 = 3 * (5 * 7) by decide, show 22 = 2 * 11 by decide,
    add_prime (by decide) (by decide) (by decide) hr]
  simp only [multiples] at hw ⊢
  linear_combination h₂₃ - hw + hv - h₉

theorem two_signs :
    principal 22 (88 / 100) < principal 105 (88 / 100) ∧
    principal 105 (90 / 100) < principal 22 (90 / 100) ∧
    principal 105 (97 / 100) < principal 22 (97 / 100) ∧
    principal 22 (98 / 100) < principal 105 (98 / 100) := by
  refine ⟨sub_pos.mp ?_, sub_neg.mp ?_, sub_neg.mp ?_, sub_pos.mp ?_⟩ <;>
    rw [two_sign_formula (by norm_num)] <;> norm_num [multiples]

theorem two_crossings :
    ∃ u ∈ Set.Ioo (88 / 100 : ℝ) (90 / 100), ∃ v ∈ Set.Ioo (97 / 100 : ℝ) (98 / 100),
      principal 105 u = principal 22 u ∧ principal 105 v = principal 22 v ∧
        IsAlgebraic ℚ u ∧ Irrational u ∧ IsAlgebraic ℚ v ∧ Irrational v := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := two_signs
  have hc {x y : ℝ} := crossing (x := x) (y := y) (n := 105) (m := 22) (by decide) (by decide)
  obtain ⟨u, hu, he⟩ := hc (by norm_num) (by norm_num) (by norm_num)
    (mul_neg_of_pos_of_neg (sub_pos.mpr h₁) (sub_neg.mpr h₂))
  obtain ⟨v, hv, hf⟩ := hc (by norm_num) (by norm_num) (by norm_num)
    (mul_neg_of_neg_of_pos (sub_neg.mpr h₃) (sub_pos.mpr h₄))
  have hi := inequivalent_of_ne (χ := (1 : DirichletCharacter ℂ 105))
    (ψ := (1 : DirichletCharacter ℂ 22)) (r := 88 / 100) h₁.ne'
  have hi' := algebraic_irrational (r := u) hi ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, he⟩
  exact ⟨u, hu, v, hv, he, hf, hi'.1, hi'.2,
    algebraic_irrational hi ⟨⟨by linarith [hv.1], by linarith [hv.2]⟩, hf⟩⟩

/-- Arbitrarily many common readings still need not determine divisibility of the level by five. -/
theorem five_hidden (k : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ 5 ∣ n ∧ ¬ 5 ∣ m ∧
      ∃ z : Fin k → ℝ, StrictAnti z ∧ ∀ i, z i ∈ Set.Ioo a 1 ∧
        principal n (z i) = principal m (z i) := by
  obtain ⟨n, m, hn, hm, hun, hvm, _, z, hz, he⟩ :=
    unbounded_prescribed (u := 5) (v := 1) (by decide) (by decide) 5 k ha ha'
  have h₅ := (hvm.tests (i := 5) (by decide) le_rfl).1
  exact ⟨n, m, hn, hm, hun.dvd, fun h ↦ (by decide : ¬5 ∣ 1) (h₅.mp h),
    z, hz, fun i ↦ ⟨(he i).1, (he i).2.1⟩⟩

#print axioms comparison_eq_zero
#print axioms degree_comparison
#print axioms comparison_ne_zero
#print axioms no_rational
#print axioms finite_ties
#print axioms algebraic_irrational
#print axioms sieve_step
#print axioms thin_units
#print axioms tail_bound
#print axioms tendsto_multiples
#print axioms tendsto_density
#print axioms eventually_lt_of_density_lt
#print axioms prime_comparison
#print axioms five_seventySeven
#print axioms Refines.tests
#print axioms alternating_prescribed
#print axioms unbounded_prescribed
#print axioms alternating
#print axioms unbounded_ties
#print axioms transcendental_reading_iff
#print axioms global_size
#print axioms same_level
#print axioms add_prime
#print axioms two_sign_formula
#print axioms two_signs
#print axioms two_crossings
#print axioms five_hidden

end

end ExceptionalReadingChecks

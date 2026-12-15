/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.SingleRepeat

/-!
# Primitive factorization on the repeated-weight fibre
-/

@[expose] public section

namespace TDCSG.Physics.RepeatFibre

open SingleRepeat

/-- The primitive direction rescales to the repeated-weight reading. -/
def OnLevel (a b : ℕ) : Prop :=
  ∃ u : ℚ, u ≠ 0 ∧ (form a b : ℚ) = 96 * u ^ 17

/-- The two possible allocations of the coefficient of the primitive reading. -/
def NormCases (a b : ℕ) : Prop :=
  (∃ A B : ℕ, product a b = 2 * A ^ 17 ∧ SingleRepeat.norm a b = 3 * B ^ 17) ∨
  (∃ A B : ℕ, product a b = 4374 * A ^ 17 ∧ SingleRepeat.norm a b = B ^ 17)

/-- A nonzero natural number is a fixed coefficient times a seventeenth
power if its prime exponents match those of the coefficient modulo seventeen
and the exponents of the coefficient are all below seventeen. -/
theorem exists_mul_pow_of_factorization {n c : ℕ} (hn : n ≠ 0) (hc : c ≠ 0)
    (hc' : ∀ p, c.factorization p < 17)
    (h : ∀ p, n.factorization p ≡ c.factorization p [MOD 17]) :
    ∃ A : ℕ, n = c * A ^ 17 := by
  let f := n.factorization.mapRange (· / 17) (by decide)
  let A := f.prod (· ^ ·)
  have hf : f ≤ n.factorization := fun p => Nat.div_le_self _ _
  have hA : A.factorization = f := Nat.factorization_prod_pow_eq_self_of_le_factorization hf
  have hA₀ : A ≠ 0 := by
    intro hzero
    have hdvd : A ∣ n := Nat.prod_pow_dvd_of_le_factorization hf
    exact hn (by simpa [hzero] using hdvd)
  refine ⟨A, Nat.eq_of_factorization_eq hn (mul_ne_zero hc (pow_ne_zero _ hA₀)) ?_⟩
  intro p
  rw [Nat.factorization_mul hc (pow_ne_zero _ hA₀), Nat.factorization_pow, hA]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, f, Finsupp.mapRange_apply]
  have he := h p
  unfold Nat.ModEq at he
  rw [Nat.mod_eq_of_lt (hc' p)] at he
  omega

private theorem factorization_4374 (p : ℕ) :
    (4374 : ℕ).factorization p = (if 2 = p then 1 else 0) + (if 3 = p then 7 else 0) := by
  rw [show (4374 : ℕ) = 2 * 3 ^ 7 by decide, Nat.factorization_mul (by decide) (by decide),
    Nat.factorization_pow]
  rw [(show Nat.Prime 2 by decide).factorization, (show Nat.Prime 3 by decide).factorization]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  split <;> simp

/-- The positive primitive solutions of the rational power condition are
exactly the two norm cases. -/
theorem onLevel_iff_normCases {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    OnLevel a b ↔ NormCases a b := by
  constructor
  · rintro ⟨u, _, hu⟩
    have h (p : ℕ) : 5 * (product a b).factorization p + (SingleRepeat.norm a b).factorization p ≡
        5 * (if 2 = p then 1 else 0) + (if 3 = p then 1 else 0) [MOD 17] := by
      have he := factorization_modEq_of_scaled_collision ha hb
        (show 0 < (1 : ℕ) by decide) (show 0 < (1 : ℕ) by decide)
        (q := u) (by simpa [form, product, SingleRepeat.norm, mul_comm] using hu) p
      change _ ≡ 5 * (2 : ℕ).factorization p + (3 : ℕ).factorization p [MOD 17] at he
      simpa [(show Nat.Prime 2 by decide).factorization, (show Nat.Prime 3 by decide).factorization,
        Finsupp.single_apply] using he
    have hP : product a b ≠ 0 := by unfold product; positivity
    have hQ : SingleRepeat.norm a b ≠ 0 := by unfold SingleRepeat.norm; positivity
    have hpq := factorization_product_or_norm_zero hab
    have h₂ : (SingleRepeat.norm a b).factorization 2 = 0 := factorization_norm_two hab
    have h₃ := factorization_norm_three_le_one hab
    have hmod₂ : (product a b).factorization 2 % 17 = 1 := by
      have he := h 2
      norm_num [Nat.ModEq, h₂] at he
      omega
    have hother (p : ℕ) (hp₂ : p ≠ 2) (hp₃ : p ≠ 3) :
        (product a b).factorization p % 17 = 0 ∧
          (SingleRepeat.norm a b).factorization p % 17 = 0 := by
      have he := h p
      simp [Nat.ModEq, Ne.symm hp₂, Ne.symm hp₃] at he
      rcases hpq p with hzero | hzero <;> simp [hzero] at he ⊢ <;> omega
    rcases hpq 3 with hzero | hzero
    · left
      have hmod₃ : (SingleRepeat.norm a b).factorization 3 = 1 := by
        have he := h 3
        norm_num [Nat.ModEq, hzero] at he
        omega
      obtain ⟨A, hA⟩ := exists_mul_pow_of_factorization hP (by decide : (2 : ℕ) ≠ 0)
        (fun p => by
          rw [(show Nat.Prime 2 by decide).factorization, Finsupp.single_apply]
          split <;> decide)
        (fun p => by
          rw [(show Nat.Prime 2 by decide).factorization, Finsupp.single_apply]
          by_cases hp₂ : p = 2
          · simpa [hp₂, Nat.ModEq] using hmod₂
          by_cases hp₃ : p = 3
          · simp [hp₃, Nat.ModEq, hzero]
          simpa [Nat.ModEq, Ne.symm hp₂] using (hother p hp₂ hp₃).1)
      obtain ⟨B, hB⟩ := exists_mul_pow_of_factorization hQ (by decide : (3 : ℕ) ≠ 0)
        (fun p => by
          rw [(show Nat.Prime 3 by decide).factorization, Finsupp.single_apply]
          split <;> decide)
        (fun p => by
          rw [(show Nat.Prime 3 by decide).factorization, Finsupp.single_apply]
          by_cases hp₂ : p = 2
          · simp [hp₂, Nat.ModEq, h₂]
          by_cases hp₃ : p = 3
          · simp [hp₃, Nat.ModEq, hmod₃]
          simpa [Nat.ModEq, Ne.symm hp₃] using (hother p hp₂ hp₃).2)
      exact ⟨A, B, hA, hB⟩
    · right
      have hmod₃ : (product a b).factorization 3 % 17 = 7 := by
        have he := h 3
        norm_num [Nat.ModEq, hzero] at he
        omega
      obtain ⟨A, hA⟩ := exists_mul_pow_of_factorization hP (by decide : (4374 : ℕ) ≠ 0)
        (fun p => by rw [factorization_4374]; split <;> split <;> decide)
        (fun p => by
          rw [factorization_4374]
          by_cases hp₂ : p = 2
          · simpa [hp₂, Nat.ModEq] using hmod₂
          by_cases hp₃ : p = 3
          · simpa [hp₃, Nat.ModEq] using hmod₃
          simpa [Nat.ModEq, Ne.symm hp₂, Ne.symm hp₃] using (hother p hp₂ hp₃).1)
      obtain ⟨B, hB⟩ := exists_mul_pow_of_factorization hQ (by decide : (1 : ℕ) ≠ 0)
        (fun p => by simp)
        (fun p => by
          by_cases hp₂ : p = 2
          · simp [hp₂, Nat.ModEq, h₂]
          by_cases hp₃ : p = 3
          · simp [hp₃, Nat.ModEq, hzero]
          simpa [Nat.ModEq] using (hother p hp₂ hp₃).2)
      exact ⟨A, B, hA, by simpa using hB⟩
  · have hP : product a b ≠ 0 := by unfold product; positivity
    have hQ : SingleRepeat.norm a b ≠ 0 := by unfold SingleRepeat.norm; positivity
    rintro (⟨A, B, hA, hB⟩ | ⟨A, B, hA, hB⟩)
    all_goals
      have hA₀ : (A : ℚ) ≠ 0 := by exact_mod_cast (fun h => hP (by simp [hA, h]))
      have hB₀ : (B : ℚ) ≠ 0 := by exact_mod_cast (fun h => hQ (by simp [hB, h]))
    · refine ⟨(A : ℚ) ^ 5 * B, mul_ne_zero (pow_ne_zero _ hA₀) hB₀, ?_⟩
      simp only [form, hA, hB, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    · refine ⟨9 * (A : ℚ) ^ 5 * B,
        mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ hA₀)) hB₀, ?_⟩
      simp only [form, hA, hB, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring


private noncomputable def remainder (n : ℕ) : ℕ :=
  (n.factorization.mapRange (· % 17) (by decide)).prod (· ^ ·)

private theorem remainder_factorization (n p : ℕ) :
    (remainder n).factorization p = n.factorization p % 17 := by
  have hle : n.factorization.mapRange (· % 17) (by decide) ≤ n.factorization :=
    fun _ => Nat.mod_le _ _
  rw [remainder, Nat.factorization_prod_pow_eq_self_of_le_factorization hle]
  rfl

private theorem remainder_dvd (n : ℕ) : remainder n ∣ n := by
  by_cases hn : n = 0
  · simp [hn]
  apply Nat.prod_pow_dvd_of_le_factorization
  intro p
  exact Nat.mod_le _ _

private theorem remainder_ne_zero {n : ℕ} (hn : n ≠ 0) : remainder n ≠ 0 :=
  ne_zero_of_dvd_ne_zero hn (remainder_dvd n)

private theorem remainder_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) :
    remainder (a * b) = remainder a * remainder b := by
  apply Nat.eq_of_factorization_eq (remainder_ne_zero (mul_ne_zero ha hb))
    (mul_ne_zero (remainder_ne_zero ha) (remainder_ne_zero hb))
  intro p
  rw [remainder_factorization, Nat.factorization_mul ha hb,
    Nat.factorization_mul (remainder_ne_zero ha) (remainder_ne_zero hb),
    Finsupp.add_apply, Finsupp.add_apply, remainder_factorization, remainder_factorization]
  have hp : a.factorization p = 0 ∨ b.factorization p = 0 := by
    by_contra! h
    have hf (n : ℕ) (hn : n.factorization p ≠ 0) : p.Prime ∧ p ∣ n := by
      have := mt (Nat.factorization_eq_zero_iff n p).mpr hn
      tauto
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, (hf _ h.1).1, (hf _ h.1).2, (hf _ h.2).2⟩) hab
  rcases hp with hp | hp <;> simp [hp]

private theorem remainder_mul_pow {R L : ℕ} (hR : R ≠ 0) (hL : L ≠ 0)
    (hsmall : ∀ p, R.factorization p < 17) : remainder (R * L ^ 17) = R := by
  apply Nat.eq_of_factorization_eq (remainder_ne_zero (mul_ne_zero hR (pow_ne_zero _ hL))) hR
  intro p
  rw [remainder_factorization, Nat.factorization_mul hR (pow_ne_zero _ hL),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hsmall p)]

/-- Extract the coefficients of the three factors, preserving their pairwise coprimality. -/
theorem split_product {a b R L : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hsmall : ∀ p, R.factorization p < 17) (h : product a b = R * L ^ 17) :
    ∃ d e f x y z : ℕ, d * e * f = R ∧ d.Coprime e ∧ d.Coprime f ∧ e.Coprime f ∧
      a = d * x ^ 17 ∧ b = e * y ^ 17 ∧ a + b = f * z ^ 17 := by
  have hc : a + b ≠ 0 := by positivity
  have hac : a.Coprime (a + b) := (Nat.coprime_self_add_right).mpr hab
  have hbc : b.Coprime (a + b) := (Nat.coprime_add_self_right).mpr hab.symm
  have hprod : R * L ^ 17 ≠ 0 := h ▸ (by unfold product; positivity)
  have hR : R ≠ 0 := left_ne_zero_of_mul hprod
  have hL : L ≠ 0 := by
    rintro rfl
    simp at hprod
  have hex (n : ℕ) (hn : n ≠ 0) : ∃ u : ℕ, n = remainder n * u ^ 17 := by
    apply exists_mul_pow_of_factorization hn (remainder_ne_zero hn)
    · intro p
      rw [remainder_factorization]
      omega
    · intro p
      unfold Nat.ModEq
      rw [remainder_factorization, Nat.mod_mod]
  obtain ⟨x, hx⟩ := hex a ha.ne'
  obtain ⟨y, hy⟩ := hex b hb.ne'
  obtain ⟨z, hz⟩ := hex (a + b) hc
  refine ⟨_, _, _, x, y, z, ?_, hab.of_dvd (remainder_dvd _) (remainder_dvd _),
    hac.of_dvd (remainder_dvd _) (remainder_dvd _), hbc.of_dvd (remainder_dvd _) (remainder_dvd _),
    hx, hy, hz⟩
  rw [← remainder_mul ha.ne' hb.ne' hab,
    ← remainder_mul (mul_ne_zero ha.ne' hb.ne') hc (hac.mul_left hbc),
    ← product, h, remainder_mul_pow hR hL hsmall]

end TDCSG.Physics.RepeatFibre

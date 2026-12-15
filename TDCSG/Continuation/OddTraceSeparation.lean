/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.OddTraceModes

/-!
# Separation up to inversion by primitive Fourier tests

At least one prime-power component of a non-cubic phase is non-cubic.
On that component use a test whose support misses its own inverse. The
remaining factors only have to distinguish one of two possible orientations.
-/

@[expose] public section

namespace TDCSG.Continuation.RealThermal.Half.OddTrace

noncomputable section

variable {m n p : ℕ} {x y z : ℂ} {f : ℂ → ℤ}

/-- The support misses its inverse, so symmetrization keeps the bound one. -/
def Oriented (f : ℂ → ℤ) : Prop := ∀ z, f z ≠ 0 → f z⁻¹ = 0

private def Separates (m : ℕ) : Prop :=
  ∀ x y : ℂ, x ^ m = 1 → ∃ f, Test m f ∧ f x = 1 ∧ (f y ≠ 0 → y = x)

private def Distinguishes (m : ℕ) (x y : ℂ) : Prop :=
  ∃ f, Test m f ∧ Oriented f ∧ (∀ z, z ^ 3 = 1 → f z = 0) ∧ f x = 1 ∧
    (f y = 1 → y = x) ∧ (f y⁻¹ = 1 → y⁻¹ = x)

private def Resolves (m : ℕ) : Prop :=
  ∀ x y : ℂ, x ^ m = 1 → x ^ 3 ≠ 1 → Distinguishes m x y

private theorem simultaneous (hmn : m.Coprime n) (hm : z ^ m = 1) (hn : z ^ n = 1) :
    z = 1 := by
  simpa [hmn.gcd_eq_one] using pow_gcd_eq_one.mpr ⟨hm, hn⟩

private theorem recover (hmn : m.Coprime n) (hx : x ≠ 0)
    (hm : y ^ m = x ^ m) (hn : y ^ n = x ^ n) : y = x := by
  apply (div_eq_one_iff_eq hx).mp
  exact simultaneous hmn (by rw [div_pow, hm, div_self (pow_ne_zero m hx)])
    (by rw [div_pow, hn, div_self (pow_ne_zero n hx)])

private theorem separate_mul (hm : 0 < m) (hn : 0 < n) (hmn : m.Coprime n)
    (h : Separates m) (k : Separates n) : Separates (m * n) := by
  intro x y hx
  obtain ⟨f, hf, fx, fy⟩ := h (x ^ n) (y ^ n) (by rw [← pow_mul, mul_comm, hx])
  obtain ⟨g, hg, gx, gy⟩ := k (x ^ m) (y ^ m) (by rw [← pow_mul, hx])
  refine ⟨_, hf.prod hg hmn hm hn, by simp [fx, gx], fun he ↦ ?_⟩
  exact recover hmn (ne_zero (Nat.mul_pos hm hn) hx)
    (gy (right_ne_zero_of_mul he)) (fy (left_ne_zero_of_mul he))

private theorem distinguish_mul (hm : 0 < m) (hn : 0 < n) (hmn : m.Coprime n)
    (h : Resolves m) (k : Separates n) (hx : x ^ (m * n) = 1) (hx' : (x ^ n) ^ 3 ≠ 1) :
    Distinguishes (m * n) x y := by
  classical
  obtain ⟨f, hf, ho, hc, fx, fy, fi⟩ := h (x ^ n) (y ^ n) (by rw [← pow_mul, mul_comm, hx]) hx'
  let w := if f (y ^ n) = 0 then y⁻¹ else y
  obtain ⟨g, hg, gx, gw⟩ := k (x ^ m) (w ^ m) (by rw [← pow_mul, hx])
  have hx₀ := ne_zero (Nat.mul_pos hm hn) hx
  refine ⟨_, hf.prod hg hmn hm hn, ?_, ?_, by simp [fx, gx], ?_, ?_⟩
  · intro z hz
    simp only [inv_pow, ho _ (left_ne_zero_of_mul hz), zero_mul]
  · intro z hz
    have hz' : (z ^ n) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
    simp [hc _ hz']
  · intro he
    have ht := left_ne_zero_of_mul (ne_zero_of_eq_one he)
    have hw := gw (by simpa [w, ht] using right_ne_zero_of_mul (ne_zero_of_eq_one he))
    rw [show w = y by simp [w, ht]] at hw
    exact recover hmn hx₀ hw (fy (by simpa [hw, gx] using he))
  intro he
  have ht : f (y ^ n) = 0 := by
    by_contra hn'
    simp [inv_pow, ho _ hn'] at he
  have hw := gw (by simpa [w, ht] using right_ne_zero_of_mul (ne_zero_of_eq_one he))
  rw [show w = y⁻¹ by simp [w, ht]] at hw
  exact recover hmn hx₀ hw (by
    rw [inv_pow]
    exact fi (by simpa only [hw, gx, mul_one, inv_pow] using he))

private theorem separate_one : Separates 1 := by
  intro x y hx
  rw [pow_one] at hx
  subst x
  refine ⟨fun z ↦ if z = 1 then 1 else 0, ⟨?_, ?_⟩, by simp, ?_⟩
  · intro z; split <;> decide
  · refine ⟨ℕ, {1}, fun _ ↦ 1, id, by simp, ?_⟩
    rintro z (rfl | hz)
    · simp
    rw [pow_one] at hz; simp [hz]
  simp

private theorem separate_power {e : ℕ} (hp : p.Prime) (ho : Odd (p ^ (e + 1))) :
    Separates (p ^ (e + 1)) := by
  intro x y hx
  have hx₀ := ne_zero ho.pos hx
  have hv := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hdiv : p ∣ p ^ (e + 1) := dvd_pow_self p (Nat.succ_ne_zero e)
  have hp' := ho.of_dvd_nat hdiv
  obtain ⟨u, hu, hux, huy⟩ : ∃ u : ℂ, u ^ p = 1 ∧ u ≠ 1 ∧ y ≠ x * u := by
    generalize hu : Complex.exp _ = v at hv
    have hv' := hv.ne_one hp.one_lt
    by_cases h : y = x * v
    · refine ⟨v ^ 2, (hv.pow_of_coprime _ (Nat.coprime_two_left.mpr hp')).pow_eq_one,
        (hv.pow_of_coprime _ (Nat.coprime_two_left.mpr hp')).ne_one hp.one_lt, ?_⟩
      rw [h]
      intro he
      have := mul_left_cancel₀ hx₀ he
      rw [sq] at this
      exact hv' (mul_left_cancel₀ (hv.ne_zero hp.ne_zero) ((mul_one v).trans this)).symm
    exact ⟨v, hv.pow_eq_one, hv', h⟩
  have hx' : x ≠ x * u := fun he ↦ hux (mul_left_cancel₀ hx₀ ((mul_one x).trans he)).symm
  have he : x ^ p = (x * u) ^ p := by rw [mul_pow, hu, mul_one]
  have hz : (x * u) ^ (p ^ (e + 1)) = 1 := by
    obtain ⟨r, hr⟩ := hdiv
    rw [hr, pow_mul, ← he, ← pow_mul, ← hr, hx]
  refine ⟨_, test_pair hp hx hz he, by simp [pair, hx'], ?_⟩
  simp [pair, huy]

private theorem oriented_pair (hm : Odd m) (hx : x ^ m = 1) (hy : y ^ m = 1)
    (hx₁ : x ≠ 1) (hy₁ : y ≠ 1) (hxy : x * y ≠ 1) : Oriented (pair x y) := by
  have h₁ : x * x ≠ 1 := fun he ↦ hx₁
    (simultaneous (Nat.coprime_two_left.mpr hm) (by rw [sq, he]) hx)
  have h₂ : y * y ≠ 1 := fun he ↦ hy₁
    (simultaneous (Nat.coprime_two_left.mpr hm) (by rw [sq, he]) hy)
  have aux (u v : ℂ) (hu : u ^ m = 1) (h : u * v ≠ 1) : u⁻¹ ≠ v := by
    rintro rfl
    exact h (mul_inv_cancel₀ (ne_zero hm.pos hu))
  intro z hz
  by_cases h : z = x
  · simp [h, pair, aux x x hx h₁, aux x y hx hxy]
  by_cases h' : z = y
  · simp [h', pair, aux y y hy h₂, aux y x hy (by rwa [mul_comm])]
  simp [pair, h, h'] at hz

private theorem resolve_power {e : ℕ} (hp : p.Prime) (ho : Odd (p ^ (e + 1))) :
    Resolves (p ^ (e + 1)) := by
  intro x y hx hcx
  have hx₀ := ne_zero ho.pos hx
  have hx₁ : x ≠ 1 := by rintro rfl; simp at hcx
  obtain ⟨u, hu, hu₁, hu₂, hu₃, hu₄⟩ :
      ∃ u : ℂ, u ^ p = 1 ∧ u ≠ 1 ∧ x * u ≠ 1 ∧ x * (x * u) ≠ 1 ∧ (x * u) ^ 3 ≠ 1 := by
    by_cases h : x ^ p = 1
    · refine ⟨x, h, hx₁, fun he ↦ hx₁ ?_, fun he ↦ hcx ?_, fun he ↦ hcx ?_⟩
      · exact simultaneous (Nat.coprime_two_left.mpr ho) (by rw [sq, he]) hx
      · rw [pow_succ', sq, he]
      apply simultaneous (Nat.coprime_two_left.mpr ho)
      · rw [sq, ← mul_pow, he]
      rw [← pow_mul, mul_comm, pow_mul, hx, one_pow]
    have hv := Complex.isPrimitiveRoot_exp p hp.ne_zero
    refine ⟨_, hv.pow_eq_one, hv.ne_one hp.one_lt, fun he ↦ h ?_, fun he ↦ h ?_, ?_⟩
    · simpa [mul_pow, hv.pow_eq_one] using congrArg (· ^ p) he
    · apply simultaneous (Nat.coprime_two_left.mpr ho)
      · simpa [sq, mul_pow, hv.pow_eq_one] using congrArg (· ^ p) he
      rw [← pow_mul, mul_comm, pow_mul, hx, one_pow]
    intro he
    by_cases h₃ : p = 3
    · apply h
      subst p
      rw [mul_pow, hv.pow_eq_one, mul_one] at he
      exact he
    have hc := (Nat.coprime_primes hp (by decide : Nat.Prime 3)).mpr h₃
    have hp' : (x * Complex.exp (2 * Real.pi * Complex.I / p)) ^ (p ^ (e + 1)) = 1 := by
      rw [mul_pow, hx, one_mul, pow_succ', pow_mul, hv.pow_eq_one, one_pow]
    have ht := simultaneous (hc.pow_left (e + 1)) hp' he
    apply h
    simpa [mul_pow, hv.pow_eq_one] using congrArg (· ^ p) ht
  have hx' : x ≠ x * u := fun he ↦ hu₁ (mul_left_cancel₀ hx₀ ((mul_one x).trans he)).symm
  have he : x ^ p = (x * u) ^ p := by rw [mul_pow, hu, mul_one]
  have hz : (x * u) ^ (p ^ (e + 1)) = 1 := by
    rw [pow_succ', pow_mul, ← he, ← pow_mul, ← pow_succ', hx]
  have eq (z : ℂ) (hh : pair x (x * u) z = 1) : z = x := by
    by_contra ha
    simp [pair, ha] at hh
    split at hh <;> contradiction
  refine ⟨_, test_pair hp hx hz he, oriented_pair ho hx hz hx₁ hu₂ hu₃, ?_,
    by simp [pair, hx'], eq _, eq _⟩
  intro z h
  have hn : z ≠ x := fun hz ↦ hcx (hz ▸ h)
  have hm : z ≠ x * u := fun hz ↦ hu₄ (hz ▸ h)
  simp [pair, hn, hm]

private theorem induction (hm : Odd m) : Separates m ∧ Resolves m := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => simp at hm
  | prime_pow p n hp =>
    cases n with
    | zero =>
      rw [pow_zero]
      refine ⟨separate_one, ?_⟩
      intro x y hx hn
      rw [pow_one] at hx; simp [hx] at hn
    | succ n => exact ⟨separate_power hp hm, resolve_power hp hm⟩
  | coprime a b ha hb hab ih ih' =>
    obtain ⟨sa, ra⟩ := ih (hm.of_dvd_nat (dvd_mul_right _ _))
    obtain ⟨sb, rb⟩ := ih' (hm.of_dvd_nat (dvd_mul_left _ _))
    have ha' : 0 < a := by omega
    have hb' : 0 < b := by omega
    refine ⟨separate_mul ha' hb' hab sa sb, ?_⟩
    intro x y hx hcx
    by_cases h : (x ^ b) ^ 3 = 1
    · have k : (x ^ a) ^ 3 ≠ 1 := by
        intro he
        apply hcx
        exact simultaneous hab (by rw [← pow_mul, mul_comm, pow_mul, he])
          (by rw [← pow_mul, mul_comm, pow_mul, h])
      rw [mul_comm] at hx ⊢
      exact distinguish_mul hb' ha' hab.symm rb sa hx k
    exact distinguish_mul ha' hb' hab ra sb hx h

/-- A test that vanishes at a given rival unless the two phases coincide. -/
theorem exists_separator (hm : Odd m) (hx : x ^ m = 1) (y : ℂ) :
    ∃ f, Test m f ∧ f x = 1 ∧ (f y ≠ 0 → y = x) :=
  (induction hm).1 x y hx

/-- A separating test can simultaneously vanish at all cubic roots. -/
theorem exists_test_avoids (hm : Odd m) (hx : x ^ m = 1) (hcx : x ^ 3 ≠ 1) (y : ℂ) :
    ∃ f, Test m f ∧ Oriented f ∧ (∀ z, z ^ 3 = 1 → f z = 0) ∧ f x = 1 ∧
      (f y = 1 → y = x) ∧ (f y⁻¹ = 1 → y⁻¹ = x) :=
  (induction hm).2 x y hx hcx

/-- A non-cubic root can be distinguished from every other inverse pair,
including zero, by a test bounded even after symmetrization. -/
theorem exists_test (hm : Odd m) (hx : x ^ m = 1) (hcx : x ^ 3 ≠ 1) (y : ℂ) :
    ∃ f, Test m f ∧ Oriented f ∧ f x = 1 ∧
      (f y = 1 → y = x) ∧ (f y⁻¹ = 1 → y⁻¹ = x) :=
  let ⟨f, hf, ho, _, hx', hy, hi⟩ := exists_test_avoids hm hx hcx y
  ⟨f, hf, ho, hx', hy, hi⟩

end

end TDCSG.Continuation.RealThermal.Half.OddTrace

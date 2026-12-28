/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Support
public import TDCSG.Continuation.ThermalTensorSharp

/-!
# First frequency and primitive pole tests for arbitrary real rates
-/

@[expose] public section

namespace TDCSG.Continuation.ThermalTensor

open Polynomial ThermalCover

noncomputable section

variable {m d : ℕ} {p : ℂ[X]}

open AddMonoidAlgebra
open scoped Real

/-- The value `x / (1 + x)` at `x = c * exp (-a * u)`, with rate `a` and multiplier `c`. -/
def probe (a c u : ℝ) : ℂ := fermi (c * Real.exp (-a * u) : ℝ)

/-- Polynomial readouts on the entire open real exterior. Either of
two positive inverse widths may be used at each factor, with optional
complemented reverse readings. -/
inductive Bank (a b r t : ℝ) : ℕ → (ℝ → ℂ) → Prop
  | const (c : ℂ) (d : ℕ) : Bank a b r t d (fun _ ↦ c)
  | atom (w c : ℝ) (hw : (w = a ∧ (c = 1 ∨ c = r)) ∨ (w = b ∧ (c = 1 ∨ c = t))) :
      Bank a b r t 1 (probe w c)
  | add {d : ℕ} {f g : ℝ → ℂ} (hf : Bank a b r t d f) (hg : Bank a b r t d g) :
      Bank a b r t d (fun x ↦ f x + g x)
  | mul {d e : ℕ} {f g : ℝ → ℂ} (hf : Bank a b r t d f) (hg : Bank a b r t e g) :
      Bank a b r t (d + e) (fun x ↦ f x * g x)
  | congr {d : ℕ} {f g : ℝ → ℂ} (hf : Bank a b r t d f) (h : Set.EqOn f g (Set.Ioi 0)) :
      Bank a b r t d g

/-- The target as a function of squared excess radius. -/
def signal (p : ℂ[X]) (m : ℕ) (u : ℝ) : ℂ := target p m (Real.exp (-u))

/-- Lift of the distinguished root of `1 + X^m`. -/
def phase (m : ℕ) : ℂ := (π : ℂ) * Complex.I / m

namespace Frequency

abbrev Series := AddMonoidAlgebra ℂ ℝ

def atom (a : ℝ) : Series := single a 1

def atPoint (z : ℂ) : Series →ₐ[ℂ] ℂ :=
  lift ℂ ℂ ℝ {
    toFun := fun x ↦ Complex.exp (x.toAdd * z)
    map_one' := by simp
    map_mul' := by intros; simp [add_mul, Complex.exp_add] }

@[simp] theorem point_atom (z : ℂ) (a : ℝ) :
    atPoint z (atom a) = Complex.exp (a * z) := by simp [atPoint, atom]

private def sequence (a : ℝ) : Multiplicative ℕ →* ℂ where
  toFun x := Complex.exp (a * - (x.toAdd : ℂ))
  map_one' := by simp
  map_mul' := by intros; simp [mul_add, mul_comm, Complex.exp_add]

private theorem independent :
    LinearIndependent ℂ (fun a : ℝ ↦ ⇑(sequence a)) := by
  apply (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp sequence
  intro a b h
  have he := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
  have he' : (Real.exp (-a) : ℂ) = Real.exp (-b) := by simpa [sequence] using he
  exact neg_injective (Real.exp_injective (Complex.ofReal_injective he'))

/-- Agreement at all positive reals; the proof uses only the positive integers. -/
theorem unique {P Q : Series}
    (h : ∀ u : ℝ, 0 < u → atPoint (-u) P = atPoint (-u) Q) : P = Q := by
  have hz : ∀ i : ℝ, (P - Q).coeff i * Complex.exp (-i) = 0 := by
    let v := (P - Q).coeff
    intro i
    by_cases hi : i ∈ v.support
    · refine linearIndependent_iff'.mp independent v.support
        (fun i ↦ v i * Complex.exp (-i)) ?_ i hi
      funext n
      have he : atPoint (-((n.toAdd : ℂ) + 1)) (P - Q) = 0 := by
        rw [map_sub, sub_eq_zero]
        simpa using h (n.toAdd + 1) (by positivity)
      simp only [atPoint, lift_apply, Finsupp.sum, smul_eq_mul] at he
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      refine Eq.trans (Finset.sum_congr rfl ?_) he
      intro j _
      simp [sequence, mul_assoc, ← Complex.exp_add, v, mul_add, add_comm]
    · rw [show (P - Q).coeff i = 0 from not_ne_iff.mp (Finsupp.mem_support_iff.not.mp hi),
        zero_mul]
  apply sub_eq_zero.mp
  apply coeffEquiv.injective
  exact Finsupp.ext fun i ↦ (mul_eq_zero.mp (hz i)).resolve_right (Complex.exp_ne_zero _)


variable {a b : ℝ} {P Q : Series}

/-- Frequencies lie in the additive monoid of the two rates. -/
def Generated (a b : ℝ) (P : Series) : Prop :=
  ∀ i, P.coeff i ≠ 0 → ∃ j k : ℕ, i = j * a + k * b

theorem Generated.add (hP : Generated a b P) (hQ : Generated a b Q) : Generated a b (P + Q) := by
  intro i hi
  by_cases hp : P.coeff i = 0
  · exact hQ i (by simpa [hp] using hi)
  exact hP i hp

theorem Generated.mul (hP : Generated a b P) (hQ : Generated a b Q) : Generated a b (P * Q) := by
  intro i hi
  rw [coeff_mul_apply_left, Finsupp.sum] at hi
  obtain ⟨j, hj, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  obtain ⟨k, l, he⟩ := hP j (Finsupp.mem_support_iff.mp hj)
  obtain ⟨v, w, he'⟩ := hQ (-j + i) (right_ne_zero_of_mul hj')
  refine ⟨k + v, l + w, ?_⟩
  push_cast
  linear_combination he + he'

theorem Generated.neg (hP : Generated a b P) (ha : 0 < a) (hb : 0 < b)
    {i : ℝ} (hi : i < 0) : P.coeff i = 0 := by
  by_contra hn
  obtain ⟨j, k, rfl⟩ := hP i hn
  exact hi.not_ge (by positivity)

theorem Generated.zero (hP : Generated a b P) (hQ : Generated a b Q)
    (ha : 0 < a) (hb : 0 < b) :
    (P * Q).coeff 0 = P.coeff 0 * Q.coeff 0 := by
  rw [coeff_mul_apply_left, Finsupp.sum, Finset.sum_eq_single 0]
  · simp
  · intro i hi hn
    have hi' := Finsupp.mem_support_iff.mp hi
    have h₀ : 0 < i := lt_of_le_of_ne (le_of_not_gt (fun h ↦ hi' (hP.neg ha hb h))) hn.symm
    rw [hQ.neg ha hb (by linarith), mul_zero]
  · intro h
    simp [not_ne_iff.mp (Finsupp.mem_support_iff.not.mp h)]

theorem generated_const (z : ℂ) : Generated a b (single 0 z) := by
  intro i hi
  refine ⟨0, 0, ?_⟩
  simp only [coeff_single, Finsupp.single_apply] at hi
  split at hi
  · subst i; simp
  · contradiction

theorem generated_atom {c : ℂ} {w : ℝ} (hw : w = a ∨ w = b) :
    Generated a b (single w c) := by
  intro i hi
  have h : w = i := by
    by_contra he
    simp [he] at hi
  rw [← h]
  rcases hw with rfl | rfl
  · exact ⟨1, 0, by simp⟩
  · exact ⟨0, 1, by simp⟩


/-- Denominator certificate, retaining the constant term and the
possible pole of a unit-modulus test point. -/
structure Certificate (a b : ℝ) (z : ℂ) (f : ℝ → ℂ) (P Q : Series) : Prop where
  num : Generated a b P
  den : Generated a b Q
  zero : Q.coeff 0 = 1
  pole : atPoint z Q ≠ 0
  eq : ∀ u : ℝ, 0 < u → atPoint (-u) P = f u * atPoint (-u) Q

theorem unit_test {z : ℂ} (hz : z.re = 0) (w : ℝ) {c : ℝ}
    (hc : c = 1 ∨ c ∈ Set.Ico (0 : ℝ) 1) (he : Complex.exp (w * z) ≠ -1) :
    atPoint z (1 + single w (c : ℂ)) ≠ 0 := by
  rw [map_add, map_one, atPoint, lift_single, smul_eq_mul]
  change 1 + (c : ℂ) * Complex.exp (w * z) ≠ 0
  rw [ne_eq, add_eq_zero_iff_neg_eq]
  intro h
  rcases hc with rfl | hc
  · exact he (by simpa using h.symm)
  have hh := congrArg norm h
  simp [Complex.norm_exp, hz, abs_of_nonneg hc.1] at hh
  exact hc.2.ne hh.symm

theorem certify {z : ℂ} {f : ℝ → ℂ} {r t : ℝ} (hf : Bank a b r t d f)
    (ha : 0 < a) (hb : 0 < b) (hr : r ∈ Set.Ico (0 : ℝ) 1) (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hz : z.re = 0) (hea : Complex.exp (a * z) ≠ -1) (heb : Complex.exp (b * z) ≠ -1) :
    ∃ P Q, Certificate a b z f P Q := by
  induction hf with
  | const c d =>
    refine ⟨single 0 c, 1, generated_const c, generated_const 1, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro u _
      simp [atPoint]
  | atom w c hw =>
    have hw' : w = a ∨ w = b := hw.imp And.left And.left
    have hw₀ : 0 < w := hw'.elim (fun h ↦ h.symm ▸ ha) (fun h ↦ h.symm ▸ hb)
    have hc : c = 1 ∨ c ∈ Set.Ico (0 : ℝ) 1 := by
      rcases hw with ⟨_, h | rfl⟩ | ⟨_, h | rfl⟩
      · exact .inl h
      · exact .inr hr
      · exact .inl h
      · exact .inr ht
    refine ⟨single w (c : ℂ), 1 + single w (c : ℂ), generated_atom hw',
      (generated_const 1).add (generated_atom hw'), ?_, unit_test hz w hc ?_, ?_⟩
    · simp [hw₀.ne']
    · rcases hw' with h | h <;> rw [h] <;> assumption
    · intro u _
      have hc' : 0 ≤ c := hc.elim (fun h ↦ by simp [h]) And.left
      have hn : 1 + (c * Real.exp (-w * u) : ℝ) ≠ 0 := by positivity
      unfold probe fermi
      suffices h : atPoint (-u) (single w (c : ℂ)) = ↑(c * Real.exp (-w * u) : ℝ) by
        rw [map_add, map_one, h, div_mul_cancel₀ _ (by exact_mod_cast hn)]
      simp [atPoint]
  | add _ _ ih ik =>
    obtain ⟨P, Q, h⟩ := ih
    obtain ⟨A, B, k⟩ := ik
    refine ⟨P * B + A * Q, Q * B, (h.num.mul k.den).add (k.num.mul h.den),
      h.den.mul k.den, ?_, ?_, ?_⟩
    · rw [h.den.zero k.den ha hb, h.zero, k.zero, one_mul]
    · rw [map_mul]
      exact mul_ne_zero h.pole k.pole
    · intro u hu
      rw [map_add, map_mul, map_mul, map_mul, h.eq u hu, k.eq u hu]
      ring
  | mul _ _ ih ik =>
    obtain ⟨P, Q, h⟩ := ih
    obtain ⟨A, B, k⟩ := ik
    refine ⟨P * A, Q * B, h.num.mul k.num, h.den.mul k.den, ?_, ?_, ?_⟩
    · rw [h.den.zero k.den ha hb, h.zero, k.zero, one_mul]
    · rw [map_mul]
      exact mul_ne_zero h.pole k.pole
    · intro u hu
      rw [map_mul, map_mul, h.eq u hu, k.eq u hu, mul_mul_mul_comm]
  | congr _ he ih =>
    obtain ⟨P, Q, h⟩ := ih
    exact ⟨P, Q, h.num, h.den, h.zero, h.pole, fun u hu ↦ by rw [← he hu, h.eq u hu]⟩


theorem Certificate.identity {z : ℂ} (h : Certificate a b z (signal p m) P Q) :
    aeval (atom 1) p * Q = (1 + atom 1 ^ m) * P := by
  apply unique
  intro u hu
  rw [map_mul, ← aeval_algHom_apply, map_mul, map_add, map_one, map_pow, point_atom, h.eq u hu]
  simp only [signal, target, Complex.ofReal_one, one_mul, Complex.ofReal_exp, Complex.ofReal_neg]
  change p.eval _ * _ = _
  have hn : 1 + Complex.exp (-↑u) ^ m ≠ 0 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    exact_mod_cast (by positivity : 1 + Real.exp (-u) ^ m ≠ 0)
  field_simp

theorem atom_pow (i : ℕ) : atom 1 ^ i = atom i := by
  induction i with
  | zero => simp [atom, one_def]
  | succ i ih =>
    rw [pow_succ, ih]
    simp [atom, single_mul_single]

theorem first_coeff (hQ : Generated a b Q) (ha : 0 < a) (hb : 0 < b) (hQ₀ : Q.coeff 0 = 1)
    (hp : p.coeff 0 = 0) : (aeval (atom 1) p * Q).coeff 1 = p.coeff 1 := by
  rw [aeval_eq_sum_range' (show p.natDegree < p.natDegree + 2 by omega),
    Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single 1]
  · simp [atom, hQ₀]
  · intro i _ hi
    by_cases hi₀ : i = 0
    · simp [hi₀, hp]
    have hh : (1 : ℝ) < i := by exact_mod_cast (by omega : 1 < i)
    rw [smul_mul_assoc, coeff_smul_apply, atom_pow, atom, coeff_single_mul_apply,
      hQ.neg ha hb (by linarith)]
    simp
  · simp

end Frequency

open Frequency

variable {a b ρ τ : ℝ}

theorem Bank.first (hf : Bank a b ρ τ d (signal p m)) (ha : 0 < a) (hb : 0 < b)
    (hr : ρ ∈ Set.Ico (0 : ℝ) 1) (ht : τ ∈ Set.Ico (0 : ℝ) 1)
    (hm : 1 < m) (hp : p.coeff 0 = 0) (hp' : p.coeff 1 ≠ 0) :
    ∃ j k : ℕ, (1 : ℝ) = j * a + k * b := by
  obtain ⟨P, Q, h⟩ := certify (z := 0) hf ha hb hr ht (by simp) (by norm_num) (by norm_num)
  apply h.num 1
  have he := first_coeff h.den ha hb h.zero hp
  rw [h.identity, add_mul, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    atom_pow, Frequency.atom,
    coeff_single_mul_apply, h.num.neg ha hb (i := -(m : ℝ) + 1) (by
      have : (1 : ℝ) < m := by exact_mod_cast hm
      linarith)] at he
  simpa using he.trans_ne hp'

theorem phase_pow (hm : 0 < m) : Complex.exp (phase m) ^ m = -1 := by
  rw [← Complex.exp_nat_mul, phase, mul_div_cancel₀ _
    (by exact_mod_cast hm.ne' : (m : ℂ) ≠ 0), Complex.exp_pi_mul_I]

theorem Bank.pole (hf : Bank a b ρ τ d (signal p m)) (ha : 0 < a) (hb : 0 < b)
    (hr : ρ ∈ Set.Ico (0 : ℝ) 1) (ht : τ ∈ Set.Ico (0 : ℝ) 1)
    (hm : 0 < m) (hp : p.eval (Complex.exp (phase m)) ≠ 0) :
    Complex.exp (a * phase m) = -1 ∨ Complex.exp (b * phase m) = -1 := by
  by_contra! h
  obtain ⟨P, Q, hc⟩ := certify (z := phase m) hf ha hb hr ht
    (by simp [phase, Complex.div_re]) h.1 h.2
  have he := congrArg (atPoint (phase m)) hc.identity
  rw [map_mul, ← aeval_algHom_apply, map_mul, map_add, map_one, map_pow, point_atom,
    Complex.ofReal_one, one_mul, phase_pow hm, add_neg_cancel, zero_mul] at he
  exact mul_ne_zero hp hc.pole he

theorem rate {w : ℝ} (hw : 0 < w) (hm : 0 < m)
    (h : Complex.exp (w * phase m) = -1) : ∃ k : ℕ, w = (2 * k + 1 : ℕ) * (m : ℝ) := by
  rw [← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨j, he⟩ := h
  have h' : w = (2 * (j : ℝ) + 1) * m := by
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    unfold phase at he
    field_simp at he
    apply Complex.ofReal_injective
    push_cast
    linear_combination he
  have hj : 0 ≤ j := by
    by_contra! hn
    have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
    exact hw.not_ge (h'.trans_le (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
  refine ⟨j.toNat, ?_⟩
  have hcast : (j.toNat : ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg hj
  simpa [hcast] using h'

theorem Bank.swap {f : ℝ → ℂ} (hf : Bank a b ρ τ d f) : Bank b a τ ρ d f := by
  induction hf with
  | const c d => exact .const c d
  | atom w c hw => exact .atom w c hw.symm
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k
  | congr _ he h => exact h.congr he

/-- The pole forces a fast rate, and the first coefficient forces
the reciprocal of a positive integer for the other rate. -/
theorem Bank.rates (hf : Bank a b ρ τ d (signal p m)) (ha : 0 < a) (hab : a ≤ b)
    (hr : ρ ∈ Set.Ico (0 : ℝ) 1) (ht : τ ∈ Set.Ico (0 : ℝ) 1)
    (hm : 1 < m) (hp : p.coeff 0 = 0) (hp' : p.coeff 1 ≠ 0)
    (he : p.eval (Complex.exp (phase m)) ≠ 0) :
    ∃ h n : ℕ, 0 < h ∧ Odd n ∧ h * a = 1 ∧ b = (m * n : ℕ) := by
  have hb := ha.trans_le hab
  obtain ⟨j, k, hj⟩ := hf.first ha hb hr ht hm hp hp'
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have high {w : ℝ} (hw : 0 < w) (h : Complex.exp (w * phase m) = -1) :
      1 < w := by
    obtain ⟨i, rfl⟩ := rate hw (by omega : 0 < m) h
    exact hm'.trans_le (le_mul_of_one_le_left (by positivity) (by exact_mod_cast
      (by omega : 1 ≤ 2 * i + 1)))
  have low {i : ℕ} (h : 1 < b) (hi : (i : ℝ) * b ≤ 1) : i = 0 := by
    by_contra hn
    have h₁ : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    exact h.not_ge ((le_mul_of_one_le_left hb.le h₁).trans hi)
  have hpole : Complex.exp (b * phase m) = -1 := by
    rcases hf.pole ha hb hr ht (by omega) he with h | h
    · have hh := high ha h
      obtain rfl : k = 0 := low (hh.trans_le hab) (by nlinarith)
      obtain rfl : j = 0 := by
        by_contra hn
        have h₁ : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        norm_num at hj
        nlinarith
      norm_num at hj
    exact h
  obtain rfl : k = 0 := low (high hb hpole) (by nlinarith)
  obtain ⟨i, heq⟩ := rate hb (by omega) hpole
  refine ⟨j, 2 * i + 1, ?_, ⟨i, rfl⟩, by simpa using hj.symm, by simpa [mul_comm] using heq⟩
  by_contra! hn
  simp [Nat.eq_zero_of_le_zero hn] at hj

end

end TDCSG.Continuation.ThermalTensor

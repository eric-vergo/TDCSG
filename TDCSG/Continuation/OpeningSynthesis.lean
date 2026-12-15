/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.FullTrace
public import TDCSG.CriticalRadius.SturmianTwoRimsMixed
public import TDCSG.Physics.HingePosition
import Mathlib.Data.Nat.GCD.Prime

/-!
# Prime support of a character reading and golden mechanical records

If the character level is chosen to equal the least common multiple of the disk
orders, the real reading at any rational weight in the open unit interval detects
whether golden records can have two successive contacts at an arbitrarily high
minimum. At index two, the lcm and gcd levels detect distinct parity constraints
on a strict hinge register. The full dimension of the rotation field need not be determined.
-/

@[expose] public section

namespace TDCSG.Continuation.OpeningSynthesis

open ThermalCover RealThermal.Half CriticalRadius CriticalRadius.Sturmian
open Suspension Physics.SpinMask Walls.MixedSpelling

variable {N M : ℕ} [NeZero N] [NeZero M] {r : ℚ}

omit [NeZero N] in
private theorem prime_zero (χ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime) :
    χ p = 0 ↔ p ∣ N := by
  rw [MulChar.apply_eq_zero_iff, ZMod.isUnit_iff_coprime, hp.coprime_iff_not_dvd, not_not]

/-- A rational reading fixes the prime divisors of the level, even when
the row is determined only up to conjugation. -/
theorem primeFactors_eq (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hr : 0 < r) (hlt : r < 1) (he : (kernel χ r).re = (kernel ψ r).re) :
    N.primeFactors = M.primeFactors := by
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero (NeZero.ne N),
    Nat.mem_primeFactors_of_ne_zero (NeZero.ne M)]
  refine and_congr_right fun hp ↦ ?_
  rw [← prime_zero χ hp, ← prime_zero ψ hp]
  rcases (FullTrace.rational_eq_iff χ ψ hr hlt).mp he with h | h <;> simp [h p]

/-- The principal characters realize every ambiguity left by prime support. -/
theorem principal_eq_iff (hr : 0 < r) (hlt : r < 1) :
    (kernel (1 : DirichletCharacter ℂ N) r).re = (kernel (1 : DirichletCharacter ℂ M) r).re ↔
      N.primeFactors = M.primeFactors := by
  refine ⟨primeFactors_eq _ _ hr hlt, fun hs ↦ ?_⟩
  apply (FullTrace.rational_eq_iff _ _ hr hlt).mpr
  left
  intro i
  have aux (k : ℕ) (hk : k ≠ 0) :
      ¬ IsUnit (i : ZMod k) ↔ ∃ p ∈ k.primeFactors, p ∣ i := by
    simp only [ZMod.isUnit_iff_coprime, Nat.Prime.not_coprime_iff_dvd,
      Nat.mem_primeFactors_of_ne_zero hk]
    exact exists_congr fun _ ↦ by tauto
  have hu : ¬ IsUnit (i : ZMod N) ↔ ¬ IsUnit (i : ZMod M) := by
    rw [aux N (NeZero.ne N), aux M (NeZero.ne M), hs]
  by_cases h : IsUnit (i : ZMod N)
  · exact (MulChar.one_apply h).trans (MulChar.one_apply ((not_iff_not.mp hu).mp h)).symm
  exact (MulChar.apply_eq_zero_iff.mpr h).trans (MulChar.apply_eq_zero_iff.mpr (hu.mp h)).symm

/-- Level statistics identifiable uniformly over all input characters are exactly
those constant on levels with equal prime support. -/
theorem level_invariant_iff {β : Type*} (f : ℕ → β) (hr : 0 < r) (hlt : r < 1) :
    (∀ (a b : ℕ) [NeZero a] [NeZero b] (χ : DirichletCharacter ℂ a)
      (ψ : DirichletCharacter ℂ b), (kernel χ r).re = (kernel ψ r).re → f a = f b) ↔
    ∀ (a b : ℕ) [NeZero a] [NeZero b], a.primeFactors = b.primeFactors → f a = f b := by
  exact ⟨fun h a b _ _ hs ↦ h a b 1 1 ((principal_eq_iff hr hlt).mpr hs),
    fun h a b _ _ χ ψ he ↦ h a b (primeFactors_eq χ ψ hr hlt he)⟩

/-- An attained minimum above the given bound for a pair with zero signed
turn totals. Exactly the first two words at the indicated phase require
the rim. The minimum for this pair is independent of phase. -/
def GoldenTwoRims (m n : ℕ) (B : ℝ) : Prop :=
  ∃ (w : Bool → Word) (R : ℝ) (z : ℕ → ℂ), B < R ∧ (∀ b, turns (w b) = 0) ∧
    (∀ x r, R ≤ r ↔ ∃ y, MixedTracks m n r w (bit alpha x) y) ∧
    MixedTracks m n R w (bit alpha (1 - alpha)) z ∧
    ∀ i, (¬ ∃ s < R, Walls.MixedSpelling.Active m n s (w (bit alpha (1 - alpha) i)) (z i)) ↔ i ≤ 1

variable {m n : ℕ}

/-- Prime support suffices even with the two-contact and zero-turn constraints. -/
theorem goldenTwoRims_iff (hm : 1 < m) (hn : 1 < n) (B : ℝ) :
    GoldenTwoRims m n B ↔ 5 ∣ m.lcm n := by
  have hN := Nat.lcm_ne_zero (show m ≠ 0 by omega) (show n ≠ 0 by omega)
  rw [← alpha_mem_iff hN]
  obtain ⟨hp, ho⟩ := alpha_mem_Ioo
  constructor
  · rintro ⟨w, R, z, _, _, _, h, _⟩
    exact (mixedTracks_iff hm hn alpha_irrational hp ho (1 - alpha)).mp ⟨R, w, z, h⟩
  intro ha
  obtain ⟨d, w, hd, ht, hw⟩ := spell_mixed_pair hm hn hp ha
  obtain ⟨v, _, hv, R, hB, _, _, hR, _, _, hz, he⟩ :=
    unbounded_mixed_two_rims hN alpha_irrational hp ho hd hw B
  exact ⟨v, R, _, hB, fun b ↦ (hv b).trans (ht b), hR, hz, he⟩

private theorem prime_test (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hr : 0 < r) (hlt : r < 1) (he : (kernel χ r).re = (kernel ψ r).re)
    {p : ℕ} (hp : p.Prime) : ψ p = 0 ↔ p ∣ N := by
  rw [prime_zero ψ hp]
  simpa [Nat.mem_primeFactors, hp, NeZero.ne N, NeZero.ne M] using
    (Finset.ext_iff.mp (primeFactors_eq χ ψ hr hlt he) p).symm

/-- At the prescribed lcm level, any character row explaining the reading,
even at a different level, gives the same test at index five. -/
theorem goldenTwoRims_iff_zero [NeZero (m.lcm n)] (hm : 1 < m) (hn : 1 < n) (B : ℝ)
    (χ : DirichletCharacter ℂ (m.lcm n)) (ψ : DirichletCharacter ℂ M)
    (hr : 0 < r) (hlt : r < 1) (he : (kernel χ r).re = (kernel ψ r).re) :
    GoldenTwoRims m n B ↔ ψ 5 = 0 := by
  rw [goldenTwoRims_iff hm hn]
  simpa using (prime_test χ ψ hr hlt he (by decide : Nat.Prime 5)).symm

open Physics.HingeSpin

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ℝ}

/-- A zero at two in a row explaining the lcm reading removes the sign
restriction on the positional permutation of a strict hinge register. -/
theorem position_iff [NeZero (m.lcm n)] (P : Register ι m n R) (hm : 1 < m) (hn : 1 < n)
    (p : Equiv.Perm ι) (χ : DirichletCharacter ℂ (m.lcm n)) (ψ : DirichletCharacter ℂ M)
    (hr : 0 < r) (hlt : r < 1) (he : (kernel χ r).re = (kernel ψ r).re) :
    (∃ w, ∀ i, (eval m n R w).1 (P.site i) = P.site (p i)) ↔
      ψ 2 = 0 ∨ Equiv.Perm.sign p = 1 := by
  have h : ψ 2 = 0 ↔ 2 ∣ m.lcm n := by simpa using prime_test χ ψ hr hlt he Nat.prime_two
  rw [P.exists_word_iff hm hn, h, Nat.prime_two.dvd_lcm, ← even_iff_two_dvd,
    ← even_iff_two_dvd, or_assoc]

/-- For relative spin signs, it is a nonzero entry at two in a row explaining
the gcd reading that removes the parity restriction. -/
theorem mask_iff [NeZero (m.gcd n)] (P : Register ι m n R) (w : Word) (S : Finset ι)
    (χ : DirichletCharacter ℂ (m.gcd n)) (ψ : DirichletCharacter ℂ M)
    (hr : 0 < r) (hlt : r < 1) (he : (kernel χ r).re = (kernel ψ r).re) :
    (∃ u, ∀ i v, (eval m n R u).2 (P.site i, v) =
      (eval m n R w).2 (P.site i, if i ∈ S then -v else v)) ↔ ψ 2 ≠ 0 ∨ Even S.card := by
  have h : ψ 2 = 0 ↔ 2 ∣ m.gcd n := by simpa using prime_test χ ψ hr hlt he Nat.prime_two
  rw [relative_masks, ne_eq, h, Nat.dvd_gcd_iff, ← even_iff_two_dvd, ← even_iff_two_dvd,
    not_and_or, Nat.not_even_iff_odd, Nat.not_even_iff_odd, or_assoc]

/-- Two possible levels of the same reading give different rotation-field dimensions. -/
theorem five_twentyFive (hr : 0 < r) (hlt : r < 1) :
    (kernel (1 : DirichletCharacter ℂ 5) r).re = (kernel (1 : DirichletCharacter ℂ 25) r).re ∧
      Module.finrank ℚ (cyclotomicField 5) = 4 ∧ Module.finrank ℚ (cyclotomicField 25) = 20 := by
  rw [principal_eq_iff hr hlt, finrank_cyclotomicField_of_ne_zero (by decide : 5 ≠ 0),
    finrank_cyclotomicField_of_ne_zero (by decide : 25 ≠ 0)]
  exact ⟨(Nat.primeFactors_pow 5 (by decide : 2 ≠ 0)).symm, by decide, by decide⟩

end TDCSG.Continuation.OpeningSynthesis

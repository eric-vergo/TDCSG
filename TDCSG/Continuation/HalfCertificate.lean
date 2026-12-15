/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
module

public import TDCSG.Continuation.HalfCertificateRigidity

/-!
# A real half-weight reading for characters with integral traces

The rows may have different positive moduli. Each may independently use fourth
or sixth roots of unity at units. No parity hypothesis on either modulus is needed.
-/

@[expose] public section

open ComplexConjugate

namespace TDCSG.Continuation.RealThermal.Half

open ThermalCover

variable {N M L : ℕ} [NeZero N] [NeZero M] {χ : DirichletCharacter ℂ N}
  {ψ : DirichletCharacter ℂ M} {x y : ℕ → ℤ} {u v : Bool}

omit [NeZero N] in
private theorem last (hx : ∀ i : ℕ, tr (χ i) = (x i : ℂ)) (h : N ∣ L) (hl : 1 ≤ L) :
    x L = (if N = 1 then 2 else 0) ∧ (x (L - 1) = 2 ∨ x (L - 1) = -2) := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  constructor
  · have he := hx L
    rw [hz] at he
    split
    · rename_i hn
      subst N
      rw [show (0 : ZMod 1) = 1 from Subsingleton.elim _ _, map_one, tr_one] at he
      exact_mod_cast he.symm
    rename_i hn
    rw [χ.map_zero' hn, tr_zero] at he
    exact_mod_cast he.symm
  have he := hx (L - 1)
  rw [Nat.cast_sub hl, hz, Nat.cast_one, zero_sub] at he
  have hs : χ (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
  rcases sq_eq_one_iff.mp hs with ha | ha
  · rw [ha, tr_one] at he
    left; exact_mod_cast he.symm
  rw [ha, tr] at he
  simp only [map_neg, map_one] at he
  right
  exact_mod_cast (show (x (L - 1) : ℂ) = -2 by linear_combination -he)

private theorem level_one (hx : ∀ i : ℕ, tr (χ i) = (x i : ℂ))
    (hy : ∀ i : ℕ, tr (ψ i) = (y i : ℂ))
    (h : (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re) : N = 1 ↔ M = 1 := by
  let K := N * M * 2 - 2
  have hk : K + 2 = N * M * 2 := by
    have := Nat.mul_pos (NeZero.pos N) (NeZero.pos M)
    unfold K
    omega
  have hn : N ∣ K + 2 := hk.symm ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hm : M ∣ K + 2 := hk.symm ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hf := stop hx hy h hn hm
  rw [forward, forward] at hf
  obtain ⟨ha, hb⟩ := last hx hn (by omega)
  obtain ⟨hc, hd⟩ := last hy hm (by omega)
  rw [show K + 2 - 1 = K + 1 by omega] at hb hd
  split at ha <;> split at hc <;> simp_all only [iff_true, iff_false, not_true_eq_false] <;> omega

omit [NeZero N] in
private theorem even_of_zero (h : χ 2 = 0) : 2 ∣ N := by
  rw [← even_iff_two_dvd, ← Nat.not_odd_iff_even, ← Nat.coprime_two_left,
    ← ZMod.isUnit_iff_coprime]
  intro hu
  exact (hu.map χ).ne_zero (by simpa using h)

private theorem recover (hu : Alphabet u (fun i : ℕ ↦ χ i))
    (hv : Alphabet v (fun i : ℕ ↦ ψ i))
    (h : (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re) :
    (∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)) := by
  obtain ⟨X, hX, _, hx⟩ := encode hu (by intro i j; rw [Nat.cast_mul, map_mul])
  obtain ⟨Y, hY, _, hy⟩ := encode hv (by intro i j; rw [Nat.cast_mul, map_mul])
  have hl := level_one hx hy h
  by_cases hn : N = 1
  · have hm := hl.mp hn
    subst N M
    left
    intro i
    rw [show (i : ZMod 1) = 1 from Subsingleton.elim _ _, map_one, map_one]
  have hm := mt hl.mpr hn
  by_cases hz : χ 2 ≠ 0 ∨ ψ 2 ≠ 0
  · obtain ⟨hs, ha⟩ := early_kernel hn hm hu hv hz h
    have he : ∀ i : ℕ, tr (χ i) = tr (ψ i) := by
      intro i
      cases i with
      | zero => rw [Nat.cast_zero, Nat.cast_zero, χ.map_zero' hn, ψ.map_zero' hm]
      | succ i =>
        rw [hx, hy]
        apply congrArg (Int.cast : ℤ → ℂ)
        apply rigid hX hY _ _ _ (by omega)
        · intro j hj hj'
          exact Int.cast_injective (α := ℂ) (by rw [← hx, ← hy, ha j hj hj'])
        intro n
        simpa [hs] using prefix_of_kernel hx hy hn hm h n
    refine orientation (x := fun i ↦ χ i) (y := fun i ↦ ψ i) he ?_
    intro i j
    rw [← map_mul, ← map_mul, ← Nat.cast_mul, ← Nat.cast_mul, he]
  push Not at hz
  apply (RealThermal.kernel_eq_iff χ ψ (q := 1 / 2) (by norm_num) (by norm_num)
    (.inr ⟨even_of_zero hz.1, even_of_zero hz.2⟩)).mp
  simpa using h

/-- A single ungated real half-weight reading identifies the row up to global
conjugation for two independently chosen fourth- or sixth-root alphabets. -/
theorem kernel_eq_iff (hu : Alphabet u (fun i : ℕ ↦ χ i))
    (hv : Alphabet v (fun i : ℕ ↦ ψ i)) :
    (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re ↔
      (∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)) := by
  refine ⟨recover hu hv, ?_⟩
  have hh : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  rw [← (hasSum_kernel χ hh).tsum_eq, ← (hasSum_kernel ψ hh).tsum_eq]
  rintro (he | he)
  · simp only [he]
  conv_rhs => rw [← Complex.conj_re, Complex.conj_tsum]
  simp only [he, map_mul, map_pow, map_div₀, map_one, map_ofNat]

/-- The same recovery for the ordinary generating series, starting at index one. -/
theorem series_eq_iff (hu : Alphabet u (fun i : ℕ ↦ χ i))
    (hv : Alphabet v (fun i : ℕ ↦ ψ i)) :
    (∑' i : ℕ, χ (↑(i + 1 : ℕ)) * (1 / 2 : ℂ) ^ (i + 1)).re =
      (∑' i : ℕ, ψ (↑(i + 1 : ℕ)) * (1 / 2 : ℂ) ^ (i + 1)).re ↔
        (∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)) := by
  have hh : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  rw [(hasSum_kernel χ hh).tsum_eq, (hasSum_kernel ψ hh).tsum_eq, kernel_eq_iff hu hv]

end TDCSG.Continuation.RealThermal.Half

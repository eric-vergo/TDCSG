/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.HalfCertificateCode

/-!
# From an ungated half reading to integer prefix tests
-/

@[expose] public section

open ComplexConjugate

namespace TDCSG.Continuation.RealThermal.Half

open ThermalCover RationalRow DigitNorm

noncomputable section

variable {N M L : ℕ} [NeZero N] [NeZero M] {χ : DirichletCharacter ℂ N}
  {ψ : DirichletCharacter ℂ M} {x y : ℕ → ℤ}

/-- The forward carry after reading positions one through `n`. -/
def forward (x y : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => 2 * forward x y i + x (i + 1) - y (i + 1)

private theorem scaled (hx : ∀ i : ℕ, tr (χ i) = (x i : ℂ))
    (hN : N ∣ L) :
    (2 : ℂ) ^ L * (1 - (1 / 2 : ℂ) ^ L) * tr (kernel χ (1 / 2)) =
      (forward x 0 L : ℂ) := by
  have hh := period_kernel χ hN (z := 1 / 2) (by norm_num)
  have hg := congrArg (conj : ℂ →+* ℂ) hh
  simp only [map_mul, map_sub, map_pow, map_one, block, map_sum, map_div₀, map_ofNat] at hg
  have he : (1 - (1 / 2 : ℂ) ^ L) * tr (kernel χ (1 / 2)) =
      1 / 2 * block (fun i ↦ (x (i + 1) : ℂ)) (1 / 2) L := by
    rw [tr, mul_add, ← hh, ← hg, ← mul_add]
    simp only [block, ← Finset.sum_add_distrib, ← add_mul, ← hx, tr]
  rw [mul_assoc, he]
  clear hN hh hg he
  induction L with
  | zero => simp [forward, block]
  | succ L ih =>
    rw [block_succ, forward]
    simp only [Pi.zero_apply, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat, sub_zero]
    rw [pow_succ, mul_add (1 / 2), mul_add, mul_right_comm, ih]
    rw [div_pow, one_pow]
    field_simp

omit [NeZero N] in
theorem trace_bound (hx : ∀ i : ℕ, tr (χ i) = (x i : ℂ)) (i : ℕ) : |x i| ≤ 2 := by
  have h := tr_norm (Digit.mulChar χ (i : ZMod N))
  rw [hx, Complex.norm_intCast] at h
  exact_mod_cast h

theorem stop (hx : ∀ i : ℕ, tr (χ i) = (x i : ℂ)) (hy : ∀ i : ℕ, tr (ψ i) = (y i : ℂ))
    (h : (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re) (hN : N ∣ L) (hM : M ∣ L) :
    forward x y L = 0 := by
  have he : tr (kernel χ (1 / 2)) = tr (kernel ψ (1 / 2)) := by
    rw [tr, tr, Complex.add_conj, Complex.add_conj, h]
  have hs := scaled hx hN
  rw [he, scaled hy hM] at hs
  have eq : forward x y L = forward x 0 L - forward y 0 L := by
    clear hN hM hs
    induction L with
    | zero => simp [forward]
    | succ L ih => simp [forward, ih]; ring
  rw [eq, sub_eq_zero]
  exact_mod_cast hs.symm

/-- Forward and reflected carry equations for every requested finite prefix. -/
structure Prefix (x y : ℕ → ℤ) (opp : Bool) (n : ℕ) (R : ℕ → ℤ) : Prop where
  back : R 0 = 0
  bound : ∀ i ≤ n, |forward x y i| < 4
  step : ∀ i, 1 ≤ i → i ≤ n →
    2 * R i = R (i - 1) + x i + (if opp then y i else -y i)

omit [NeZero N] in
private theorem reflect (hx : ∀ i : ℕ, tr (χ i) = (x i : ℂ)) (hN : N ∣ L)
    (i : ℕ) (hi : i ≤ L) : (x (L - i) : ℂ) = χ (-1) * x i := by
  have he : (↑(L - i : ℕ) : ZMod N) = -1 * i := by
    rw [Nat.cast_sub hi, (ZMod.natCast_eq_zero_iff _ _).mpr hN]; ring
  rw [← hx, ← hx, he, map_mul, tr_sign (by rw [← map_pow, neg_one_sq, map_one])]

theorem prefix_of_kernel (hx : ∀ i : ℕ, tr (χ i) = (x i : ℂ)) (hy : ∀ i : ℕ, tr (ψ i) = (y i : ℂ))
    (hN : N ≠ 1) (hM : M ≠ 1)
    (h : (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re) (n : ℕ) :
    ∃ R, Prefix x y (decide (χ (-1) ≠ ψ (-1))) n R := by
  classical
  let L := N * M * (n + 1)
  have h₁ : N ∣ L := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have h₂ : M ∣ L := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hL : n < L := Nat.le_mul_of_pos_left _ (Nat.mul_pos (NeZero.pos N) (NeZero.pos M))
  have he := stop hx hy h h₁ h₂
  have hz : forward x y (L - 1) = 0 := by
    have aux {K : ℕ} {z : ℕ → ℤ} {φ : DirichletCharacter ℂ K} (hk : K ≠ 1) (hd : K ∣ L)
        (hf : ∀ i : ℕ, tr (φ i) = (z i : ℂ)) : z L = 0 := by
      have hh := hf L
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, φ.map_zero' hk, tr_zero] at hh
      exact_mod_cast hh.symm
    rw [← Nat.sub_add_cancel (show 1 ≤ L by omega), forward, Nat.sub_add_cancel (by omega),
      aux hN h₁ hx, aux hM h₂ hy] at he
    omega
  have hu : χ (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
  have hv : ψ (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
  obtain ⟨s, hs⟩ : ∃ s : ℤ, (s : ℂ) = χ (-1) := by
    rcases sq_eq_one_iff.mp hu with hu | hu
    · exact ⟨1, by simp [hu]⟩
    exact ⟨-1, by simp [hu]⟩
  refine ⟨fun i ↦ -s * forward x y (L - 1 - i), ⟨by simp [hz], ?_, ?_⟩⟩
  · intro i hi
    have hil : i ≤ L := by omega
    clear hi
    induction hil using Nat.decreasingInduction with
    | self => simp [he]
    | of_succ i hi ih =>
      rw [forward, abs_lt] at ih
      have ha := abs_le.mp (trace_bound hx (i + 1))
      have hb := abs_le.mp (trace_bound hy (i + 1))
      rw [abs_lt]
      omega
  intro i hi hil
  have hr : s * (x (L - i) - y (L - i)) =
      x i + (if decide (χ (-1) ≠ ψ (-1)) then y i else -y i) := by
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_mul, Int.cast_sub, hs, reflect hx h₁ i (by omega), reflect hy h₂ i (by omega)]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hu.trans hv.symm) with he | he
    · simp [← he]; linear_combination (x i - y i : ℂ) * hu
    have hn : χ (-1) ≠ ψ (-1) := by intro he'; rw [he'] at he hu; grind
    simp [hn]
    linear_combination (x i + y i : ℂ) * hu - χ (-1) * y i * he
  rw [show L - 1 - (i - 1) = L - i by omega,
    show L - 1 - i = (L - i) - 1 by omega]
  have hf : forward x y (L - i) =
      2 * forward x y (L - i - 1) + x (L - i) - y (L - i) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ L - i by omega), forward]
    rw [Nat.sub_add_cancel (by omega)]
  rw [hf]
  linear_combination hr

variable {u v : Bool}

omit [NeZero N] in
theorem first_trace (hx : ∀ i : ℕ, tr (χ i) = (x i : ℂ)) : x 1 = 2 := by
  have he := hx 1
  rw [Nat.cast_one, map_one, tr_one] at he
  exact_mod_cast he.symm

/-- The integer trace certificate applies to actual ungated readings. If a row
survives at two, opposite parities are impossible and the first six traces agree. -/
theorem early_kernel (hN : N ≠ 1) (hM : M ≠ 1)
    (hu : Alphabet u (fun i : ℕ ↦ χ i)) (hv : Alphabet v (fun i : ℕ ↦ ψ i))
    (hz : χ 2 ≠ 0 ∨ ψ 2 ≠ 0)
    (h : (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re) :
    χ (-1) = ψ (-1) ∧ ∀ i : ℕ, 1 ≤ i → i ≤ 6 → tr (χ i) = tr (ψ i) := by
  obtain ⟨X, hX, hX₂, hx⟩ := encode hu (by intro i j; rw [Nat.cast_mul, map_mul])
  obtain ⟨Y, hY, hY₂, hy⟩ := encode hv (by intro i j; rw [Nat.cast_mul, map_mul])
  obtain ⟨R, hr⟩ := prefix_of_kernel hx hy hN hM h 24
  have ht : Tests (decide (χ (-1) ≠ ψ (-1))) X Y (forward (read X) (read Y)) R := by
    refine ⟨?_, ?_, fun i _ hi ↦ hr.bound i hi, ?_, fun i hi hi' ↦ hr.step i (by omega) hi'⟩
    · simp [forward, first_trace hx, first_trace hy]
    · have he := hr.step 1 le_rfl (by decide)
      rw [first_trace hx, first_trace hy, Nat.sub_self, hr.back] at he
      cases hs : decide (χ (-1) ≠ ψ (-1)) <;> rw [hs] at he <;> simp at he ⊢ <;> omega
    intro i hi _
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ i), forward]
    rw [Nat.sub_add_cancel (by omega)]
  have hn : X 2 ≠ 12 ∨ Y 2 ≠ 12 := by simpa [hX₂, hY₂] using hz
  obtain ⟨hs, ha⟩ := early hX hY ht hn
  refine ⟨by simpa using hs, ?_⟩
  intro i hi hl
  rcases eq_or_lt_of_le hi with rfl | hi
  · simp
  rw [hx, hy, ha i hi hl]

end

end TDCSG.Continuation.RealThermal.Half

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.OddTrace
public import TDCSG.Continuation.Twelfth
import TDCSG.Continuation.ReadingPrecision

/-!
# Recovering odd components from a trace congruence

For two roots of unity, multiplying the trace difference by the first root
gives the product of its differences from the two orientations of the second.
A factor with distinct odd components cancels modulo two by a geometric sum.
For characters of opposite signs, reversing a common period supplies the
congruence at index two.
-/

@[expose] public section

open ComplexConjugate Finset

namespace TDCSG.Continuation.RealThermal.Half.FullTrace

open DigitNorm OddTrace RationalRow ThermalCover

variable {q b : ℕ} {x y : ℂ}

private theorem cancel_factor {z : ℂ} (hq : 0 < q) (hb : Odd b)
    (hx : x ^ (q * b) = 1) (hy : y ^ (q * b) = 1) (hne : y ^ q ≠ x ^ q)
    (hz : IsIntegral ℤ z) (h : IsIntegral ℤ ((x - y) * z / 2)) :
    IsIntegral ℤ (z / 2) := by
  have hp := Nat.mul_pos hq hb.pos
  have hx₀ := ne_zero hp hx
  have dx : Digit x := .inr ⟨_, hp, hx⟩
  have dy : Digit y := .inr ⟨_, hp, hy⟩
  let u := y / x
  have du := dy.div dx
  have hu : u ^ q ≠ 1 := by
    rw [ne_eq, show u = y / x from rfl, div_pow, div_eq_one_iff_eq (pow_ne_zero _ hx₀)]
    exact hne
  have hs : (∑ i ∈ range b, (u ^ q) ^ i) = 0 := by
    have hu' : u ^ (q * b) = 1 := by dsimp [u]; rw [div_pow, hy, hx, div_one]
    have he := geom_sum_mul (u ^ q) b
    rw [← pow_mul, hu', sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hu)
  have hd : IsIntegral ℤ ((1 - u) * z / 2) := by
    convert dx.inv.isIntegral.mul h using 1
    dsimp [u]
    field_simp
  have hi : IsIntegral ℤ (∑ i ∈ range b, (1 - (u ^ q) ^ i) * z / 2) := by
    refine IsIntegral.sum _ fun i _ ↦ ?_
    have ht := IsIntegral.sum (s := range (q * i)) (fun j ↦ u ^ j)
      (fun j _ ↦ (du.pow j).isIntegral)
    rw [← pow_mul, ← neg_sub, ← geom_sum_mul]
    convert ht.mul hd using 1
    ring
  rw [← sum_div, ← sum_mul, sum_sub_distrib, hs, sum_const, card_range, nsmul_eq_mul,
    mul_one, sub_zero] at hi
  obtain ⟨k, hk⟩ := hb
  rw [hk] at hi
  convert hi.sub ((isIntegral_natCast k).mul hz) using 1
  push_cast
  ring

private theorem odd_roots (hq : 0 < q) (hb : Odd b) (hx : x ^ (q * b) = 1)
    (hy : y ^ (q * b) = 1) (h : IsIntegral ℤ ((tr x - tr y) / 2)) :
    y ^ q = x ^ q ∨ conj (y ^ q) = x ^ q := by
  have hp := Nat.mul_pos hq hb.pos
  have hc : conj y ^ (q * b) = 1 := by rw [← map_pow, hy, map_one]
  have dx : Digit x := .inr ⟨_, hp, hx⟩
  have dy : Digit y := .inr ⟨_, hp, hy⟩
  have dc : Digit (conj y) := .inr ⟨_, hp, hc⟩
  have aux {w : ℂ} (d : Digit w) (hw : w ^ (q * b) = 1) : w * conj w = 1 := by
    rw [conj_inv d, mul_inv_cancel₀ (ne_zero hp hw)]
  rw [map_pow]
  by_contra! hh
  have hi : IsIntegral ℤ ((x - y) * (x - conj y) / 2) := by
    convert dx.isIntegral.mul h using 1
    unfold tr
    linear_combination (aux dy hy - aux dx hx) / 2
  have hj := cancel_factor hq hb hx hy hh.1 (dx.isIntegral.sub dc.isIntegral) hi
  have hk := cancel_factor hq hb hx hc hh.2 isIntegral_one (by simpa using hj)
  have he := eq_or_neg_of_integral_half Digit.one Digit.zero (by simpa using hk)
  simp at he

/-- A trace congruence modulo two recovers a nontrivial odd component up to
conjugation. A zero competitor has the same trace residue as one. -/
theorem odd_component (hq : 0 < q) (hb : Odd b) (hx : x ^ (q * b) = 1) (hx' : x ^ q ≠ 1)
    (hy : y = 0 ∨ y ^ (q * b) = 1) (h : IsIntegral ℤ ((tr x - tr y) / 2)) :
    y ^ q = x ^ q ∨ conj (y ^ q) = x ^ q := by
  rcases hy with rfl | hy
  · have hi : IsIntegral ℤ ((tr x - tr 1) / 2) := by
      convert h.sub isIntegral_one using 1
      rw [tr_one, tr_zero]
      ring
    have he := odd_roots hq hb hx (one_pow (q * b) : (1 : ℂ) ^ _ = 1) hi
    simp [Ne.symm hx'] at he
  exact odd_roots hq hb hx hy h

variable {N M L : ℕ} [NeZero N] [NeZero M] {χ : DirichletCharacter ℂ N}
  {ψ : DirichletCharacter ℂ M}

private theorem level_ne_one (hs : χ (-1) ≠ ψ (-1))
    (h : (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re) : N ≠ 1 := by
  rintro rfl
  have hc : χ = 1 := by
    apply DFunLike.ext
    intro a
    rw [show a = 1 from Subsingleton.elim _ _, map_one, map_one]
  by_cases hm : M = 1
  · subst M
    apply hs
    rw [show (-1 : ZMod 1) = 1 from Subsingleton.elim _ _, map_one, map_one]
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hm
  let : NeZero p := ⟨hp.ne_zero⟩
  have hlt : 0 < 1 / ((2 : ℝ) ^ p - 1) :=
    one_div_pos.mpr (sub_pos.mpr (one_lt_pow₀ (by norm_num) hp.ne_zero))
  rw [← Twelfth.prime_gap p hp, ← hc, h] at hlt
  exact (Twelfth.le_principal_of_dvd ψ hd).not_gt (sub_pos.mp hlt)

omit [NeZero N] in
private theorem reflect (χ : DirichletCharacter ℂ N) (hn : N ∣ L + 1)
    (j : ℕ) (hj : j < L) :
    tr (row χ (L - 1 - j)) = χ (-1) * tr (row χ j) := by
  have hs : χ (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
  rw [← tr_sign hs, row, row, ← map_mul, neg_one_mul,
    show L - 1 - j + 1 = L + 1 - (j + 1) by omega, Nat.cast_sub (by omega : j + 1 ≤ L + 1),
    (ZMod.natCast_eq_zero_iff _ _).mpr hn, zero_sub]

/-- For opposite signs a real tie forces the trace difference at two to be
divisible by two in the algebraic integers. -/
theorem integral_two (hs : χ (-1) ≠ ψ (-1))
    (h : (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re) :
    IsIntegral ℤ ((tr (χ 2) - tr (ψ 2)) / 2) := by
  have hn := level_ne_one hs h
  have hm := level_ne_one hs.symm h.symm
  let L := N * M * 3 - 1
  have hp := Nat.mul_pos (NeZero.pos N) (NeZero.pos M)
  have hl : L + 1 = N * M * 3 := by unfold L; omega
  have hN : N ∣ L + 1 := hl.symm ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hM : M ∣ L + 1 := hl.symm ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have he : period χ tr (L + 1) = period ψ tr (L + 1) := by
    apply mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0)
    rw [trace_period χ hN, trace_period ψ hM, tr, tr, Complex.add_conj, Complex.add_conj, h]
  rw [period, period, block_succ, block_succ, (ZMod.natCast_eq_zero_iff _ _).mpr hN,
    (ZMod.natCast_eq_zero_iff _ _).mpr hM, χ.map_zero' hn, ψ.map_zero' hm] at he
  let x := fun j ↦ tr (row χ j)
  let y := fun j ↦ tr (row ψ j)
  have hz : block (x - y) (1 / 2) L = 0 := by
    simpa only [block, Pi.sub_apply, sub_mul, sum_sub_distrib, sub_eq_zero, x, y, row] using
      add_right_cancel he
  have hu : χ (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
  have hv : ψ (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
  have ha := (sq_eq_sq_iff_eq_or_eq_neg.mp (hu.trans hv.symm)).resolve_left hs
  have hr : block (x + y) 2 L = 0 := by
    apply reverse_zero (ne_zero (by decide : 0 < 2) hu) hz
    intro j hj
    rw [Pi.sub_apply, Pi.add_apply]
    dsimp only [x, y]
    rw [reflect χ hN j hj, reflect ψ hM j hj, ha]
    ring
  have hi := integral_prefix
    (fun i ↦ (tr_integral (row_digit χ i)).add (tr_integral (row_digit ψ i))) hr
    (by omega : 2 ≤ L)
  convert (hi.sub isIntegral_one).sub (tr_integral (Digit.mulChar ψ 2)) using 1
  norm_num [block, sum_range_succ, x, y, row]
  ring

end TDCSG.Continuation.RealThermal.Half.FullTrace

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.RepeatFibreModular
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.LinearCombination

/-!
# Signed primitive factors of a collision
-/

@[expose] public section

namespace TDCSG.Physics.RepeatFibre

open SingleRepeat

private structure Presentation (a b r s t : ℕ) (x y z : ℤ) : Prop where
  x_ne : x ≠ 0
  y_ne : y ≠ 0
  z_ne : z ≠ 0
  cop_xy : x.natAbs.Coprime y.natAbs
  cop_xz : x.natAbs.Coprime z.natAbs
  cop_yz : y.natAbs.Coprime z.natAbs
  sum : (r : ℤ) * x ^ 17 + (s : ℤ) * y ^ 17 = (t : ℤ) * z ^ 17
  norm : ((r : ℤ) * x ^ 17) ^ 2 + ((r : ℤ) * x ^ 17) * ((s : ℤ) * y ^ 17) +
    ((s : ℤ) * y ^ 17) ^ 2 = SingleRepeat.norm a b
  prod : product a b = r * s * t * (x.natAbs * y.natAbs * z.natAbs) ^ 17

private theorem Presentation.swap {a b r s t : ℕ} {x y z : ℤ}
    (h : Presentation a b r s t x y z) : Presentation a b s r t y x z :=
  ⟨h.y_ne, h.x_ne, h.z_ne, h.cop_xy.symm, h.cop_yz, h.cop_xz,
    by rw [add_comm, h.sum], by rw [← h.norm]; ring, by rw [h.prod]; ring⟩

private theorem Presentation.rotate {a b r s t : ℕ} {x y z : ℤ}
    (h : Presentation a b r s t x y z) : Presentation a b s t r y (-z) (-x) := by
  refine ⟨h.y_ne, neg_ne_zero.mpr h.z_ne, neg_ne_zero.mpr h.x_ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h.cop_yz
  · simpa using h.cop_xy.symm
  · simpa using h.cop_xz.symm
  · rw [(show Odd (17 : ℕ) by decide).neg_pow, (show Odd (17 : ℕ) by decide).neg_pow]
    linear_combination h.sum
  · rw [(show Odd (17 : ℕ) by decide).neg_pow, ← h.norm]
    rw [mul_neg, ← h.sum]
    ring
  · simp only [Int.natAbs_neg]
    rw [h.prod]
    ring

private theorem presentation {a b r s t x y z : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (hx : a = r * x ^ 17) (hy : b = s * y ^ 17)
    (hz : a + b = t * z ^ 17) : Presentation a b r s t x y z := by
  have hxc : x ∣ a := hx ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  have hyc : y ∣ b := hy ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  have hzc : z ∣ a + b := hz ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  have hx₀ : x ≠ 0 := ne_zero_of_dvd_ne_zero ha.ne' hxc
  have hy₀ : y ≠ 0 := ne_zero_of_dvd_ne_zero hb.ne' hyc
  have hz₀ : z ≠ 0 := ne_zero_of_dvd_ne_zero (by positivity) hzc
  have hxi : (a : ℤ) = (r : ℤ) * (x : ℤ) ^ 17 := by exact_mod_cast hx
  have hyi : (b : ℤ) = (s : ℤ) * (y : ℤ) ^ 17 := by exact_mod_cast hy
  have hzi : (a : ℤ) + b = (t : ℤ) * (z : ℤ) ^ 17 := by exact_mod_cast hz
  refine ⟨by simpa, by simpa, by simpa, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hc.of_dvd hxc hyc
  · simpa using (Nat.coprime_self_add_right.mpr hc).of_dvd hxc hzc
  · simpa using (Nat.coprime_add_self_right.mpr hc.symm).of_dvd hyc hzc
  · rw [← hxi, ← hyi, hzi]
  · simp [← hxi, ← hyi, SingleRepeat.norm]
  · simp only [Int.natAbs_natCast, product]
    calc
      a * b * (a + b) = a * b * (t * z ^ 17) := by rw [← hz]
      _ = _ := by rw [hx, hy, mul_pow, mul_pow]; ring

private theorem eq_of_mul_eq_of_dvd {d e f r s t : ℕ}
    (hne : r * s * t ≠ 0) (h : d * e * f = r * s * t)
    (hd : r ∣ d) (he : s ∣ e) (hf : t ∣ f) : d = r ∧ e = s ∧ f = t := by
  obtain ⟨x, rfl⟩ := hd
  obtain ⟨y, rfl⟩ := he
  obtain ⟨z, rfl⟩ := hf
  have hxyz : x * y * z = 1 := by
    apply mul_left_cancel₀ hne
    calc
      (r * s * t) * (x * y * z) = (r * x) * (s * y) * (t * z) := by ring
      _ = (r * s * t) * 1 := by simpa using h
  have hxy := Nat.eq_one_of_mul_eq_one_right hxyz
  simp [Nat.eq_one_of_mul_eq_one_right hxy, Nat.eq_one_of_mul_eq_one_left hxy,
    Nat.eq_one_of_mul_eq_one_left hxyz]

private theorem prime_two_location {d e f N : ℕ} (h : d * e * f = N) (h₂ : 2 ∣ N) :
    (2 ∣ d ∨ 2 ∣ e) ∨ 2 ∣ f := by
  rw [← h] at h₂
  have hp : Nat.Prime 2 := by decide
  exact (hp.dvd_mul.mp h₂).imp hp.dvd_mul.mp id

private theorem prime_three_location {d e f : ℕ} (h : d * e * f = 4374)
    (hde : d.Coprime e) (hdf : d.Coprime f) (hef : e.Coprime f) :
    (2187 ∣ d ∨ 2187 ∣ e) ∨ 2187 ∣ f := by
  have hp : IsPrimePow (2187 : ℕ) :=
    (isPrimePow_pow_iff (n := 3) (k := 7) (by decide)).mpr (show Nat.Prime 3 by decide).isPrimePow
  have hd : 2187 ∣ d * e * f := h ▸ (by decide : 2187 ∣ 4374)
  exact (((hdf.mul_left hef).isPrimePow_dvd_mul hp).mp hd).imp
    ((hde.isPrimePow_dvd_mul hp).mp) id

private theorem grouped_two {a b d e f : ℕ} {x y z : ℤ}
    (hprod : d * e * f = 2) (h : Presentation a b d e f x y z) :
    ∃ x y z : ℤ, Presentation a b 1 1 2 x y z := by
  rcases prime_two_location hprod (dvd_refl 2) with (hd | he) | hf
  · obtain ⟨rfl, rfl, rfl⟩ := eq_of_mul_eq_of_dvd
      (by decide : (2 : ℕ) * 1 * 1 ≠ 0) hprod hd (one_dvd _) (one_dvd _)
    exact ⟨_, _, _, h.rotate⟩
  · obtain ⟨rfl, rfl, rfl⟩ := eq_of_mul_eq_of_dvd
      (by decide : (1 : ℕ) * 2 * 1 ≠ 0) hprod (one_dvd _) he (one_dvd _)
    exact ⟨_, _, _, h.swap.rotate⟩
  · obtain ⟨rfl, rfl, rfl⟩ := eq_of_mul_eq_of_dvd
      (by decide : (1 : ℕ) * 1 * 2 ≠ 0) hprod (one_dvd _) (one_dvd _) hf
    exact ⟨_, _, _, h⟩

private theorem grouped_or_split {a b d e f : ℕ} {x y z : ℤ} (hprod : d * e * f = 4374)
    (hde : d.Coprime e) (hdf : d.Coprime f) (hef : e.Coprime f)
    (h : Presentation a b d e f x y z) :
    (∃ x y z : ℤ, Presentation a b 1 1 4374 x y z) ∨
    (∃ x y z : ℤ, Presentation a b 2 2187 1 x y z) := by
  have hpack {n : ℕ} (h₂ : 2 ∣ n) (h₃ : 2187 ∣ n) : 4374 ∣ n :=
    (show Nat.Coprime 2 2187 by decide).mul_dvd_of_dvd_of_dvd h₂ h₃
  rcases prime_two_location hprod (by decide) with (hd | he) | hf <;>
    rcases prime_three_location hprod hde hdf hef with (hd' | he') | hf'
  · obtain ⟨rfl, rfl, rfl⟩ := eq_of_mul_eq_of_dvd
      (by decide : (4374 : ℕ) * 1 * 1 ≠ 0) hprod (hpack hd hd') (one_dvd _) (one_dvd _)
    exact Or.inl ⟨_, _, _, h.rotate⟩
  · obtain ⟨rfl, rfl, rfl⟩ := eq_of_mul_eq_of_dvd
      (by decide : (2 : ℕ) * 2187 * 1 ≠ 0) hprod hd he' (one_dvd _)
    exact Or.inr ⟨_, _, _, h⟩
  · obtain ⟨rfl, rfl, rfl⟩ := eq_of_mul_eq_of_dvd
      (by decide : (2 : ℕ) * 1 * 2187 ≠ 0) hprod hd (one_dvd _) hf'
    exact Or.inr ⟨_, _, _, h.swap.rotate⟩
  · obtain ⟨rfl, rfl, rfl⟩ := eq_of_mul_eq_of_dvd
      (by decide : (2187 : ℕ) * 2 * 1 ≠ 0) hprod hd' he (one_dvd _)
    exact Or.inr ⟨_, _, _, h.swap⟩
  · obtain ⟨rfl, rfl, rfl⟩ := eq_of_mul_eq_of_dvd
      (by decide : (1 : ℕ) * 4374 * 1 ≠ 0) hprod (one_dvd _) (hpack he he') (one_dvd _)
    exact Or.inl ⟨_, _, _, h.swap.rotate⟩
  · obtain ⟨rfl, rfl, rfl⟩ := eq_of_mul_eq_of_dvd
      (by decide : (1 : ℕ) * 2 * 2187 ≠ 0) hprod (one_dvd _) he hf'
    exact Or.inr ⟨_, _, _, h.rotate⟩
  · obtain ⟨rfl, rfl, rfl⟩ := eq_of_mul_eq_of_dvd
      (by decide : (2187 : ℕ) * 1 * 2 ≠ 0) hprod hd' (one_dvd _) hf
    exact Or.inr ⟨_, _, _, h.rotate.rotate⟩
  · obtain ⟨rfl, rfl, rfl⟩ := eq_of_mul_eq_of_dvd
      (by decide : (1 : ℕ) * 2187 * 2 ≠ 0) hprod (one_dvd _) he' hf
    exact Or.inr ⟨_, _, _, h.rotate.swap⟩
  · obtain ⟨rfl, rfl, rfl⟩ := eq_of_mul_eq_of_dvd
      (by decide : (1 : ℕ) * 1 * 4374 ≠ 0) hprod (one_dvd _) (one_dvd _) (hpack hf hf')
    exact Or.inl ⟨_, _, _, h⟩

private theorem Presentation.solution {a b M C B : ℕ} {x y z : ℤ}
    (h : Presentation a b 1 1 M x y z) (hn : SingleRepeat.norm a b = C * B ^ 17)
    (hB : B ≠ 0) : Solution M C x y z B := by
  refine ⟨h.x_ne, h.y_ne, h.z_ne, hB, h.cop_xy, by simpa using h.sum, ?_⟩
  have hni : (SingleRepeat.norm a b : ℤ) = (C : ℤ) * (B : ℤ) ^ 17 := by exact_mod_cast hn
  simpa [← pow_mul] using (h.norm.trans hni)

/-- A positive primitive collision produces one of the two simultaneous
seventeenth-power systems, with the reference direction accounting for
the diagonal of the first system. -/
theorem systems_of_onLevel {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (h : OnLevel a b) :
    (a = 1 ∧ b = 1) ∨
      (∃ x y z : ℤ, ∃ B : ℕ, Solution 2 3 x y z B ∧ x ≠ y) ∨
      (∃ x y z : ℤ, ∃ B : ℕ, Solution 4374 1 x y z B) := by
  have hQ : SingleRepeat.norm a b ≠ 0 := by unfold SingleRepeat.norm; positivity
  rcases (onLevel_iff_normCases ha hb hab).mp h with ⟨A, B, hA, hB⟩ | ⟨A, B, hA, hB⟩
  · have hB₀ : B ≠ 0 := by rintro rfl; exact hQ (by simpa using hB)
    obtain ⟨d, e, f, x, y, z, hcoeff, _, _, _, hx, hy, hz⟩ :=
      split_product ha hb hab (R := 2) (L := A) (fun p => by
        rw [(show Nat.Prime 2 by decide).factorization, Finsupp.single_apply]
        split <;> decide) hA
    obtain ⟨x', y', z', hp⟩ := grouped_two hcoeff (presentation ha hb hab hx hy hz)
    have hs := hp.solution hB hB₀
    by_cases hxy : x' = y'
    · left
      have hxx : x'.natAbs = 1 := by
        simpa [← hxy, Nat.Coprime] using hp.cop_xy
      have hz'x : z' = x' := by
        apply (show Odd (17 : ℕ) by decide).pow_injective
        change z' ^ 17 = x' ^ 17
        have hsum : x' ^ 17 + x' ^ 17 = 2 * z' ^ 17 := by simpa [← hxy] using hp.sum
        omega
      have hprod := hp.prod
      norm_num [← hxy, hz'x, hxx] at hprod
      have ha' : a * (a + b) ≤ product a b := by
        simpa [product, mul_right_comm] using Nat.le_mul_of_pos_right (a * (a + b)) hb
      have hb' : b * (a + b) ≤ product a b := by
        simpa [product, mul_right_comm, mul_comm a b] using
          Nat.le_mul_of_pos_right (b * (a + b)) ha
      constructor <;> nlinarith
    · exact Or.inr (Or.inl ⟨_, _, _, _, hs, hxy⟩)
  · have hB₀ : B ≠ 0 := by rintro rfl; exact hQ (by simpa using hB)
    obtain ⟨d, e, f, x, y, z, hcoeff, hde, hdf, hef, hx, hy, hz⟩ :=
      split_product ha hb hab (R := 4374) (L := A) (fun p => by
        rw [show (4374 : ℕ) = 2 * 3 ^ 7 by decide,
          Nat.factorization_mul (by decide) (by decide), Nat.factorization_pow,
          (show Nat.Prime 2 by decide).factorization, (show Nat.Prime 3 by decide).factorization]
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
        split <;> split <;> decide) hA
    rcases grouped_or_split hcoeff hde hdf hef (presentation ha hb hab hx hy hz) with
      ⟨x', y', z', hp⟩ | ⟨x', y', z', hp⟩
    · exact Or.inr (Or.inr ⟨_, _, _, _, hp.solution (by simpa using hB) hB₀⟩)
    · have hni : (SingleRepeat.norm a b : ℤ) = (B : ℤ) ^ 17 := by exact_mod_cast hB
      exact (not_split_coefficients hp.cop_xy (by simpa using hp.sum) (hp.norm.trans hni)).elim

end TDCSG.Physics.RepeatFibre

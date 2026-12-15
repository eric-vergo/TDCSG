/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.RepeatFibreArithmetic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Local restrictions on the two seventeenth-power systems
-/

@[expose] public section

namespace TDCSG.Physics.RepeatFibre

/-- A primitive signed solution with the two coefficient powers on the
same factor of the primitive product. -/
def Solution (M C : ℕ) (x y z : ℤ) (B : ℕ) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ B ≠ 0 ∧ x.natAbs.Coprime y.natAbs ∧
  x ^ 17 + y ^ 17 = M * z ^ 17 ∧
  x ^ 34 + x ^ 17 * y ^ 17 + y ^ 34 = C * (B : ℤ) ^ 17

@[irreducible] private def powers (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.image (· ^ 17)

private theorem pow_mem (p : ℕ) [NeZero p] (x : ZMod p) : x ^ 17 ∈ powers p :=
  by unfold powers; exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩

set_option maxRecDepth 4096 in
private theorem powers_103 :
    powers 103 = ({0, 1, 56, 102, 46, 57, 47} : Finset (ZMod 103)) := by unfold powers; decide

private theorem cast_ne_zero_or (p : ℕ) (hp : p.Prime) {x y : ℤ}
    (h : x.natAbs.Coprime y.natAbs) : (x : ZMod p) ≠ 0 ∨ (y : ZMod p) ≠ 0 := by
  by_contra! hh
  apply (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, ?_, ?_⟩) h
  · exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh.1)
  · exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh.2)

private def splitAdmissible (S : Finset (ZMod 103)) (xy : ZMod 103 × ZMod 103) : Prop :=
  xy ≠ (0, 0) ∧ 2 * xy.1 + 2187 * xy.2 ∈ S ∧
    (2 * xy.1) ^ 2 + (2 * xy.1) * (2187 * xy.2) + (2187 * xy.2) ^ 2 ∈ S

private instance (S : Finset (ZMod 103)) (xy : ZMod 103 × ZMod 103) :
    Decidable (splitAdmissible S xy) := by unfold splitAdmissible; infer_instance

set_option maxRecDepth 4096 in
private theorem split_test_103 :
    ((powers 103).product (powers 103)).filter (splitAdmissible (powers 103)) = ∅ := by
  rw [powers_103]
  decide

set_option maxRecDepth 4096 in
/-- The factors carrying two and three cannot be different. The two
residues cannot both vanish in a primitive presentation. -/
theorem not_split_coefficients {x y z B : ℤ}
    (hcop : x.natAbs.Coprime y.natAbs)
    (hsum : 2 * x ^ 17 + 2187 * y ^ 17 = z ^ 17)
    (hnorm : (2 * x ^ 17) ^ 2 + (2 * x ^ 17) * (2187 * y ^ 17) + (2187 * y ^ 17) ^ 2 = B ^ 17) :
    False := by
  let : Fact (Nat.Prime 103) := ⟨by decide⟩
  let u : ZMod 103 := (x : ZMod 103) ^ 17
  let v : ZMod 103 := (y : ZMod 103) ^ 17
  have hor := cast_ne_zero_or 103 (by decide) hcop
  have huv : (u, v) ≠ (0, 0) := by
    intro h
    obtain ⟨hu, hv⟩ := Prod.mk.inj h
    exact hor.elim (fun h => h (eq_zero_of_pow_eq_zero hu)) (fun h => h (eq_zero_of_pow_eq_zero hv))
  have hsum' : 2 * u + 2187 * v = (z : ZMod 103) ^ 17 := by
    simpa [u, v, Int.cast_add, Int.cast_mul, Int.cast_pow] using
      congrArg (fun i : ℤ => (i : ZMod 103)) hsum
  have hnorm' : (2 * u) ^ 2 + (2 * u) * (2187 * v) + (2187 * v) ^ 2 =
      (B : ZMod 103) ^ 17 := by
    simpa [u, v, Int.cast_add, Int.cast_mul, Int.cast_pow] using
      congrArg (fun i : ℤ => (i : ZMod 103)) hnorm
  have hn₁ : 2 * u + 2187 * v ∈ powers 103 := hsum'.symm ▸ pow_mem 103 (z : ZMod 103)
  have hn₂ : (2 * u) ^ 2 + (2 * u) * (2187 * v) + (2187 * v) ^ 2 ∈ powers 103 :=
    hnorm'.symm ▸ pow_mem 103 (B : ZMod 103)
  have hprod : (u, v) ∈ (powers 103).product (powers 103) :=
    Finset.mem_product.mpr ⟨pow_mem 103 (x : ZMod 103), pow_mem 103 (y : ZMod 103)⟩
  have hadm : splitAdmissible (powers 103) (u, v) := ⟨huv, hn₁, hn₂⟩
  have hh : (u, v) ∈ ((powers 103).product (powers 103)).filter (splitAdmissible (powers 103)) := by
    rw [Finset.mem_filter]
    exact ⟨hprod, hadm⟩
  rw [split_test_103] at hh
  exact Finset.notMem_empty _ hh


private def admissible {p : ℕ} (S : Finset (ZMod p)) (M C r : ZMod p) : Prop :=
  r + 1 ∈ S.image (M * ·) ∧ r ^ 2 + r + 1 ∈ S.image (C * ·)

private instance {p : ℕ} (S : Finset (ZMod p)) (M C r : ZMod p) :
    Decidable (admissible S M C r) := by unfold admissible; infer_instance

private theorem normalized_mem {p : ℕ} [Fact p.Prime] {M C x y z B : ZMod p}
    (hy : y ≠ 0) (hsum : x ^ 17 + y ^ 17 = M * z ^ 17)
    (hnorm : x ^ 34 + x ^ 17 * y ^ 17 + y ^ 34 = C * B ^ 17) :
    (x / y) ^ 17 ∈ (powers p).filter (admissible (powers p) M C) := by
  rw [Finset.mem_filter]
  refine ⟨pow_mem p (x / y), ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨(z / y) ^ 17, pow_mem p _, ?_⟩
    rw [div_pow, div_pow]
    field_simp
    linear_combination -hsum
  · refine Finset.mem_image.mpr ⟨(B / y ^ 2) ^ 17, pow_mem p _, ?_⟩
    rw [div_pow, div_pow]
    have hxy (w : ZMod p) : w ^ 34 = (w ^ 17) ^ 2 := by rw [← pow_mul]
    rw [hxy x, hxy y] at hnorm
    rw [show (y ^ 2) ^ 17 = (y ^ 17) ^ 2 by rw [← pow_mul, ← pow_mul]]
    field_simp
    linear_combination -hnorm

private theorem ratio_of_check {p M C : ℕ} [Fact p.Prime] {x y z : ℤ} {B : ℕ}
    (h : Solution M C x y z B) {r : ZMod p} (hr : r ≠ 0)
    (hcheck : (powers p).filter (admissible (powers p) M C) = {r}) :
    (x : ZMod p) ^ 17 = r * (y : ZMod p) ^ 17 := by
  obtain ⟨_, _, _, _, hcop, hs, hn⟩ := h
  have hs' : (x : ZMod p) ^ 17 + (y : ZMod p) ^ 17 = (M : ZMod p) * (z : ZMod p) ^ 17 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using
      congrArg (fun i : ℤ => (i : ZMod p)) hs
  have hn' : (x : ZMod p) ^ 34 + (x : ZMod p) ^ 17 * (y : ZMod p) ^ 17 + (y : ZMod p) ^ 34 =
      (C : ZMod p) * (B : ZMod p) ^ 17 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using
      congrArg (fun i : ℤ => (i : ZMod p)) hn
  by_cases hy : (y : ZMod p) = 0
  · have hx := (cast_ne_zero_or p Fact.out hcop).resolve_right (not_not.mpr hy)
    have hswapSum : (y : ZMod p) ^ 17 + (x : ZMod p) ^ 17 =
        (M : ZMod p) * (z : ZMod p) ^ 17 := (add_comm _ _).trans hs'
    have hswapNorm : (y : ZMod p) ^ 34 + (y : ZMod p) ^ 17 * (x : ZMod p) ^ 17 +
        (x : ZMod p) ^ 34 = (C : ZMod p) * (B : ZMod p) ^ 17 := by
      rw [← hn']
      ring
    have hSwap := normalized_mem hx hswapSum hswapNorm
    rw [hcheck, Finset.mem_singleton, hy, zero_div, zero_pow (by decide)] at hSwap
    exact (hr hSwap.symm).elim
  · have hmem := normalized_mem hy hs' hn'
    rw [hcheck, Finset.mem_singleton, div_pow] at hmem
    exact (div_eq_iff (pow_ne_zero _ hy)).mp hmem

set_option maxRecDepth 8192 in
private theorem check_first_103 :
    (powers 103).filter (admissible (powers 103) 2 3) = {1} := by
  rw [powers_103]
  decide

set_option maxRecDepth 8192 in
private theorem check_second_103 :
    (powers 103).filter (admissible (powers 103) (↑(4374 : ℕ)) (↑(1 : ℕ))) = {-1} := by
  rw [powers_103]
  decide

/-- The first system forces the two pure powers to agree modulo 103. -/
theorem dvd_sub_powers_103 {x y z : ℤ} {B : ℕ} (h : Solution 2 3 x y z B) :
    (103 : ℤ) ∣ x ^ 17 - y ^ 17 := by
  let : Fact (Nat.Prime 103) := ⟨by decide⟩
  have he := ratio_of_check h (by decide) check_first_103
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simpa [Int.cast_sub, sub_eq_zero] using he

private theorem dvd_of_check_second {p : ℕ} [Fact p.Prime] {x y z : ℤ} {B : ℕ}
    (h : Solution 4374 1 x y z B) (hM : ((4374 : ℕ) : ZMod p) ≠ 0)
    (hcheck : (powers p).filter (admissible (powers p) (↑(4374 : ℕ)) (↑(1 : ℕ))) = {-1}) :
    (p : ℤ) ∣ z := by
  have hr : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have he := ratio_of_check h hr hcheck
  have hs : (x : ZMod p) ^ 17 + (y : ZMod p) ^ 17 = ((4374 : ℕ) : ZMod p) * (z : ZMod p) ^ 17 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using
      congrArg (fun i : ℤ => (i : ZMod p)) h.2.2.2.2.2.1
  rw [he, neg_mul, one_mul, neg_add_cancel] at hs
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hs.symm).resolve_left hM))

/-- The second system forces its weighted factor's base to be divisible by 103. -/
theorem dvd_z_103 {x y z : ℤ} {B : ℕ} (h : Solution 4374 1 x y z B) : (103 : ℤ) ∣ z := by
  let : Fact (Nat.Prime 103) := ⟨by decide⟩
  exact dvd_of_check_second h (by decide) check_second_103

end TDCSG.Physics.RepeatFibre

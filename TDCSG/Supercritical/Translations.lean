/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Monotonicity

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TDCSG.CriticalRadius.StrictOrbit

/-!
# Local translations for two different rotation orders

The words beginning with opposite orders of the two turns differ by a translation.
Appending a power of each generator rotates this difference by any power of the common
root of unity. Each block costs at most two units in the norm bound, independently of
the exponent.
-/

public section

open Complex Metric
open scoped Real

namespace TDCSG.Supercritical

private noncomputable def turn (n : ℕ) := exp (-(2 * π * I / n))

private theorem primitive_turn {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (turn n) n := by
  rw [turn, exp_neg]
  exact (Complex.isPrimitiveRoot_exp n hn).inv

private theorem nat_power_turn {n : ℕ} (hn : n ≠ 0) (a : ℤ) :
    ∃ i : ℕ, turn n ^ i = turn n ^ a := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨i, _, hi⟩ := (primitive_turn hn).eq_pow_of_pow_eq_one
    (ξ := turn n ^ a) (by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast, (primitive_turn hn).pow_eq_one, one_zpow])
  exact ⟨i, hi⟩

private theorem turn_lcm {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (k : ℕ) :
    ∃ i j : ℕ, turn (m.lcm n) ^ k = turn m ^ i * turn n ^ j := by
  obtain ⟨i, hi⟩ := nat_power_turn hm (m.gcdB n)
  obtain ⟨j, hj⟩ := nat_power_turn hn (m.gcdA n)
  refine ⟨i * k, j * k, ?_⟩
  rw [pow_mul, pow_mul, hi, hj, ← mul_pow]
  congr 1
  simp only [turn, ← exp_int_mul, ← exp_add]
  congr 1
  have hl := Nat.lcm_ne_zero hm hn
  have h : ((m : ℂ) * m.gcdA n + (n : ℂ) * m.gcdB n) * m.lcm n = (m : ℂ) * n := by
    have he := congrArg (Int.cast (R := ℂ)) (Nat.gcd_eq_gcd_ab m n)
    push_cast at he
    rw [← he]
    exact_mod_cast Nat.gcd_mul_lcm m n
  field_simp
  linear_combination h

/-- An affine map realized by disk turns with a given radial margin. -/
private structure LocalMap (m n : ℕ) (u t : ℂ) (d : ℝ) : Prop where
  unit : ‖u‖ = 1
  bound : ‖t‖ ≤ d
  reach : ∀ {x : ℂ} {r : ℝ}, ‖x‖ + d ≤ r → u * x + t ∈ orbit m n r r x

variable {m n : ℕ}

private theorem LocalMap.comp {u v s t : ℂ} {d e : ℝ}
    (g : LocalMap m n v s e) (f : LocalMap m n u t d) :
    LocalMap m n (v * u) (v * t + s) (d + e) := by
  refine ⟨by rw [norm_mul, g.unit, f.unit, one_mul], ?_, ?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, g.unit, one_mul]
    exact add_le_add f.bound g.bound
  intro x r hx
  have hb := norm_add_le (u * x) t
  rw [norm_mul, f.unit, one_mul] at hb
  have he := (norm_nonneg _).trans g.bound
  rw [← CriticalRadius.orbit_eq_of_mem (f.reach (x := x) (r := r) (by linarith)),
    mul_assoc, ← add_assoc]
  rw [← mul_add]
  exact g.reach (by linarith [f.bound])

private theorem LocalMap.difference {u s t : ℂ} {d : ℝ}
    (f : LocalMap m n u s d) (g : LocalMap m n u t d)
    {z : ℂ} {r : ℝ} (hz : ‖z‖ + 2 * d ≤ r) :
    z + (t - s) ∈ orbit m n r r z := by
  have hu : u ≠ 0 := norm_ne_zero_iff.mp (by rw [f.unit]; exact one_ne_zero)
  let x := (z - s) / u
  have hx : ‖x‖ + d ≤ r := by
    unfold x
    rw [norm_div, f.unit, div_one]
    linarith [norm_sub_le z s, f.bound]
  have he : u * x + s = z := by
    unfold x
    rw [mul_div_cancel₀ _ hu,
      sub_add_cancel]
  have hf := f.reach hx
  rw [he] at hf
  rw [CriticalRadius.orbit_eq_of_mem hf, ← he, show u * x + s + (t - s) = u * x + t by ring]
  exact g.reach hx

private theorem local_power {p : ℕ} {c : ℂ} (hc : ‖c‖ = 1)
    (hp : ∀ r, diskPerm p c r ∈ GG m n r r) (k : ℕ) :
    LocalMap m n (turn p ^ k) (c - turn p ^ k * c) 2 := by
  have hu : ‖turn p ^ k‖ = 1 := by rw [norm_pow, turn, norm_exp_rotationAngle, one_pow]
  refine ⟨hu, ?_, ?_⟩
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hu, hc]
    norm_num
  intro x r hx
  have hd : x ∈ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le x c]
  have h := apply_mem_orbit (pow_mem (hp r) k) (mem_orbit_self m n r r x)
  rw [Equiv.Perm.coe_pow, show ⇑(diskPerm p c r) = diskRotation p c r from rfl,
    iterate_diskRotation_of_mem hd, iterate_rotation] at h
  convert h using 1
  unfold turn
  ring

/-- Translations in both directions of every common-root multiple of the commutator
vector are available with a uniform radial margin. -/
theorem exists_local_translations_of_two_le (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ v : ℂ, v ≠ 0 ∧ ‖v‖ ≤ 8 ∧ ∀ (k : ℕ) {z : ℂ} {r : ℝ}, ‖z‖ + 20 ≤ r →
      z + exp (-(2 * π * I / Nat.lcm m n)) ^ k * v ∈ orbit m n r r z ∧
      z - exp (-(2 * π * I / Nat.lcm m n)) ^ k * v ∈ orbit m n r r z := by
  have hm₀ : m ≠ 0 := by omega
  have hn₀ : n ≠ 0 := by omega
  have A := local_power (p := m) (c := leftCenter) (by simp [leftCenter])
    (fun r ↦ permA_mem_GG m n r r)
  have B := local_power (p := n) (c := rightCenter) (by simp [rightCenter])
    (fun r ↦ permB_mem_GG m n r r)
  have f := (A 1).comp (B 1)
  have g := (B 1).comp (A 1)
  simp only [pow_one, leftCenter, rightCenter] at f g
  rw [mul_comm (turn n) (turn m)] at g
  refine ⟨2 * (1 - turn m) * (1 - turn n), ?_, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero two_ne_zero
      (sub_ne_zero.mpr ((primitive_turn hm₀).ne_one (by omega)).symm))
      (sub_ne_zero.mpr ((primitive_turn hn₀).ne_one (by omega)).symm)
  · have hb (l : ℕ) : ‖1 - turn l‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, turn, norm_exp_rotationAngle]
      norm_num
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    calc
      _ ≤ (2 : ℝ) * 2 * 2 := by gcongr <;> apply hb
      _ = 8 := by norm_num
  intro k z r hz
  obtain ⟨i, j, hij⟩ := turn_lcm hm₀ hn₀ k
  have H := (A i).comp (B j)
  have F := H.comp f
  have G := H.comp g
  have hr : ‖z‖ + 2 * (2 + 2 + (2 + 2)) ≤ r := by linarith
  unfold turn at hij
  rw [hij]
  constructor
  · convert F.difference G hr using 1
    unfold turn
    ring
  · convert G.difference F hr using 1
    unfold turn
    ring

/-- Translations in both directions of every common-root multiple of the commutator
vector are available with a uniform radial margin. -/
theorem exists_local_translations (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ∃ v : ℂ, v ≠ 0 ∧ ‖v‖ ≤ 8 ∧ ∀ (k : ℕ) {z : ℂ} {r : ℝ}, ‖z‖ + 20 ≤ r →
      z + exp (-(2 * π * I / Nat.lcm m n)) ^ k * v ∈ orbit m n r r z ∧
      z - exp (-(2 * π * I / Nat.lcm m n)) ^ k * v ∈ orbit m n r r z :=
  exists_local_translations_of_two_le (by omega) (by omega)

end TDCSG.Supercritical

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.FoldedWalk
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Exact displacement test for switch substitutions

At order a power of a prime `p`, evaluation at one modulo `p` detects which
pairs of disks can be joined by a prescribed cyclotomic displacement.
The test uses no radius. A block obtained in the reverse direction still
needs all its intermediate disk tests checked at the intended radius.
-/

@[expose] public section

open Polynomial
open scoped Real

namespace TDCSG.CriticalRadius.SwitchSubstitution

open FoldedWalk

/-- Index of a disk, with the left disk indexed by zero. -/
def side (b : Bool) : ℤ := b.toNat

/-- A finite block of switch increments divided by the center separation.
Each step may also keep the disk label unchanged, in which case it is zero. -/
inductive Block (n : ℕ) : Bool → Bool → ℂ → Prop
  | step (x y : Bool) (j : ℕ) :
      Block n x y (((side y - side x : ℤ) : ℂ) * zeta n ^ j)
  | append {x y u : Bool} {z w : ℂ} : Block n x y z → Block n y u w → Block n x u (z + w)

variable {n p k : ℕ} {s t u v : Bool} {z : ℂ}

/-- Recover the disk index in the switch-walk normalization. -/
noncomputable def disk (x : ℂ) : Bool := by
  classical
  exact decide (x = rightCenter)

private theorem center_index {x : ℂ} (hx : x ∈ ({leftCenter, rightCenter} : Set ℂ)) :
    x = 2 * (side (disk x) : ℂ) - 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with h | h <;>
    rw [h] <;> norm_num [disk, side, leftCenter, rightCenter]

/-- Any prefix satisfying the two disk-label and switch equations from
`infinite_GG_iff_exists_infinite_switch_walk` gives a block, at any radius. -/
theorem Block.of_walk {a c : ℕ → ℂ} {m : ℕ}
    (hc : ∀ i ≤ m, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hs : ∀ i < m, ∃ j : ℕ,
      Complex.exp (-(2 * π * Complex.I / n)) ^ j * (a (i + 1) - a i) = c (i + 1) - c i) :
    Block n (disk (c 0)) (disk (c m)) ((a m - a 0) / 2) := by
  induction m with
  | zero => simpa using Block.step (n := n) (disk (c 0)) (disk (c 0)) 0
  | succ m ih =>
    obtain ⟨j, hj⟩ := hs m (by omega)
    have hd := congrArg (fun w ↦ zeta n ^ j * w) hj
    change zeta n ^ j * (Letter.factor n .a ^ j * _) = _ at hd
    rw [← mul_assoc, mul_comm (zeta n ^ j), factor_pow_mul_zeta_pow, one_mul,
      center_index (hc _ le_rfl), center_index (hc m (by omega))] at hd
    have h := (ih (fun i hi ↦ hc i (by omega)) (fun i hi ↦ hs i (by omega))).append
      (Block.step _ (disk (c (m + 1))) j)
    convert h using 1
    push_cast
    linear_combination (1 / 2 : ℂ) * hd

/-- Integer lift of a block with the exact signed label change as coefficient sum. -/
theorem Block.lift (h : Block n s t z) :
    ∃ P : ℤ[X], aeval (zeta n) P = z ∧ P.eval 1 = side t - side s := by
  induction h with
  | step x y j =>
    exact ⟨C (side y - side x) * X ^ j, by simp, by simp⟩
  | append _ _ h₁ h₂ =>
    obtain ⟨P, hp, hp'⟩ := h₁
    obtain ⟨Q, hq, hq'⟩ := h₂
    exact ⟨P + Q, by rw [map_add, hp, hq], by rw [eval_add, hp', hq']; abel⟩

private theorem pair (n j l : ℕ) (s : Bool) : Block n s s (zeta n ^ j - zeta n ^ l) := by
  cases s
  · convert (Block.step (n := n) false true j).append (Block.step true false l) using 1
    norm_num [side]
    ring
  · convert (Block.step (n := n) true false l).append (Block.step false true j) using 1
    norm_num [side]
    ring

private theorem balanced (n : ℕ) (s : Bool) (P : ℤ[X]) :
    Block n s s (aeval (zeta n) P - ((P.eval 1 : ℤ) : ℂ)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    convert hp.append hq using 1
    rw [map_add, eval_add, Int.cast_add]
    ring
  | monomial j a =>
    simp only [aeval_monomial, algebraMap_int_eq, eq_intCast, eval_monomial, one_pow, mul_one]
    induction a using Int.induction_on with
    | zero => simpa using Block.step (n := n) s s 0
    | succ i ih =>
      convert ih.append (pair n j 0 s) using 1
      push_cast
      ring
    | pred i ih =>
      convert ih.append (pair n 0 j s) using 1
      push_cast
      ring

variable [Fact p.Prime]

private theorem cyclotomic_data (p k : ℕ) [Fact p.Prime] :
    let n := p ^ (k + 1)
    cyclotomic n ℤ = minpoly ℤ (zeta n) ∧ (cyclotomic n ℤ).eval 1 = p := by
  have hp : p.Prime := Fact.out
  exact ⟨cyclotomic_eq_minpoly (Complex.isPrimitiveRoot_exp _ (pow_ne_zero _ hp.ne_zero))
    (pow_pos hp.pos _), eval_one_cyclotomic_prime_pow k⟩

/-- Exact endpoint test in the full displacement module at every prime power. -/
theorem block_iff (P : ℤ[X]) :
    Block (p ^ (k + 1)) s t (aeval (zeta (p ^ (k + 1))) P) ↔
      ((P.eval 1 : ℤ) : ZMod p) = ((side t - side s : ℤ) : ZMod p) := by
  let n := p ^ (k + 1)
  let Φ := cyclotomic n ℤ
  obtain ⟨hmin, hone⟩ := cyclotomic_data p k
  have hcast : ((P.eval 1 : ℤ) : ZMod p) = ((side t - side s : ℤ) : ZMod p) ↔
      (p : ℤ) ∣ P.eval 1 - (side t - side s) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub (P.eval 1), sub_eq_zero]
  rw [hcast]
  constructor
  · intro h
    obtain ⟨Q, hq, hq'⟩ := h.lift
    have hp : p.Prime := Fact.out
    have hr : IsPrimitiveRoot (zeta n) n :=
      Complex.isPrimitiveRoot_exp _ (pow_ne_zero _ hp.ne_zero)
    have hd : Φ ∣ P - Q := by
      rw [show Φ = minpoly ℤ (zeta n) from hmin]
      exact minpoly.isIntegrallyClosed_dvd (hr.isIntegral (pow_pos hp.pos _))
        (by rw [map_sub, hq, sub_self])
    have he : Φ.eval 1 ∣ (P - Q).eval 1 := _root_.map_dvd (evalRingHom (1 : ℤ)) hd
    rwa [show Φ.eval 1 = p from hone, eval_sub, hq'] at he
  · rintro ⟨b, hb⟩
    let Q := P - Φ * C b
    have hv : aeval (zeta n) Q = aeval (zeta n) P := by
      rw [show Q = _ from rfl, map_sub, map_mul, show Φ = _ from hmin,
        minpoly.aeval, zero_mul, sub_zero]
    have hq : Q.eval 1 = side t - side s := by
      rw [show Q = _ from rfl, eval_sub, eval_mul, eval_C, show Φ.eval 1 = p from hone]
      omega
    have h := (balanced n s Q).append (Block.step s t 0)
    rwa [hv, hq, pow_zero, mul_one, sub_add_cancel] at h

/-- Complete test for an integral scalar replacement. For a same-disk
source and target the test always succeeds, with no restriction on the scalar. -/
theorem Block.replace_iff (h : Block (p ^ (k + 1)) s t z) (P : ℤ[X]) :
    Block (p ^ (k + 1)) u v (aeval (zeta (p ^ (k + 1))) P * z) ↔
      ((P.eval 1 : ℤ) : ZMod p) * ((side t - side s : ℤ) : ZMod p) =
        ((side v - side u : ℤ) : ZMod p) := by
  obtain ⟨Q, rfl, hq⟩ := h.lift
  rw [← map_mul, block_iff, eval_mul, hq, Int.cast_mul]

/-- A nonzero residue compatible with one disk-changing block must be a sign. -/
theorem Block.sign_of_replace (h : Block (p ^ (k + 1)) s t z) (hst : s ≠ t)
    {P : ℤ[X]} (hne : ((P.eval 1 : ℤ) : ZMod p) ≠ 0)
    (hr : Block (p ^ (k + 1)) u v (aeval (zeta (p ^ (k + 1))) P * z)) :
    ((P.eval 1 : ℤ) : ZMod p) = 1 ∨ ((P.eval 1 : ℤ) : ZMod p) = -1 := by
  have he := (h.replace_iff P).mp hr
  cases s <;> cases t <;> cases u <;> cases v <;> simp_all [side, neg_eq_iff_eq_neg]

end TDCSG.CriticalRadius.SwitchSubstitution

end

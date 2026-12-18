/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.MixedHeightBasic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Integer enclosures of cyclotomic directions

The residual of a proposed root gives a bound on its distance to *some*
root, by factoring `X ^ n - 1`. All the powers for a given order use that
same root. Primitivity and the argument of this root play no role.
-/

@[expose] public section

namespace TDCSG.Supercritical.Height.Mixed.Boxes

open Polynomial TDCSG.CriticalRadius

/-- A Gaussian integer used with an explicit denominator. -/
structure Gauss where
  x : ℤ
  y : ℤ
deriving Repr, Inhabited

namespace Gauss

def mul (p q : Gauss) : Gauss := ⟨p.x * q.x - p.y * q.y, p.x * q.y + p.y * q.x⟩
def sub (p q : Gauss) : Gauss := ⟨p.x - q.x, p.y - q.y⟩
def pow (p : Gauss) : ℕ → Gauss
  | 0 => ⟨1, 0⟩
  | n + 1 => (p.pow n).mul p

noncomputable def val (p : Gauss) (d : ℤ) : ℂ := ⟨p.x / (d : ℝ), p.y / (d : ℝ)⟩

theorem val_mul (p q : Gauss) (d e : ℤ) :
    (p.mul q).val (d * e) = p.val d * q.val e := by
  apply Complex.ext <;> simp [mul, val, div_eq_mul_inv] <;> ring

theorem val_sub (p q : Gauss) (d : ℤ) :
    (p.sub q).val d = p.val d - q.val d := by
  apply Complex.ext <;> simp [sub, val, sub_div]

theorem val_pow (p : Gauss) (d : ℤ) (n : ℕ) : (p.pow n).val (d ^ n) = p.val d ^ n := by
  induction n with
  | zero => apply Complex.ext <;> simp [pow, val]
  | succ n ih => rw [pow, pow_succ, val_mul, ih, pow_succ]

def normSq (p : Gauss) : ℤ := p.x * p.x + p.y * p.y

theorem sq_norm_val (p : Gauss) (d : ℤ) :
    ‖p.val d‖ ^ 2 = p.normSq / (d : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [normSq, val, Int.cast_add, Int.cast_mul, div_eq_mul_inv]
  ring

end Gauss

/-- Denominator for proposing a root. -/
def D : ℤ := 10 ^ 150

/-- Denominator after truncating powers. -/
def S : ℤ := 100000000

/-- Residual test of the input Gaussian rational, in squared norm. -/
def rootTest (p : Gauss) (n : ℕ) : Bool :=
  decide (((p.pow n).sub ⟨D ^ n, 0⟩).normSq * 10000000 ^ (2 * n) < D ^ (2 * n))

/-- Truncate both coordinates of a power to the common working precision. -/
def turn (p : Gauss) (n j : ℕ) : Gauss :=
  let i := j % n
  let q := p.pow i
  ⟨q.x * S / D ^ i, q.y * S / D ^ i⟩

/-- One root serves the entire table of powers. -/
def Represents (p : Gauss) (n : ℕ) (w : ℂ) : Prop :=
  w ^ n = 1 ∧ ‖w‖ = 1 ∧ ∀ j : ℕ, ‖(turn p n j).val S - w ^ j‖ ≤ 0.000004

private theorem D_pos : 0 < D := by unfold D; positivity

private theorem near_root {n : ℕ} (hn : 0 < n) (p : Gauss) (h : rootTest p n) :
    ∃ w : ℂ, w ^ n = 1 ∧ ‖p.val D - w‖ ≤ 0.0000001 := by
  let : NeZero n := ⟨hn.ne'⟩
  have hr := isPrimitiveRoot_factor hn.ne'
  have ht : ‖p.val D ^ n - 1‖ < (0.0000001 : ℝ) ^ n := by
    let q := (p.pow n).sub ⟨D ^ n, 0⟩
    have hD : (0 : ℝ) < D := by exact_mod_cast D_pos
    have h₁ : (Gauss.mk (D ^ n) 0).val (D ^ n) = 1 := by
      apply Complex.ext <;> simp [Gauss.val, hD.ne']
    apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← Gauss.val_pow, ← h₁, ← Gauss.val_sub, Gauss.sq_norm_val, Int.cast_pow,
      show (0.0000001 : ℝ) = 1 / 10000000 by norm_num,
      div_pow, one_pow, div_pow, one_pow, div_lt_div_iff₀ (by positivity) (by positivity),
      ← pow_mul, ← pow_mul, mul_comm n 2, one_mul]
    have ht : q.normSq * (10000000 : ℤ) ^ (2 * n) < D ^ (2 * n) := of_decide_eq_true h
    exact_mod_cast ht
  have he := congrArg (Polynomial.eval (p.val D)) (X_pow_sub_one_eq_prod hn hr)
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] at he
  rw [he, norm_prod] at ht
  by_contra! hbad
  apply ht.not_ge
  calc
    _ = ∏ _w ∈ nthRootsFinset n (1 : ℂ), (0.0000001 : ℝ) := by
      rw [Finset.prod_const, hr.card_nthRootsFinset]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num)
      (fun w hw ↦ (hbad w ((mem_nthRootsFinset hn 1).mp hw)).le)

private theorem floor_dist (x d : ℤ) (hd : 0 < d) :
    |((x * S / d : ℤ) : ℝ) / S - (x : ℝ) / d| ≤ 0.00000001 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hl : ((x * S / d : ℤ) : ℝ) * d ≤ (x : ℝ) * S := by
    exact_mod_cast Int.ediv_mul_le (x * S) hd.ne'
  have hu : (x : ℝ) * S < (((x * S / d : ℤ) : ℝ) + 1) * d := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self (x * S) hd
  norm_num [S] at hl hu ⊢
  rw [abs_le]
  constructor <;> field_simp <;> linarith

private theorem power_dist {z w : ℂ} (hw : ‖w‖ = 1) (hz : ‖z - w‖ ≤ 0.0000001)
    (j : ℕ) (hj : j ≤ 19) : ‖z ^ j - w ^ j‖ ≤ j * 0.0000002 := by
  induction j with
  | zero => simp
  | succ j ih =>
    specialize ih (by omega)
    have hj' : (j : ℝ) ≤ 19 := by exact_mod_cast Nat.le_of_succ_le hj
    have hz' : ‖z ^ j‖ ≤ 2 := by
      have ht := norm_sub_norm_le (z ^ j) (w ^ j)
      rw [norm_pow w, hw, one_pow] at ht
      linarith
    rw [pow_succ, pow_succ, show z ^ j * z - w ^ j * w =
      z ^ j * (z - w) + (z ^ j - w ^ j) * w by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hw, Nat.cast_succ]
    linarith [mul_le_mul hz' hz (norm_nonneg _) (by norm_num)]

theorem represents_of_test {n : ℕ} (hn : 0 < n) (hₙ : n ≤ 19)
    (p : Gauss) (h : rootTest p n) : ∃ w : ℂ, Represents p n w := by
  obtain ⟨w, hw, hd⟩ := near_root hn p h
  have hw' := Complex.norm_eq_one_of_pow_eq_one hw hn.ne'
  refine ⟨w, hw, hw', fun j ↦ ?_⟩
  let i := j % n
  have hi : i ≤ 19 := (Nat.mod_lt j hn).le.trans hₙ
  have he : w ^ j = w ^ i := by
    conv => lhs; rw [← Nat.mod_add_div j n, pow_add, pow_mul, hw, one_pow, mul_one]
  rw [he]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (p.val D ^ i) _).trans ?_
  have ht : ‖(turn p n j).val S - p.val D ^ i‖ ≤ 0.00000002 := by
    rw [← Gauss.val_pow]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    exact (add_le_add (floor_dist (p.pow i).x _ (pow_pos D_pos i))
      (floor_dist (p.pow i).y _ (pow_pos D_pos i))).trans (by norm_num)
  have hi' : (i : ℝ) ≤ 19 := by exact_mod_cast hi
  linarith [power_dist hw' hd i hi]

end TDCSG.Supercritical.Height.Mixed.Boxes

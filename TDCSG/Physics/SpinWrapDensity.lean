/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SpinWrapMatching
public import TDCSG.Supercritical.Existence
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Trivial-lift translations at admissible mixed orders

Conjugation by a Bézout word rotates any translation through the common angle.
Short chords of signed powers shrink a nonzero commutator arbitrarily.
-/

@[expose] public noncomputable section

open Metric Set Filter Topology Equiv
open TDCSG.Family TDCSG.Physics.SpinMask TDCSG.Walls.MixedSpelling TDCSG.Supercritical

namespace TDCSG.Physics.SpinWrap

variable {m n : ℕ} {r t : ℝ} {x y d a : ℂ} {s : Word}

open Complex
open scoped Real

/-- Every allowed left order has a nontrivial slope. -/
theorem root_ne_one (hm : 3 ≤ m) : root m ≠ 1 := by
  rw [root, exp_neg]
  exact (isPrimitiveRoot_exp m (by omega)).inv.ne_one (by omega)

private theorem common (hm : 3 ≤ m) (hn : 3 ≤ n) (hd : d ∈ translations m n) :
    root (m.lcm n) * d ∈ translations m n := by
  have he : root (m.lcm n) = slope m n (rep (m.gcdB n) (m.gcdA n)) := by
    simp only [slope, rep, character, turns, ite_true, Bool.false_eq_true, ite_false,
      zero_add, Bool.true_eq_false, add_zero, mul_pow]
    have hs (l : ℕ) (i : ℤ) : (halfPhase l ^ i) ^ 2 = root l ^ i := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, halfPhase_sq]
    rw [hs, hs]
    simp only [root, ← exp_int_mul, ← exp_add]
    congr 1
    have hl := Nat.lcm_ne_zero (show m ≠ 0 by omega) (show n ≠ 0 by omega)
    have h : ((m : ℂ) * m.gcdA n + (n : ℂ) * m.gcdB n) * m.lcm n = (m : ℂ) * n := by
      have he := congrArg (Int.cast (R := ℂ)) (Nat.gcd_eq_gcd_ab m n)
      push_cast at he
      rw [← he]
      exact_mod_cast Nat.gcd_mul_lcm m n
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
    linear_combination h
  rw [he]
  exact slope_mem hd _

private theorem rotated (h : Admissible m n) (hd : d ∈ translations m n) (j : ℕ) :
    root (m.lcm n) ^ j * d ∈ translations m n := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    exact common h.left_le h.right_le ih

private theorem small (h : Admissible m n) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ translations m n, w ≠ 0 ∧ ‖w‖ < ε := by
  obtain ⟨⟨j, hj⟩, hpos, hlt⟩ := contraction_spec h.lcm
  let v := chord m n 1 1
  have hv : v ≠ 0 := by
    simp [v, chord, sub_ne_zero.mpr (root_ne_one h.left_le).symm,
      sub_ne_zero.mpr (root_ne_one h.right_le).symm]
  have hpow (l : ℕ) : (1 - contraction (m.lcm n)) ^ l * v ∈ translations m n := by
    induction l with
    | zero =>
      obtain ⟨w, _, hw, hp⟩ := move_chord m n 1 1
      rw [pow_zero, one_mul]
      exact ⟨w, by simp [hw, character], hp⟩
    | succ l ih =>
      rw [pow_succ', mul_assoc, sub_mul, one_mul]
      apply (translations m n).sub_mem ih
      rcases hj with hj | hj
      · nth_rw 1 [hj]; exact rotated h ih j
      · nth_rw 1 [hj]; rw [neg_mul]; exact (translations m n).neg_mem (rotated h ih j)
  have hvp := norm_pos_iff.mpr hv
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one (div_pos hε hvp) hlt
  refine ⟨_, hpow l, mul_ne_zero (pow_ne_zero _ (norm_pos_iff.mp hpos)) hv, ?_⟩
  rw [norm_mul, norm_pow]
  exact (lt_div_iff₀ hvp).mp hl

/-- The trivial-lift shifts are dense for every admissible pair. -/
theorem dense_translations (h : Admissible m n) : Dense (translations m n : Set ℂ) := by
  intro y
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨w, hw, hn, hs⟩ := small h (half_pos hε)
  have hw' := norm_pos_iff.mpr hn
  have hL : 3 ≤ m.lcm n := by rcases h.lcm with e | e <;> omega
  obtain ⟨N, hN⟩ := exists_nat_gt (‖y‖ ^ 2 / ‖w‖ ^ 2)
  replace hN := (div_lt_iff₀ (by positivity : 0 < ‖w‖ ^ 2)).mp hN
  suffices ∀ x ∈ translations m n, ‖y - x‖ ^ 2 < N * ‖w‖ ^ 2 →
      ∃ z ∈ translations m n, dist y z < ε from
    this 0 (translations m n).zero_mem (by simpa using hN)
  clear hN
  induction N with
  | zero => intro x _ he; norm_num at he; exact absurd he (sq_nonneg _).not_gt
  | succ N ih =>
    intro x hx he
    by_cases hl : ‖y - x‖ < 2 * ‖w‖
    · exact ⟨x, hx, by rw [dist_eq_norm]; linarith⟩
    obtain ⟨k, hk⟩ := exists_nearest_power hL (y - x) w
    apply ih _ ((translations m n).add_mem hx (rotated h hw k))
    rw [← sub_sub]
    push_cast at he
    unfold root
    nlinarith [mul_le_mul_of_nonneg_right (le_of_not_gt hl) hw'.le]

/-- Restriction to any finite injective list in one correction class realizes every
permutation, with no spin phase in the moving frame. -/
theorem permutations (h : Admissible m n) {q : ℝ} (hp : Patch m n r t q s a)
    (hq : 0 < q) {ι : Type*} [Finite ι] {X : ι → ℂ} (hX : Function.Injective X)
    (hQ : ∀ i, X i ∈ ball 0 q) (hc : ∀ i j, parameter m (X i) (X j) ∈ translations m n)
    (σ : Perm ι) : ∃ w : Word, ∀ i v, (eval m n r w).2 (frame (X i) v) =
      frame (X (σ i)) v := by
  obtain ⟨w, hw, _⟩ := finite_matching h.left_le h.right_le (root_ne_one h.left_le)
    (dense_translations h) hp hq (finite_univ (α := ι)) hX (hX.comp σ.injective) finite_empty
    (empty_subset _) (fun i _ ↦ ⟨⟨hQ i, notMem_empty _⟩, ⟨hQ _, notMem_empty _⟩, hc i _⟩)
  exact ⟨w, fun i ↦ hw i (mem_univ _)⟩

end TDCSG.Physics.SpinWrap

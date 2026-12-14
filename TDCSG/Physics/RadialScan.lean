/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.RadialScanBasic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-!
# Reconstruction from two marked sites

For a profile on the finite winding bins of the saturated tangent subsystem,
the first `n + 1` even return counts anchored to the first bin determine
every weight. The proof uses the tridiagonal scaled inverse of `A ^ 2 + 1`.
-/

@[expose] public section

open scoped Matrix
open Matrix

namespace TDCSG.Physics.RadialScan

variable {R : Type*} {n : ℕ}

private lemma edge_apply (R : Type*) [Semiring R] (i k : Fin (n + 1)) :
    edge R n i k = if k < i.rev then 2 else if k = i.rev then 1 else 0 := by
  have hlt : i.val + k.val < n ↔ k < i.rev := by
    simp only [Fin.val_rev, Fin.lt_def]
    have := i.isLt
    omega
  have heq : i.val + k.val = n ↔ k = i.rev := by
    simp only [Fin.val_rev, Fin.ext_iff]
    have := i.isLt
    omega
  simp only [edge, hlt, heq]

/-- The shifted two-half-step return operator. -/
def shiftSquare (R : Type*) [Semiring R] (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R := edge R n ^ 2 + 1

/-- The shifted square counts common neighbors and has a reversed minimum kernel. -/
theorem edge_sq_add_one_apply [CommRing R] (i j : Fin (n + 1)) :
    shiftSquare R n i j = 4 * (↑n - ↑(max i.val j.val) : R) + 2 := by
  suffices h : ∀ i j : Fin (n + 1), i ≤ j →
      shiftSquare R n i j = 4 * (↑n - ↑j.val : R) + 2 by
    rcases le_total i j with hij | hji
    · rw [max_eq_right (show i.val ≤ j.val from hij), h i j hij]
    · have hs : (shiftSquare R n)ᵀ = shiftSquare R n := by
        simp [shiftSquare, transpose_add, transpose_pow, edge_transpose]
      rw [max_eq_left (show j.val ≤ i.val from hji), ← h j i hji]
      exact congrFun (congrFun hs.symm i) j
  intro i j hij
  have hrev : j.rev ≤ i.rev := by simpa using hij
  have hr : ∀ k : Fin (n + 1), edge R n i k * edge R n k j =
      (if k < j.rev then 4 else 0) + (if k = j.rev then if i = j then 1 else 2 else 0) := by
    intro k
    rw [show edge R n k j = edge R n j k by simp [edge, Nat.add_comm],
      edge_apply R i k, edge_apply R j k]
    rcases lt_trichotomy k j.rev with hk | rfl | hk
    · have hki := hk.trans_le hrev
      have hfour : (2 : R) * 2 = 4 := by ring
      simp [hk, hki, hk.ne, hfour]
    · by_cases h : i = j
      · subst i
        simp
      · have hh : j.rev < i.rev := lt_of_le_of_ne hrev (by simpa [eq_comm] using h)
        simp [h, hh]
    · simp [hk.not_gt, hk.ne']
  have hsum : (∑ k : Fin (n + 1), if k < j.rev then (4 : R) else 0) = ↑j.rev.val * 4 := by
    rw [← Finset.sum_filter]
    simp [show Finset.univ.filter (· < j.rev) = Finset.Iio j.rev by ext k; simp]
  have hval : (j.rev.val : R) = (n : R) - j.val := by
    have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
    have he : j.rev.val = n - j.val := by simp [Fin.val_rev]
    rw [he, Nat.cast_sub hj]
  rw [shiftSquare, pow_two, Matrix.add_apply, Matrix.mul_apply]
  simp only [hr, Finset.sum_add_distrib, hsum, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Matrix.one_apply, hval]
  split <;> ring

/-- Reversing the columns gives a unit upper triangular matrix. -/
theorem isUnit_edge [CommRing R] : IsUnit (edge R n) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have htri : (Matrix.of fun i j : Fin (n + 1) ↦ edge R n i j.rev).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    simp [edge_apply_rev, hij.not_gt, hij.ne']
  have hdet : (edge R n).det * (↑(↑(Equiv.Perm.sign (@Fin.revPerm (n + 1))) : ℤ) : R) = 1 := by
    rw [mul_comm, ← det_permute']
    change (Matrix.of fun i j : Fin (n + 1) ↦ edge R n i j.rev).det = 1
    rw [det_of_isUpperTriangular htri]
    simp [edge_apply_rev]
  exact IsUnit.of_mul_eq_one _ hdet

/-- The superdiagonal shift. -/
def upperShift (R : Type*) [Semiring R] (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i j ↦ if i.val + 1 = j.val then 1 else 0

private lemma mul_shift_apply [Semiring R] (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i j : Fin (n + 1)) :
    (M * upperShift R n) i j =
      if h : 0 < j.val then M i ⟨j.val - 1, by omega⟩ else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : 0 < j.val
  · let k : Fin (n + 1) := ⟨j.val - 1, by omega⟩
    have hiff (l : Fin (n + 1)) : l.val + 1 = j.val ↔ l = k := by
      simp only [Fin.ext_iff, k]
      omega
    simp [upperShift, hiff, h, k, mul_ite]
  · have hne (l : Fin (n + 1)) : l.val + 1 ≠ j.val := by omega
    simp [upperShift, hne, h]

private lemma mul_shift_transpose_apply [Semiring R]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin (n + 1)) :
    (M * (upperShift R n)ᵀ) i j =
      if h : j.val < n then M i ⟨j.val + 1, by omega⟩ else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : j.val < n
  · let k : Fin (n + 1) := ⟨j.val + 1, by omega⟩
    have hiff (l : Fin (n + 1)) : j.val + 1 = l.val ↔ l = k := by
      simp only [Fin.ext_iff, k, eq_comm]
    simp [upperShift, hiff, h, k, mul_ite]
  · have hne (l : Fin (n + 1)) : j.val + 1 ≠ l.val := by have := l.isLt; omega
    simp [upperShift, hne, h]

/-- The integer tridiagonal matrix that multiplies the shifted square to four times
the identity. The two different endpoint adjustments also cover a single bin. -/
def scaledInverse (R : Type*) [Ring R] (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  diagonal (fun i ↦ (2 : R) - (if i.val = 0 then 1 else 0) +
    (if i.val = n then 1 else 0)) - upperShift R n - (upperShift R n)ᵀ

theorem shiftSquare_mul_scaledInverse [CommRing R] :
    shiftSquare R n * scaledInverse R n = (4 : R) • 1 := by
  ext i j
  simp only [scaledInverse, Matrix.mul_sub, Matrix.sub_apply, Matrix.mul_diagonal,
    mul_shift_apply, mul_shift_transpose_apply, edge_sq_add_one_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, Fin.ext_iff]
  have hi := i.isLt
  have hj := j.isLt
  have hp (h : 0 < j.val) : ((j.val - 1 : ℕ) : R) = ↑j.val - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  split_ifs <;> try omega
  all_goals simp only [max_def]
  all_goals split_ifs <;> try omega
  all_goals
    try rw [show i.val = j.val + 1 by omega]
    try simp (disch := omega) only [hp, Nat.cast_succ]
    simp_all only [Nat.cast_zero]
    ring

private lemma scaledInverse_apply_of_far [Ring R] (i j : Fin (n + 1))
    (h : j.val + 1 < i.val) : scaledInverse R n i j = 0 := by
  have hne : i ≠ j := fun hij ↦ by have := congrArg Fin.val hij; omega
  have h₁ : i.val + 1 ≠ j.val := by omega
  have h₂ : j.val + 1 ≠ i.val := by omega
  simp [scaledInverse, upperShift, hne, h₁, h₂]

private lemma scaledInverse_apply_next [Ring R] (i j : Fin (n + 1))
    (h : i.val = j.val + 1) : scaledInverse R n i j = -1 := by
  have hne : i ≠ j := fun hij ↦ by have := congrArg Fin.val hij; omega
  have h₁ : i.val + 1 ≠ j.val := by omega
  simp only [scaledInverse, Matrix.sub_apply, Matrix.diagonal_apply, upperShift,
    Matrix.transpose_apply, ite_eq_right hne, ite_eq_right h₁, ite_eq_left h.symm,
    sub_zero, zero_sub]

private lemma scaledInverse_pow_first [Ring R] (p : ℕ) :
    (∀ i : Fin (n + 1), p < i.val → (scaledInverse R n ^ p) i 0 = 0) ∧
    (∀ i : Fin (n + 1), i.val = p → (scaledInverse R n ^ p) i 0 = (-1 : R) ^ p) := by
  induction p with
  | zero =>
    constructor
    · intro i hi
      have hne : i ≠ 0 := fun h ↦ by simp [h] at hi
      rw [pow_zero, Matrix.one_apply_ne hne]
    · intro i hi
      have he : i = 0 := Fin.ext hi
      subst i
      rw [pow_zero, pow_zero, Matrix.one_apply_eq]
  | succ p ih =>
    constructor
    · intro i hi
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : p < j.val
      · rw [ih.1 j hj, mul_zero]
      · rw [scaledInverse_apply_of_far i j (by omega), zero_mul]
    · intro i hi
      have hb := i.isLt
      let j : Fin (n + 1) := ⟨p, by omega⟩
      rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single j]
      · rw [scaledInverse_apply_next i j hi, ih.2 j rfl, pow_succ']
      · intro k _ hk
        have hk' : k.val ≠ p := by simpa [Fin.ext_iff, j] using hk
        by_cases hl : p < k.val
        · rw [ih.1 k hl, mul_zero]
        · rw [scaledInverse_apply_of_far i k (by omega), zero_mul]
      · simp

private def scanColumns [Ring R] (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i j ↦ (scaledInverse R n ^ j.val) i 0

private lemma isUnit_scanColumns [CommRing R] : IsUnit (scanColumns (R := R) n) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have ht : (scanColumns (R := R) n).IsUpperTriangular :=
    fun i j h ↦ (scaledInverse_pow_first j.val).1 i h
  rw [det_of_isUpperTriangular ht]
  simp only [scanColumns, fun i : Fin (n + 1) ↦ (scaledInverse_pow_first (R := R) i.val).2 i rfl]
  rw [Finset.prod_pow_eq_pow_sum]
  exact isUnit_one.neg.pow _

private lemma scaledInverse_transpose [Ring R] : (scaledInverse R n)ᵀ = scaledInverse R n := by
  rw [scaledInverse, transpose_sub, transpose_sub, diagonal_transpose, transpose_transpose]
  abel

private lemma shiftSquare_transpose [CommSemiring R] : (shiftSquare R n)ᵀ = shiftSquare R n := by
  simp [shiftSquare, transpose_add, transpose_pow, edge_transpose]

private lemma commute_shiftSquare_scaledInverse [CommRing R] :
    Commute (shiftSquare R n) (scaledInverse R n) := by
  change shiftSquare R n * scaledInverse R n = scaledInverse R n * shiftSquare R n
  rw [shiftSquare_mul_scaledInverse]
  have h := congrArg Matrix.transpose (shiftSquare_mul_scaledInverse (R := R) (n := n))
  simpa only [transpose_mul, scaledInverse_transpose, shiftSquare_transpose, transpose_smul,
    transpose_one] using h.symm

private lemma isUnit_shiftSquare [CommRing R] (h₂ : IsUnit (2 : R)) :
    IsUnit (shiftSquare R n) := by
  have h₄ : IsUnit (4 : R) := by simpa only [show (2 : R) ^ 2 = 4 by ring] using h₂.pow 2
  have h : IsUnit ((4 : R) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact h₄.map (algebraMap R _)
  rw [← shiftSquare_mul_scaledInverse] at h
  exact isUnit_of_mul_isUnit_left h

private lemma vecMul_shiftSquare_pow_eq_zero [CommRing R] {v : Fin (n + 1) → R}
    (h : ∀ p ≤ n, (v ᵥ* (edge R n ^ 2) ^ p) 0 = 0) (p : ℕ) (hp : p ≤ n) :
    (v ᵥ* shiftSquare R n ^ p) 0 = 0 := by
  let B := edge R n ^ 2
  have hv (q k : ℕ) (hqk : k + q ≤ n) : (v ᵥ* (B ^ k * (B + 1) ^ q)) 0 = 0 := by
    induction q generalizing k with
    | zero => simpa [B] using h k (by omega)
    | succ q ih =>
      rw [pow_succ', ← mul_assoc, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
        Matrix.vecMul_add, Pi.add_apply, ← pow_succ, ih (k + 1) (by omega), ih k (by omega),
        add_zero]
  simpa only [pow_zero, Matrix.one_mul, B, shiftSquare] using hv p 0 (by omega)

private lemma vecMul_eq_zero_of_shiftSquare [CommRing R] (h₂ : IsUnit (2 : R))
    {v : Fin (n + 1) → R} (h : ∀ p ≤ n, (v ᵥ* shiftSquare R n ^ p) 0 = 0) : v = 0 := by
  let C := shiftSquare R n
  let Q := scaledInverse R n
  let s := v ᵥ* C ^ n
  have hprod (k : ℕ) (hk : k ≤ n) : C ^ n * Q ^ k = (4 : R) ^ k • C ^ (n - k) := by
    calc
      C ^ n * Q ^ k = C ^ (n - k) * (C ^ k * Q ^ k) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
      _ = (4 : R) ^ k • C ^ (n - k) := by
        rw [← commute_shiftSquare_scaledInverse.mul_pow, shiftSquare_mul_scaledInverse,
          smul_pow, one_pow, mul_smul_comm, Matrix.mul_one]
  have hs : s ᵥ* scanColumns n = 0 := by
    funext k
    change ((v ᵥ* C ^ n) ᵥ* Q ^ k.val) 0 = 0
    rw [vecMul_vecMul, hprod k.val (Nat.le_of_lt_succ k.isLt), vecMul_smul,
      Pi.smul_apply, h (n - k.val) (Nat.sub_le _ _), smul_zero]
  have hs' : s = 0 :=
    vecMul_injective_of_isUnit isUnit_scanColumns (hs.trans (zero_vecMul _).symm)
  exact vecMul_injective_of_isUnit ((isUnit_shiftSquare h₂).pow n)
    (hs'.trans (zero_vecMul _).symm)

private lemma eq_zero_of_anchored_eq_zero [CommRing R] (h₂ : IsUnit (2 : R))
    {w : Fin (n + 1) → R} (h : ∀ p ≤ n, anchored w p = 0) : w = 0 := by
  let v : Fin (n + 1) → R := fun i ↦ w i * edge R n 0 i
  have hv : v ᵥ* edge R n = 0 := by
    apply vecMul_eq_zero_of_shiftSquare h₂
    apply vecMul_shiftSquare_pow_eq_zero
    intro p hp
    rw [vecMul_vecMul, ← pow_mul, ← pow_succ']
    exact h p hp
  have hv' : v = 0 :=
    vecMul_injective_of_isUnit isUnit_edge (hv.trans (zero_vecMul _).symm)
  funext i
  have hi : IsUnit (edge R n 0 i) := by
    have hle := i.isLt
    by_cases hi : i.val < n
    · simpa [edge, hi] using h₂
    · have he : i.val = n := by omega
      simp [edge, he]
  exact (hi.mul_left_inj.mp (by simpa only [v, Pi.zero_apply, zero_mul] using congrFun hv' i))

/-- Two marked sites give exact recovery from the first `n + 1` even returns
over any commutative ring in which two is a unit. -/
theorem anchored_injective [CommRing R] (h₂ : IsUnit (2 : R)) :
    Function.Injective (fun (w : Fin (n + 1) → R) (p : Fin (n + 1)) ↦ anchored w p.val) := by
  intro w v h
  apply sub_eq_zero.mp
  apply eq_zero_of_anchored_eq_zero h₂
  intro p hp
  have he : anchored w p = anchored v p := congrFun h ⟨p, Nat.lt_succ_of_le hp⟩
  simp only [anchored, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at he ⊢
  exact sub_eq_zero.mpr he

end TDCSG.Physics.RadialScan

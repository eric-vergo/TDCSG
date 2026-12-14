/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.RadialScanRecords
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Dyadic doubling of marked tangent returns

A weight at the marked bin is copied to both of its children when the number
of bins doubles. The unsigned record counts use `RadialScan.edge`.
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace TDCSG.Physics.DyadicReturn

open RadialScan (edge SidePath card_sidePath)

/-- Reversal of the winding bins. -/
def reversal (R : Type*) [Zero R] [One R] (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i j ↦ if i.rev = j then 1 else 0

/-- Sum of a marked-bin weight over length-`p` closed side-decorated records. -/
def recordMoment {R : Type*} [CommSemiring R] {n : ℕ} (w : Fin (n + 1) → R) (p : ℕ) : R :=
  ∑ i, ∑ _ : SidePath n p i i, w i

/-- The centered readout for a cut immediately after the first `B` bins. -/
def cutWeight {R : Type*} [Field R] (n B : ℕ) (i : Fin (n + 1)) : R :=
  (if i.val < B then 1 else 0) - (B : R) / (n + 1 : ℕ)

/-- The weight of a child equals the weight of its parent. -/
def doubleWeight {R : Type*} {n : ℕ} (w : Fin (n + 1) → R) (i : Fin (2 * n + 1 + 1)) : R :=
  w ⟨i.val / 2, by omega⟩

variable {R : Type*} {n : ℕ}

/-- The unsigned multiplicities are twice the inclusive triangle minus its reversal line. -/
theorem edge_eq [CommRing R] :
    edge R n = (2 : R) • (Matrix.of (fun i j ↦ if i.val + j.val ≤ n then 1 else 0) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) R) - reversal R n := by
  ext i j
  have h : i.rev = j ↔ i.val + j.val = n := by
    simp only [Fin.ext_iff, Fin.val_rev]
    have := i.isLt
    omega
  simp only [edge, reversal, h, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  split_ifs <;> first | exfalso; omega | ring

/-- A marked record is counted by the diagonal entry at its marked bin. -/
theorem recordMoment_eq_sum [CommSemiring R] (w : Fin (n + 1) → R) (p : ℕ) :
    recordMoment w p = ∑ i, w i * (edge R n ^ p) i i := by
  unfold recordMoment
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_sidePath, mul_comm]

private theorem edge_adjacent_sub [CommRing R] (a b j : Fin (n + 1))
    (hab : a.val + 1 = b.val) :
    edge R n a j - edge R n b j =
      (if j = a.rev then 1 else 0) + (if j = b.rev then 1 else 0) := by
  have h (i : Fin (n + 1)) : j = i.rev ↔ i.val + j.val = n := by
    simp only [Fin.ext_iff, Fin.val_rev]
    have := i.isLt
    omega
  simp only [edge, h]
  split_ifs <;> first | exfalso; omega | ring

private theorem adjacent_diag_sub [CommRing R] (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hP : (edge R n * Q)ᵀ = edge R n * Q) (a b : Fin (n + 1))
    (hab : a.val + 1 = b.val) :
    (edge R n * Q) a a - (edge R n * Q) b b =
      Q a.rev a + Q b.rev a + (Q a.rev b + Q b.rev b) := by
  let P := edge R n * Q
  have hcross : P a b = P b a := congr_fun (congr_fun hP b) a
  have happly (i : Fin (n + 1)) : P a i - P b i = Q a.rev i + Q b.rev i := by
    simp only [P, Matrix.mul_apply, ← Finset.sum_sub_distrib, ← sub_mul,
      edge_adjacent_sub a b _ hab, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc
    P a a - P b b = (P a a - P b a) + (P a b - P b b) := by rw [hcross]; ring
    _ = _ := by rw [happly, happly]

/-- Reversed pairs of bins have a common sum of their return counts at each length. -/
theorem diag_pow_add_rev [CommRing R] (p : ℕ) (i : Fin (n + 1)) :
    (edge R n ^ p) i i + (edge R n ^ p) i.rev i.rev =
      (edge R n ^ p) 0 0 + (edge R n ^ p) (0 : Fin (n + 1)).rev (0 : Fin (n + 1)).rev := by
  cases p with
  | zero => simp
  | succ p =>
    let Q := edge R n ^ p
    have hQ : Qᵀ = Q := by simp [Q, Matrix.transpose_pow, RadialScan.edge_transpose]
    have hP : (edge R n * Q)ᵀ = edge R n * Q := by
      rw [← pow_succ', Matrix.transpose_pow, RadialScan.edge_transpose]
    have hsym (a b : Fin (n + 1)) : Q a b = Q b a := congr_fun (congr_fun hQ b) a
    rw [pow_succ']
    induction i using Fin.induction with
    | zero => rfl
    | succ a ih =>
      have ha : a.castSucc.val + 1 = a.succ.val := rfl
      have har : a.succ.rev.val + 1 = a.castSucc.rev.val := by
        simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
        have := a.isLt
        omega
      have h₁ := adjacent_diag_sub Q hP a.castSucc a.succ ha
      have h₂ := adjacent_diag_sub Q hP a.succ.rev a.castSucc.rev har
      simp only [Fin.rev_rev] at h₂
      rw [hsym a.succ a.succ.rev, hsym a.castSucc a.succ.rev,
        hsym a.succ a.castSucc.rev, hsym a.castSucc a.castSucc.rev] at h₂
      linear_combination ih - h₁ + h₂

/-- At every positive or zero length a centered weight changes sign under bin reversal. -/
theorem centered_rev [CommRing R] (w : Fin (n + 1) → R) (hw : ∑ i, w i = 0) (p : ℕ) :
    (∑ i, w i * (edge R n ^ p) i.rev i.rev) = -recordMoment w p := by
  rw [recordMoment_eq_sum, eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
  simp only [← mul_add]
  conv_lhs =>
    enter [2, i]
    rw [add_comm, diag_pow_add_rev]
  rw [← Finset.sum_mul, hw, zero_mul]

/-- Index the fine bins by the first and second child of each coarse bin. -/
def pairBins (n : ℕ) : Fin (n + 1) ⊕ Fin (n + 1) ≃ Fin (2 * n + 1 + 1) where
  toFun := Sum.elim (fun i ↦ ⟨2 * i.val, by omega⟩) (fun i ↦ ⟨2 * i.val + 1, by omega⟩)
  invFun i := if i.val % 2 = 0 then .inl ⟨i.val / 2, by omega⟩
    else .inr ⟨i.val / 2, by omega⟩
  left_inv := by
    rintro (i | i)
    · simp only [Sum.elim_inl, Nat.mul_mod_right, ite_true, Sum.inl.injEq, Fin.ext_iff]
      omega
    · simp only [Sum.elim_inr]
      have h : (2 * i.val + 1) % 2 ≠ 0 := by omega
      simp only [h, ite_false, Sum.inr.injEq, Fin.ext_iff]
      omega
  right_inv i := by
    dsimp only
    split_ifs <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.ext_iff] <;> omega

@[simp] theorem doubleWeight_pairBins (w : Fin (n + 1) → R) (i : Fin (n + 1) ⊕ Fin (n + 1)) :
    doubleWeight w (pairBins n i) = Sum.elim w w i := by
  rcases i with i | i
  · change w ⟨2 * i.val / 2, _⟩ = w i
    congr 1
    apply Fin.ext
    dsimp only
    omega
  · change w ⟨(2 * i.val + 1) / 2, _⟩ = w i
    congr 1
    apply Fin.ext
    dsimp only
    omega

/-- Reversal permutes the rows on the left and columns on the right. -/
@[simp] theorem reversal_mul [Semiring R] (P : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i j : Fin (n + 1)) : (reversal R n * P) i j = P i.rev j := by
  simp [Matrix.mul_apply, reversal, ite_mul]

theorem mul_reversal [Semiring R] (P : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i j : Fin (n + 1)) : (P * reversal R n) i j = P i j.rev := by
  have h (k : Fin (n + 1)) : k.rev = j ↔ k = j.rev := by
    rw [← Fin.rev_inj, Fin.rev_rev]
  simp [Matrix.mul_apply, reversal, h, mul_ite]

@[simp] theorem reversal_sq [Semiring R] : reversal R n ^ 2 = 1 := by
  ext i j
  simp [pow_two, reversal, Matrix.one_apply]

/-- Before taking sums and differences the saturation block is `!![2,1;1,0]`. -/
theorem reindex_edge_double [CommRing R] :
    Matrix.reindexRingEquiv R (pairBins n).symm (edge R (2 * n + 1)) =
      Matrix.fromBlocks (edge R n + reversal R n) (edge R n) (edge R n)
        (edge R n - reversal R n) := by
  have h (i j : Fin (n + 1)) : i.rev = j ↔ i.val + j.val = n := by
    simp only [Fin.ext_iff, Fin.val_rev]
    have := i.isLt
    omega
  have hf (s k : ℕ) (hk : k ≤ 2) :
      (if 2 * s + k < 2 * n + 1 then (2 : R) else if 2 * s + k = 2 * n + 1 then 1 else 0) =
        (if s < n then 2 else if s = n then
          if k = 0 then 2 else if k = 1 then 1 else 0 else 0) := by
    by_cases hlt : s < n
    · have : 2 * s + k < 2 * n + 1 := by omega
      simp [hlt, this]
    by_cases heq : s = n
    · subst s
      have h₁ : 2 * n + k < 2 * n + 1 ↔ k = 0 := by omega
      simp [h₁]
    have hgt : 2 * n + 1 < 2 * s + k := by omega
    simp [hlt, heq, hgt.not_gt, hgt.ne']
  ext (i | i) (j | j) <;>
    simp only [Matrix.coe_reindexRingEquiv, Matrix.reindex_apply, Equiv.symm_symm,
      Matrix.submatrix_apply, pairBins, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.sub_apply, edge, reversal, h]
  · have he : 2 * i.val + 2 * j.val = 2 * (i.val + j.val) + 0 := by omega
    simp only [he, hf (i.val + j.val) 0 (by decide)]
    split_ifs <;> first | exfalso; omega | ring
  · have he : 2 * i.val + (2 * j.val + 1) = 2 * (i.val + j.val) + 1 := by omega
    simp only [he, hf (i.val + j.val) 1 (by decide)]
    simp
  · have he : 2 * i.val + 1 + 2 * j.val = 2 * (i.val + j.val) + 1 := by omega
    simp only [he, hf (i.val + j.val) 1 (by decide)]
    simp
  · have he : 2 * i.val + 1 + (2 * j.val + 1) = 2 * (i.val + j.val) + 2 := by omega
    simp only [he, hf (i.val + j.val) 2 (by decide)]
    split_ifs <;> first | exfalso; omega | ring

/-- The change of basis taking sums and differences in each pair. Its square is twice identity. -/
def pairChange (R : Type*) [Ring R] (n : ℕ) :
    Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) R :=
  Matrix.fromBlocks 1 1 1 (-1)

/-- The doubled transition matrix in sum and difference coordinates. -/
def doubleBlock (R : Type*) [Ring R] (n : ℕ) :
    Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) R :=
  Matrix.fromBlocks (edge R n + edge R n) (reversal R n) (reversal R n) 0

theorem pairChange_sq [CommRing R] : pairChange R n * pairChange R n = (2 : R) • 1 := by
  rw [pairChange, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
  simp [two_smul]

theorem pairChange_mul_edge [CommRing R] :
    pairChange R n * Matrix.reindexRingEquiv R (pairBins n).symm (edge R (2 * n + 1)) =
      doubleBlock R n * pairChange R n := by
  rw [reindex_edge_double, pairChange, doubleBlock, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg,
    add_zero, neg_zero]
  congr 1 <;> abel

@[simp] theorem doubleWeight_sum [AddCommMonoid R] (w : Fin (n + 1) → R) :
    (∑ i, doubleWeight w i) = (∑ i, w i) + (∑ i, w i) := by
  rw [← (pairBins n).sum_comp]
  simp [Fintype.sum_sum_type]

/-- The weighted diagonal count is preserved by passing to sums and differences.
A pair of children carries identical weights. -/
theorem recordMoment_doubleBlock [CommRing R] (h₂ : IsUnit (2 : R))
    (w : Fin (n + 1) → R) (p : ℕ) :
    recordMoment (doubleWeight w) p =
      ∑ i : Fin (n + 1) ⊕ Fin (n + 1), Sum.elim w w i * (doubleBlock R n ^ p) i i := by
  let D := Matrix.diagonal (Sum.elim w w)
  let Q := pairChange R n
  let F := Matrix.reindexRingEquiv R (pairBins n).symm (edge R (2 * n + 1))
  let C := doubleBlock R n
  have hd : D * Q = Q * D := by
    dsimp only [D, Q]
    rw [pairChange, ← Matrix.fromBlocks_diagonal, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp
  have hp : Q * F ^ p = C ^ p * Q :=
    SemiconjBy.pow_right (a := Q) (x := F) (y := C) pairChange_mul_edge p
  have htrace : Matrix.trace (D * F ^ p) = Matrix.trace (D * C ^ p) := by
    obtain ⟨u, hu⟩ := h₂
    apply (Units.mul_right_inj u).mp
    rw [hu]
    have hq : Q * Q = (2 : R) • 1 := pairChange_sq
    change 2 * Matrix.trace (D * F ^ p) = 2 * Matrix.trace (D * C ^ p)
    calc
      _ = Matrix.trace (Q * (D * F ^ p) * Q) := by
        rw [Matrix.trace_mul_cycle, hq, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
          smul_eq_mul]
      _ = Matrix.trace (D * C ^ p * (Q * Q)) := by
        rw [← Matrix.mul_assoc Q D, ← hd, Matrix.mul_assoc D Q, hp]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hq, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  rw [recordMoment_eq_sum, ← (pairBins n).sum_comp]
  dsimp only [F] at htrace
  rw [← map_pow] at htrace
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, D, doubleWeight_pairBins, C,
    Matrix.coe_reindexRingEquiv, Matrix.reindex_apply, Equiv.symm_symm,
    Matrix.submatrix_apply] using htrace

/-- The cut count minus the cut fraction times the total unsigned count. -/
theorem recordMoment_cutWeight [Field R] (B p : ℕ) :
    recordMoment (cutWeight n B : Fin (n + 1) → R) p =
      (∑ i, if i.val < B then (edge R n ^ p) i i else 0) -
        ((B : R) / (n + 1 : ℕ)) * Matrix.trace (edge R n ^ p) := by
  rw [recordMoment_eq_sum]
  simp only [cutWeight, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Matrix.trace, Matrix.diag_apply]

/-- The weight for a cut within the bins has total zero. -/
theorem sum_cutWeight [Field R] [CharZero R] {B : ℕ} (hB : B ≤ n + 1) :
    (∑ i, cutWeight n B i : R) = 0 := by
  have hcount : (∑ i : Fin (n + 1), if i.val < B then (1 : R) else 0) = B := by
    rcases lt_or_eq_of_le hB with h | h
    · let b : Fin (n + 1) := ⟨B, h⟩
      rw [← Finset.sum_filter]
      have hfilter : Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val < B) = Finset.Iio b := by
        ext i
        simp [b, Fin.lt_def]
      rw [hfilter]
      simp [Fin.card_Iio, b]
    · subst B
      simp only [Fin.isLt, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_one]
  simp only [cutWeight, Finset.sum_sub_distrib, hcount, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hsize : ((n + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  simp

/-- Keeping the same fractional cut copies its centered weight to both children. -/
theorem doubleWeight_cutWeight [Field R] [CharZero R] (B : ℕ) :
    doubleWeight (cutWeight n B : Fin (n + 1) → R) = cutWeight (2 * n + 1) (2 * B) := by
  funext i
  have hi : i.val / 2 < B ↔ i.val < 2 * B := by omega
  simp only [doubleWeight, cutWeight, hi, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  congr 1
  have h₂ : (2 : R) ≠ 0 := OfNat.ofNat_ne_zero 2
  rw [show 2 * (n : R) + 1 + 1 = 2 * ((n : R) + 1) by ring]
  exact (mul_div_mul_left _ _ h₂).symm

end TDCSG.Physics.DyadicReturn

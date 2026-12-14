/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.RadialScanRecords
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Gated recovery of marked tangent returns

The gate is a prefix of starting winding bins. The second bin carries the
weight. Period index zero denotes the first physical period.
-/

@[expose] public section

namespace TDCSG.Physics.RadialScan

/-- Raw count of marked returns at period `p + 1`, with starting bin below `b`. -/
def gatedCount {R : Type*} [Semiring R] {n : ℕ}
    (b : ℕ) (w : Fin (n + 1) → R) (p : ℕ) : R :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin (n + 1) ↦ x.val < b),
    ∑ i, (w i * edge R n x i) * (edge R n ^ (2 * p + 1)) i x

/-- Sum over the physical side records whose first bin passes the gate. -/
def gatedMarkedCount {R : Type*} [CommSemiring R] {n : ℕ}
    (b : ℕ) (w : Fin (n + 1) → R) (p : ℕ) : R :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin (n + 1) ↦ x.val < b),
    ∑ i, ∑ _ : Fin (edge ℕ n x i) × SidePath n (2 * p + 1) i x, w i

theorem gatedMarkedCount_eq_gatedCount {R : Type*} [CommSemiring R] {n : ℕ}
    (b : ℕ) (w : Fin (n + 1) → R) (p : ℕ) :
    gatedMarkedCount b w p = gatedCount b w p := by
  unfold gatedMarkedCount gatedCount
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro i _
  have hcast : (↑(edge ℕ n x i) : R) = edge R n x i := by
    unfold edge
    split_ifs <;> simp
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, hcast, card_sidePath]
  ac_rfl

@[simp] theorem gatedCount_one {R : Type*} [Semiring R] {n : ℕ}
    (w : Fin (n + 1) → R) (p : ℕ) : gatedCount 1 w p = anchored w p := by
  have hfilter : Finset.univ.filter (fun x : Fin (n + 1) ↦ x.val < 1) = {0} := by
    ext x
    rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
    simp only [Finset.mem_univ, true_and, Fin.val_zero]
    omega
  rw [gatedCount, hfilter, Finset.sum_singleton, anchored]

private theorem filter_full (n : ℕ) :
    Finset.univ.filter (fun x : Fin (n + 1) ↦ x.val < n + 1) = Finset.univ :=
  Finset.filter_eq_self.mpr fun x _ ↦ x.isLt

/-- The unrestricted list is the weighted diagonal of the physical even power. -/
theorem gatedCount_full {R : Type*} [CommSemiring R] {n : ℕ}
    (w : Fin (n + 1) → R) (p : ℕ) :
    gatedCount (n + 1) w p = ∑ i, w i * (edge R n ^ (2 * p + 2)) i i := by
  unfold gatedCount
  rw [filter_full, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hpow : edge R n ^ (2 * p + 2) = edge R n ^ (2 * p + 1) * edge R n :=
    pow_succ _ _
  rw [hpow, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_assoc, mul_comm (edge R n x i)]

/-- Only the prefix of width `n + 1 - b` affects the difference between the lists. -/
theorem gatedCount_full_sub_congr {R : Type*} [Ring R] {n : ℕ}
    (b : ℕ) (u v : Fin (n + 1) → R) (p : ℕ)
    (h : ∀ i, i.val < n + 1 - b → u i = v i) :
    gatedCount (n + 1) u p - gatedCount b u p =
      gatedCount (n + 1) v p - gatedCount b v p := by
  have hsub (w : Fin (n + 1) → R) : gatedCount (n + 1) w p - gatedCount b w p =
      ∑ x ∈ Finset.univ.filter (fun x : Fin (n + 1) ↦ ¬x.val < b),
        ∑ i, (w i * edge R n x i) * (edge R n ^ (2 * p + 1)) i x := by
    unfold gatedCount
    rw [filter_full]
    apply sub_eq_iff_eq_add.mpr
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Fin (n + 1) ↦ x.val < b) _).symm.trans (add_comm _ _)
  rw [hsub u, hsub v]
  apply Finset.sum_congr rfl
  intro x hx
  have hxb : b ≤ x.val := Nat.le_of_not_gt (Finset.mem_filter.mp hx).2
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < n + 1 - b
  · rw [h i hi]
  · have hzero : edge R n x i = 0 := by
      unfold edge
      have : n < x.val + i.val := by omega
      simp [show ¬x.val + i.val < n by omega, show x.val + i.val ≠ n by omega]
    simp [hzero]

/-- The two lists of raw physical measurements through period `k`. -/
def gateReadout {F : Type*} [Semiring F] {n : ℕ} (b k : ℕ)
    (w : Fin (n + 1) → F) : (Fin k → F) × (Fin k → F) :=
  (fun p ↦ gatedCount (n + 1) w p, fun p ↦ gatedCount b w p)

private theorem gatedCount_add {F : Type*} [Semiring F] {n : ℕ} (b p : ℕ)
    (u v : Fin (n + 1) → F) :
    gatedCount b (u + v) p = gatedCount b u p + gatedCount b v p := by
  simp only [gatedCount, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem gatedCount_smul {F : Type*} [CommSemiring F] {n : ℕ} (b p : ℕ)
    (a : F) (w : Fin (n + 1) → F) : gatedCount b (a • w) p = a * gatedCount b w p := by
  simp only [gatedCount, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- An injective two-list measurement needs at least half as many periods as bins.
    If the complement of the gate has fewer bins than periods, the difference
    between the lists contributes at most that many independent measurements. -/
theorem gateReadout_period_bounds {F : Type*} [Field F] {n b k : ℕ}
    (h : Function.Injective (gateReadout (F := F) (n := n) b k)) :
    n + 1 ≤ 2 * k ∧ n + 1 ≤ k + (n + 1 - b) := by
  let full : (Fin (n + 1) → F) →ₗ[F] (Fin k → F) :=
    { toFun := fun w p ↦ gatedCount (n + 1) w p
      map_add' := fun u v ↦ funext fun p ↦ gatedCount_add (n + 1) p u v
      map_smul' := fun a w ↦ funext fun p ↦ gatedCount_smul (n + 1) p a w }
  let gated : (Fin (n + 1) → F) →ₗ[F] (Fin k → F) :=
    { toFun := fun w p ↦ gatedCount b w p
      map_add' := fun u v ↦ funext fun p ↦ gatedCount_add b p u v
      map_smul' := fun a w ↦ funext fun p ↦ gatedCount_smul b p a w }
  have hsize := (full.prod gated).finrank_le_finrank_of_injective h
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsize
  have hwidth : n + 1 - b ≤ n + 1 := Nat.sub_le ..
  let restricted : (Fin (n + 1) → F) →ₗ[F] (Fin (n + 1 - b) → F) :=
    { toFun := fun w i ↦ w (Fin.castLE hwidth i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective (full.prod restricted) := by
    intro u v huv
    have hf (p : Fin k) : gatedCount (n + 1) u p = gatedCount (n + 1) v p :=
      congrFun (congrArg Prod.fst huv) p
    have hp (i : Fin (n + 1)) (hi : i.val < n + 1 - b) : u i = v i :=
      congrFun (congrArg Prod.snd huv) ⟨i.val, hi⟩
    apply h
    apply Prod.ext
    · exact funext hf
    · funext p
      have hdiff := gatedCount_full_sub_congr b u v p hp
      rw [hf p] at hdiff
      exact sub_right_inj.mp hdiff
  have hsize' := (full.prod restricted).finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsize'
  exact ⟨by omega, hsize'⟩

end TDCSG.Physics.RadialScan

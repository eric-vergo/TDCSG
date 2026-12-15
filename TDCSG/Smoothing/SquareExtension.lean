/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.SquareExtensionAction
public import Mathlib.GroupTheory.OrderOfElement

/-!
# The nonsplit two-square lift

The three pair sums above the permutation of `BABAA` determine the order of every lift.
-/

public section

namespace TDCSG.Smoothing.SquareExtension

open SquareLift
open scoped BigOperators

/-- Act on position and an incoming phase counter. -/
@[expose] def lift (p : Equiv.Perm Site) (t : Site → Fin 8) : Equiv.Perm (Site × Fin 8) where
  toFun x := (p x.1, x.2 + t x.1)
  invFun x := (p.symm x.1, x.2 - t (p.symm x.1))
  left_inv x := by simp
  right_inv x := by simp

theorem lift_mul (p r : Equiv.Perm Site) (t s : Site → Fin 8) :
    lift r s * lift p t = lift (r * p) (fun i ↦ t i + s (p i)) := by
  apply Equiv.ext
  intro x
  exact Prod.ext rfl (add_assoc _ _ _)

private theorem lift_one : lift 1 (fun _ ↦ 0) = 1 := by
  apply Equiv.ext
  intro x
  change (x.1, x.2 + 0) = x
  simp

private theorem lift_one_iff (p : Equiv.Perm Site) (t : Site → Fin 8) :
    lift p t = 1 ↔ p = 1 ∧ ∀ i, t i = 0 := by
  constructor
  · intro h
    have hi (i : Site) : (p i, t i) = (i, 0) := by
      simpa [lift] using Equiv.congr_fun h (i, 0)
    exact ⟨Equiv.ext fun i ↦ congrArg Prod.fst (hi i), fun i ↦ congrArg Prod.snd (hi i)⟩
  · rintro ⟨rfl, h⟩
    simpa only [show t = fun _ ↦ 0 from funext h] using lift_one

/-- Executing a letter twice or more adds the ticks along its visited sites. -/
theorem lift_pow (p : Equiv.Perm Site) (t : Site → Fin 8) (n : ℕ) :
    lift p t ^ n = lift (p ^ n) (fun i ↦ ∑ k ∈ Finset.range n, t ((p ^ k) i)) := by
  induction n with
  | zero => simp only [pow_zero, Finset.range_zero, Finset.sum_empty, lift_one]
  | succ n ih => rw [pow_succ', ih, lift_mul, ← pow_succ']; simp only [Finset.sum_range_succ]

private theorem diagonal_pow (t : Site → Fin 8) (n : ℕ) :
    lift 1 t ^ n = lift 1 (fun i ↦ n • t i) := by
  simp only [lift_pow, one_pow, Equiv.Perm.one_apply, Finset.sum_const, Finset.card_range]

/-- The obstructing word in chronological order. -/
@[expose] def exchangeWord : Word := [B, A, B, A, A]

/-- The three exchanges of the obstructing word. -/
theorem exchange_dest (i : Site) : dest exchangeWord i = ![5, 2, 1, 4, 3, 0] i := by
  revert i
  decide +kernel

theorem exchange_ticks (i : Site) : ticks exchangeWord i = ![2, 5, 3, 2, 4, 4] i := by
  revert i
  decide +kernel

/-- The site permutation of the word `BABAA`. -/
@[expose] def exchangePerm : Equiv.Perm Site := perm exchangeWord

private theorem exchange_involutive (i : Site) : exchangePerm (exchangePerm i) = i := by
  revert i
  decide +kernel

private theorem exchange_mul_self : exchangePerm * exchangePerm = 1 := by
  apply Equiv.ext
  intro i
  simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using exchange_involutive i

private theorem exchange_signTotal : signTotal exchangePerm = 4 := by
  rw [exchangePerm, ← ticks_sum]
  decide +kernel

private theorem exchange_signQuarter : signQuarter exchangePerm = 2 := by
  have h : Equiv.Perm.sign exchangePerm ≠ 1 := by
    intro h
    have := exchange_signTotal
    simp [signTotal, h] at this
  simp [signQuarter, h]

private theorem exchange_sum_pairs {M : Type*} [AddCommMonoid M] (t : Site → M) :
    ∑ i, t i = (t 0 + t 5) + (t 1 + t 2) + (t 3 + t 4) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero]
  change t 0 + (t 1 + (t 2 + (t 3 + (t 4 + t 5)))) = _
  ac_rfl

/-- The exchange permutation admits no lift whose square is the identity. -/
theorem exchange_no_square_one (t : Fibre exchangePerm) : lift exchangePerm t.val ^ 2 ≠ 1 := by
  have htotal := ((mem_range_row_iff _ _).mp t.property).2.2
  rw [exchange_signTotal, exchange_sum_pairs] at htotal
  intro h
  rw [sq, lift_mul, lift_one_iff] at h
  have hp0 : t.val 0 + t.val 5 = 0 := h.2 0
  have hp1 : t.val 1 + t.val 2 = 0 := h.2 1
  have hp3 : t.val 3 + t.val 4 = 0 := h.2 3
  rw [hp0, hp1, hp3] at htotal
  contradiction

/-- No section of the positional projection can preserve products in chronological order. -/
theorem no_multiplicative_section (s : positions → Site → Fin 8)
    (hs : ∀ p, (p.val, s p) ∈ Set.range row) :
    ¬ ∀ p q r : positions, p.val.trans q.val = r.val →
      ∀ i, s r i = s p i + s q (p.val i) := by
  let e : positions := ⟨1, [], rfl⟩
  let g : positions := ⟨exchangePerm, exchangeWord, rfl⟩
  intro hm
  have he (i : Site) : s e i = 0 := by
    have h := hm e e e rfl i
    change s e i = s e i + s e i at h
    exact add_left_cancel (show s e i + 0 = s e i + s e i by simpa only [add_zero] using h) |>.symm
  have hg : g.val.trans g.val = e.val := exchange_mul_self
  have hgg (i : Site) : s g i + s g (exchangePerm i) = 0 := (hm g g e hg i).symm.trans (he i)
  have hsquare : lift exchangePerm (s g) ^ 2 = 1 := by
    rw [sq, lift_mul, lift_one_iff]
    exact ⟨exchange_mul_self, hgg⟩
  exact exchange_no_square_one ⟨s g, hs g⟩ hsquare

private def pairHead : Fin 3 → Site := ![0, 1, 3]
private def pairTail : Fin 3 → Site := ![5, 2, 4]
private def pairIndex : Site → Fin 3 := ![0, 1, 1, 2, 2, 0]
private def isHead : Site → Bool := ![true, true, false, true, false, false]

private def pairSum (q : Site → Fin 4) (j : Fin 3) : Fin 4 := q (pairHead j) + q (pairTail j)

private theorem pairSum_total (q : Site → Fin 4) : ∑ j, pairSum q j = ∑ i, q i := by
  rw [exchange_sum_pairs]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change (q 0 + q 5) + ((q 1 + q 2) + (q 3 + q 4)) = _
  exact (add_assoc _ _ _).symm

private def pairExtend (v : Fin 2 → Fin 4) : Fin 3 → Fin 4 := Fin.snoc v (2 - ∑ j, v j)

private theorem pairExtend_total (v : Fin 2 → Fin 4) : ∑ j, pairExtend v j = 2 := by
  simp only [Fin.sum_univ_castSucc, pairExtend, Fin.snoc_castSucc, Fin.snoc_last]
  abel

private def quarterOfPairs (u : Fin 3 → Fin 4) (v : Fin 2 → Fin 4) (i : Site) : Fin 4 :=
  if isHead i then u (pairIndex i) else pairExtend v (pairIndex i) - u (pairIndex i)

private theorem quarterOfPairs_head (u : Fin 3 → Fin 4) (v : Fin 2 → Fin 4) (j : Fin 3) :
    quarterOfPairs u v (pairHead j) = u j := by
  fin_cases j <;> rfl

private theorem quarterOfPairs_sum (u : Fin 3 → Fin 4) (v : Fin 2 → Fin 4) (j : Fin 3) :
    pairSum (quarterOfPairs u v) j = pairExtend v j := by
  have h (a b : Fin 4) : a + (b - a) = b := by abel
  fin_cases j <;> apply h

private abbrev PairData := (Fin 3 → Fin 4) × (Fin 2 → Fin 4)

private def exchangeFibreOfPairs (k : PairData) : Fibre exchangePerm :=
  ⟨restore exchangePerm (quarterOfPairs k.1 k.2), (mem_range_row_iff _ _).mpr
    ⟨⟨exchangeWord, rfl⟩, (compatible_iff_exists_quarter _ _).mpr
      ⟨_, by rw [exchange_signQuarter, ← pairSum_total]; simp only [quarterOfPairs_sum,
        pairExtend_total], rfl⟩⟩⟩

private theorem exchangeFibreOfPairs_bijective : Function.Bijective exchangeFibreOfPairs := by
  constructor
  · rintro ⟨u, v⟩ ⟨u', v'⟩ h
    have hq := restore_injective exchangePerm (congrArg Subtype.val h)
    apply Prod.ext
    · funext j
      simpa only [quarterOfPairs_head] using congrFun hq (pairHead j)
    · funext j
      have hj := congrArg (fun q ↦ pairSum q j.castSucc) hq
      simpa only [quarterOfPairs_sum, pairExtend, Fin.snoc_castSucc] using hj
  · rintro ⟨t, ht⟩
    obtain ⟨q, hsum, rfl⟩ :=
      (compatible_iff_exists_quarter _ _).mp ((mem_range_row_iff _ _).mp ht).2
    let v (j : Fin 2) := pairSum q j.castSucc
    have hv (j : Fin 3) : pairExtend v j = pairSum q j := by
      refine Fin.lastCases ?_ (fun j ↦ Fin.snoc_castSucc _ _ j) j
      rw [← pairSum_total, Fin.sum_univ_castSucc, exchange_signQuarter] at hsum
      rw [pairExtend, Fin.snoc_last, ← hsum]
      change (∑ i : Fin 2, pairSum q i.castSucc) + pairSum q (Fin.last 2) -
        (∑ i : Fin 2, pairSum q i.castSucc) = _
      exact add_sub_cancel_left _ _
    refine ⟨(fun j ↦ q (pairHead j), v), Subtype.ext (congrArg (restore exchangePerm) ?_)⟩
    funext i
    fin_cases i <;> change (if isHead _ then _ else pairExtend v _ - _) = _
    all_goals simp only [hv]
    all_goals first | rfl | apply add_sub_cancel_left

private noncomputable def exchangeEquiv : PairData ≃ Fibre exchangePerm :=
  Equiv.ofBijective exchangeFibreOfPairs exchangeFibreOfPairs_bijective

private theorem exchange_pairSum (q : Site → Fin 4) (i : Site) :
    q i + q (exchangePerm i) = pairSum q (pairIndex i) := by
  fin_cases i <;> first | rfl | apply add_comm

private theorem exchange_sq_restore (q : Site → Fin 4) :
    (lift exchangePerm (restore exchangePerm q)) ^ 2 =
      lift 1 (fun i ↦ double (pairSum q (pairIndex i))) := by
  rw [sq, lift_mul, exchange_mul_self]
  congr 1
  funext i
  simp only [restore, exchange_involutive]
  rw [← exchange_pairSum, double_add]
  abel

private theorem exchange_pow_two_mul (k : PairData) (n : ℕ) :
    lift exchangePerm (exchangeFibreOfPairs k).val ^ (2 * n) =
      lift 1 (fun i ↦ n • double (pairExtend k.2 (pairIndex i))) := by
  rw [pow_mul]
  change (lift _ (restore _ (quarterOfPairs k.1 k.2)) ^ 2) ^ n = _
  rw [exchange_sq_restore, diagonal_pow]
  simp only [quarterOfPairs_sum]

private def Short (v : Fin 2 → Fin 4) : Prop := ∀ j, 2 • pairExtend v j = 0

private instance : DecidablePred Short := fun v ↦
  inferInstanceAs (Decidable (∀ j, 2 • pairExtend v j = 0))

private theorem exchange_pow_four_iff (k : PairData) :
    lift exchangePerm (exchangeFibreOfPairs k).val ^ 4 = 1 ↔ Short k.2 := by
  have h (a : Fin 4) : 2 • double a = 0 ↔ 2 • a = 0 := by
    revert a
    decide +kernel
  have hp := exchange_pow_two_mul k 2
  rw [show (2 * 2 : ℕ) = 4 by decide] at hp
  simp only [hp, lift_one_iff, true_and, h, Short]
  constructor
  · intro h j
    have hi : pairIndex (pairHead j) = j := by fin_cases j <;> rfl
    simpa only [hi] using h (pairHead j)
  · exact fun h i ↦ h (pairIndex i)

private theorem exchange_pow_eight (k : PairData) :
    lift exchangePerm (exchangeFibreOfPairs k).val ^ 8 = 1 := by
  have h (a : Fin 4) : 4 • double a = 0 := by
    revert a
    decide +kernel
  have hp := exchange_pow_two_mul k 4
  rw [show (2 * 4 : ℕ) = 8 by decide] at hp
  rw [hp, lift_one_iff]
  exact ⟨rfl, fun i ↦ h (pairExtend k.2 (pairIndex i))⟩

private theorem exchange_order (t : Fibre exchangePerm) :
    orderOf (lift exchangePerm t.val) = 4 ∨ orderOf (lift exchangePerm t.val) = 8 := by
  let g := lift exchangePerm t.val
  obtain ⟨k, hk⟩ := exchangeFibreOfPairs_bijective.surjective t
  have h8 : orderOf g ∣ 8 := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    change lift exchangePerm t.val ^ 8 = 1
    rw [← hk]
    exact exchange_pow_eight k
  have h2 : ¬ orderOf g ∣ 2 := fun h ↦
    exchange_no_square_one t (orderOf_dvd_iff_pow_eq_one.mp h)
  have h (n : Fin 9) : n.val ∣ 8 → ¬ n.val ∣ 2 → n.val = 4 ∨ n.val = 8 := by
    revert n
    decide +kernel
  exact h ⟨orderOf g, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h8)⟩ h8 h2

private theorem exchange_order_four_iff (k : PairData) :
    orderOf (lift exchangePerm (exchangeFibreOfPairs k).val) = 4 ↔ Short k.2 := by
  rw [← exchange_pow_four_iff, ← orderOf_dvd_iff_pow_eq_one]
  rcases exchange_order (exchangeFibreOfPairs k) with h | h <;> rw [h] <;> decide

private theorem exchange_order_eight_iff (k : PairData) :
    orderOf (lift exchangePerm (exchangeFibreOfPairs k).val) = 8 ↔ ¬ Short k.2 := by
  rw [← exchange_order_four_iff]
  rcases exchange_order (exchangeFibreOfPairs k) with h | h <;> rw [h] <;> decide

private theorem card_pair_order (short : Bool) :
    Nat.card {v : Fin 2 → Fin 4 // Short v ↔ short = true} = if short then 4 else 12 := by
  cases short <;> rw [Nat.card_eq_fintype_card] <;> decide +kernel

/-- Every lift over `BABAA` has order four or eight. -/
theorem exchange_orders (t : Fibre exchangePerm) :
    orderOf (lift exchangePerm t.val) = 4 ∨ orderOf (lift exchangePerm t.val) = 8 :=
  exchange_order t

/-- Exact counts of the lifts of each order above the three exchanges in `BABAA`. -/
theorem exchange_histogram :
    Nat.card {t : Fibre exchangePerm // orderOf (lift exchangePerm t.val) = 4} = 256 ∧
    Nat.card {t : Fibre exchangePerm // orderOf (lift exchangePerm t.val) = 8} = 768 := by
  have h (short : Bool) (n : ℕ) (hn : ∀ k : PairData,
      orderOf (lift exchangePerm (exchangeFibreOfPairs k).val) = n ↔
        (Short k.2 ↔ short = true)) :
      Nat.card {t : Fibre exchangePerm // orderOf (lift exchangePerm t.val) = n} =
        64 * (if short then 4 else 12) := by
    let e : {k : PairData // Short k.2 ↔ short = true} ≃
        {t : Fibre exchangePerm // orderOf (lift exchangePerm t.val) = n} :=
      exchangeEquiv.subtypeEquiv fun k ↦ (hn k).symm
    let f : {k : PairData // Short k.2 ↔ short = true} ≃
        (Fin 3 → Fin 4) × {v : Fin 2 → Fin 4 // Short v ↔ short = true} :=
      { toFun k := (k.val.1, ⟨k.val.2, k.property⟩)
        invFun k := ⟨(k.1, k.2.val), k.2.property⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    rw [← Nat.card_congr e, Nat.card_congr f, Nat.card_prod, Nat.card_fun,
      Nat.card_fin, Nat.card_fin, card_pair_order]
    rfl
  exact ⟨h true 4 (fun k ↦ by simp only [exchange_order_four_iff, iff_true]),
    h false 8 (fun k ↦ by simp only [exchange_order_eight_iff, Bool.false_eq_true, iff_false])⟩

end TDCSG.Smoothing.SquareExtension

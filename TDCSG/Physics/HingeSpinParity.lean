/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.HingeSpinMasks
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # Phase products and the even-order obstruction -/

@[expose] public section

open Equiv Metric Set TDCSG.Family

namespace TDCSG.Physics.HingeSpin

open SpinMask

noncomputable section

variable {ι : Type*} [Fintype ι] {N M : ℕ} {R : ℝ}

private theorem joint_fixed_order_one (P : Register ι N M R) (b : Bool)
    (h : P.turn b P.joint = P.joint) : order N M b = 1 := by
  have hj (i : ι) (hi : P.active b i) : i = P.joint := by
    obtain ⟨k, hk⟩ := P.reachable b i hi
    exact hk.symm.trans (Perm.pow_apply_eq_self_of_apply_eq_self h k)
  rw [← P.card_active b, Nat.card_eq_one_iff_exists]
  exact ⟨⟨P.joint, P.active_joint b⟩, fun i ↦ Subtype.ext (hj i i.property)⟩

/-- Each order-n turn has the positional sign of a cycle of length n, including
the trivial permutation at order one. -/
theorem turn_sign [DecidableEq ι] (P : Register ι N M R) (b : Bool) :
    Perm.sign (P.turn b) = (-1) ^ (order N M b + 1) := by
  by_cases h : P.turn b P.joint = P.joint
  · have ht : P.turn b = 1 := by
      ext i
      by_cases hi : P.active b i
      · obtain ⟨k, hk⟩ := P.reachable b i hi
        have hi' : i = P.joint := hk.symm.trans (Perm.pow_apply_eq_self_of_apply_eq_self h k)
        simpa only [hi', Perm.one_apply] using h
      · exact P.turn_fixed b i hi
    rw [ht, joint_fixed_order_one P b h]
    simp
  have hc : (P.turn b).IsCycle := ⟨P.joint, h, fun i hi ↦ by
    have ha : P.active b i := by
      by_contra hnot
      exact hi (P.turn_fixed b i hnot)
    obtain ⟨k, hk⟩ := P.reachable b i ha
    exact ⟨(k : ℤ), by simpa only [zpow_natCast] using hk⟩⟩
  classical
  have hsup : (P.turn b).support = Finset.univ.filter (P.active b) := by
    ext i
    simp only [Perm.mem_support, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      by_contra ha
      exact hi (P.turn_fixed b i ha)
    intro hi hf
    apply h
    obtain ⟨k, hk⟩ := P.reachable b i hi
    have hp : (P.turn b ^ k) (P.turn b P.joint) = (P.turn b ^ k) P.joint := by
      rw [← Perm.mul_apply, ← pow_succ, pow_succ', Perm.mul_apply, hk, hf]
    exact (P.turn b ^ k).injective hp
  rw [Perm.sign_of_cycleType, hc.cycleType, Multiset.sum_singleton, Multiset.card_singleton,
    hsup, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact congrArg (fun n : ℕ ↦ (-1 : ℤˣ) ^ (n + 1)) (P.card_active b)

/-- The scalar phase of the gate on the invariant first spin line. -/
def scalarPhase (P : Register ι N M R) (b : Bool) (i : ι) : ℂ :=
  spinGatePhase (center b) (encode (order N M b) R) (P.site i)

/-- Every full active cycle contributes the same total half-angle phase. -/
theorem phase_product (P : Register ι N M R) (b : Bool) :
    (∏ i, scalarPhase P b i) = (-1 : ℂ) := by
  classical
  have hphase : ∀ i, scalarPhase P b i = if P.active b i then phase (encode (order N M b) R)
      else 1 := by
    intro i
    rw [scalarPhase, spinGatePhase, norm_encode_sq _ P.radius_pos.le, P.mem_closedBall_iff]
  have hp : phase (encode (order N M b) R) ^ order N M b = -1 := by
    rw [phase_encode _ P.radius_pos, ← Complex.exp_nat_mul, mul_neg,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (P.order_ne_zero b)), Complex.exp_neg_pi_mul_I]
  simp only [hphase, ← Finset.prod_filter, Finset.prod_const, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  exact (P.card_active b) ▸ hp

private def unitVector : SpinFiber := ![1, 0]

private theorem gate_line (P : Register ι N M R) (b : Bool) (i : ι) (t : ℂ) :
    (gate N M R b).2 (P.site i, t • unitVector) =
      (P.site (P.turn b i), (scalarPhase P b i * t) • unitVector) := by
  have hstep := P.step b i
  simp only [gate, spinLiftGenerator, spinBundlePerm_apply, scalarPhase, order,
    Matrix.mulVec_smul] at *
  rw [hstep]
  congr 1
  simp only [spinMatrix, spinPhaseMatrix, unitVector]
  ext j
  fin_cases j <;> simp [mul_comm]

private def signature [DecidableEq ι] (p : Perm ι) : ℂ :=
  (↑(Perm.sign p) : ℤ)

private theorem signature_mul [DecidableEq ι] (p q : Perm ι) :
    signature (p * q) = signature p * signature q := by simp [signature]

private def parityGroup (P : Register ι N M R) : Subgroup Lift where
  carrier := {g | ∃ (p : Perm ι) (s : ι → ℂ),
    (∀ i t : _, g.2 (P.site i, (t : ℂ) • unitVector) =
      (P.site (p i), (s i * t) • unitVector)) ∧
    (∏ i, s i) = @signature _ _ (Classical.decEq ι) p}
  one_mem' := by
    classical
    exact ⟨1, fun _ ↦ 1, by simp, by simp [signature]⟩
  mul_mem' := by
    classical
    rintro g h ⟨p, s, hs, hps⟩ ⟨q, t, ht, hqt⟩
    refine ⟨p * q, fun i ↦ s (q i) * t i, ?_, ?_⟩
    · intro i a
      simp [Perm.mul_apply, ht, hs, mul_assoc]
    · rw [Finset.prod_mul_distrib, Equiv.prod_comp q s, hps, hqt, signature_mul]
  inv_mem' := by
    classical
    rintro g ⟨p, s, hs, hps⟩
    have hn : ∀ i, s i ≠ 0 := by
      intro i h
      have hsame : g.2 (P.site i, (0 : ℂ) • unitVector) =
          g.2 (P.site i, (1 : ℂ) • unitVector) := by simp only [hs, h, zero_mul]
      have hh := congrArg (fun x : SpinBundle ↦ x.2 0) (g.2.injective hsame)
      simp [unitVector] at hh
    refine ⟨p⁻¹, fun i ↦ (s (p.symm i))⁻¹, ?_, ?_⟩
    · intro i t
      apply g.2.injective
      change g.2 (g.2.symm _) = g.2 (P.site (p.symm i), ((s (p.symm i))⁻¹ * t) • unitVector)
      rw [g.2.apply_symm_apply, hs, p.apply_symm_apply, ← mul_assoc,
        mul_inv_cancel₀ (hn _), one_mul]
    · simp only [Finset.prod_inv_distrib, Equiv.prod_comp p.symm s, hps]
      symm
      apply eq_inv_of_mul_eq_one_left
      rw [← signature_mul, inv_mul_cancel]
      simp [signature]

private theorem eval_parity (P : Register ι N M R) (hN : Even N) (hM : Even M) (w : Word) :
    eval N M R w ∈ parityGroup P := by
  induction w with
  | nil => exact (parityGroup P).one_mem
  | cons a w ih =>
    obtain ⟨b, k⟩ := a
    apply (parityGroup P).mul_mem _ ih
    apply (parityGroup P).zpow_mem _ k
    classical
    have hb : Even (order N M b) := by cases b <;> assumption
    refine ⟨P.turn b, scalarPhase P b, gate_line P b, ?_⟩
    rw [phase_product, signature, turn_sign, pow_succ, hb.neg_one_pow, one_mul]
    norm_num

/-- At two even orders, a word acting by signs on the registered fibres
has an even number of negative signs. -/
theorem even_of_fibre_signs (P : Register ι N M R) (hN : Even N) (hM : Even M)
    [DecidableEq ι] {w : Word} {S : Finset ι}
    (hw : ∀ i (v : SpinFiber),
      (eval N M R w).2 (P.site i, v) = (P.site i, if i ∈ S then -v else v)) :
    Even S.card := by
  classical
  obtain ⟨p, s, hs, hp⟩ := eval_parity P hN hM w
  have hp1 : p = 1 := by
    ext i
    exact P.injective (congrArg Prod.fst ((hs i 1).symm.trans (hw i (1 • unitVector))))
  have hphase (i : ι) : s i = if i ∈ S then -1 else 1 := by
    have hh := (hs i 1).symm.trans (hw i (1 • unitVector))
    have h0 := congrArg (fun z : SpinBundle ↦ z.2 0) hh
    by_cases hi : i ∈ S <;> simpa [hi, unitVector] using h0
  have hprod : (∏ i, s i) = (-1 : ℂ) ^ S.card := by
    simp only [hphase, ← Finset.prod_filter, Finset.prod_const]
    congr 1
    congr 1
    ext i
    simp
  rw [hprod, hp1] at hp
  exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp
    (by simpa [signature] using hp)

/-- Any signed word that fixes the plane and realizes a mask has even support
when both disk orders are even. -/
theorem even_of_realizes (P : Register ι N M R) (hN : Even N) (hM : Even M)
    {w : Word} {S : Finset ι} (hw : Realizes P w S) : Even S.card := by
  classical
  apply even_of_fibre_signs P hN hM (w := w)
  intro i v
  by_cases hi : i ∈ S <;> simpa [hi] using hw.2 i v

/-- The exact sign kernel on the named fibres, with witnesses that fix
the entire plane. -/
theorem classification (P : Register ι N M R) : Classification P := by
  intro S
  constructor
  · rintro ⟨w, hw⟩
    rcases Nat.even_or_odd N with hn | hn
    · rcases Nat.even_or_odd M with hm | hm
      · exact Or.inr (Or.inr (even_of_realizes P hn hm hw))
      · exact Or.inr (Or.inl hm)
    · exact Or.inl hn
  · exact realizes P S

end
end TDCSG.Physics.HingeSpin

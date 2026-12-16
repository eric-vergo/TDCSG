/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tiling.GoldenBellDecoder
public import TDCSG.Tiling.GoldenBellTriples

/-! # Inverse-fourth-power Bell failure on the golden encoder -/

@[expose] public noncomputable section

open TDCSG.Tiling.Distance TDCSG.Tiling.FactorLeak TDCSG.Tiling.GoldenLeak

namespace TDCSG.Tiling.GoldenBell

variable {m n : ℕ} {k : Fin n}

private theorem weight_nonneg (m t : ℕ) : 0 ≤ weight m t := by
  unfold weight
  positivity

/-- The branch mass is the sum of weights of cuts carrying that bit. -/
theorem probability_eq_sum (m : ℕ) (k : Fin n) (i e : Bool) :
    probability m k i e =
      ∑ t ∈ Finset.Ico 1 (2 * m), if word n i t k = e then weight m t else 0 := by
  classical
  have hc (w : Fin n → Bool) : ‖column m n i w‖ ^ 2 =
      ∑ t ∈ Finset.Ico 1 (2 * m), if word n i t = w then weight m t else 0 := by
    rw [column, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt]
    exact Finset.sum_nonneg fun t _ ↦ by split; exacts [weight_nonneg m t, le_rfl]
  rw [probability, slice_sq]
  have hsum (w : Fin n → Bool) :
      (if w k = e then ‖column m n i w‖ ^ 2 else 0) =
        ∑ t ∈ Finset.Ico 1 (2 * m), if w k = e ∧ word n i t = w then weight m t else 0 := by
    by_cases hw : w k = e <;> simp [hc, hw]
  simp_rw [hsum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_eq_single (word n i t)]
  · simp
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

/-- Both bits have probability at least one eighth at every site for `m ≥ 6`.
Select one cut from each of the disjoint triples in the middle half of the weights. -/
theorem probability_lower (hm : 6 ≤ m) (k : Fin n) (i e : Bool) :
    1 / 8 ≤ probability m k i e := by
  classical
  let q := m / 3
  let a := (m + 1) / 2
  choose j hj using fun r : ℕ ↦ exists_word_bit k i e (a + 3 * r)
  let t (r : ℕ) := a + 3 * r + (j r).val
  have ht (r : ℕ) : 3 * r + a ≤ t r ∧ t r < 3 * (r + 1) + a := by
    have := (j r).isLt
    dsimp only [t]
    omega
  have hi : Set.InjOn t (Finset.range q) := by
    intro r _ s _ he
    have := ht r
    have := ht s
    omega
  have hb (r : ℕ) (hr : r ∈ Finset.range q) : 1 ≤ t r ∧ t r < 2 * m ∧
      m ≤ 2 * min (t r) (2 * m - t r) := by
    have := Finset.mem_range.mp hr
    have := ht r
    dsimp only [a, q] at *
    omega
  let f (s : ℕ) := if word n i s k = e then weight m s else 0
  calc
    1 / 8 ≤ (q : ℝ) * (1 / (2 * m)) := by
      have hq : (m : ℝ) ≤ 4 * q := by exact_mod_cast (show m ≤ 4 * q by dsimp [q]; omega)
      rw [mul_one_div, le_div_iff₀ (by positivity : 0 < 2 * (m : ℝ))]
      linarith
    _ = ∑ r ∈ Finset.range q, (1 / (2 * m) : ℝ) := by simp
    _ ≤ ∑ r ∈ Finset.range q, f (t r) := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hmin : (m : ℝ) ≤ 2 * min (t r) (2 * m - t r) := by
        exact_mod_cast (hb r hr).2.2
      have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have he : f (t r) = weight m (t r) := ite_eq_left (hj r)
      rw [he, weight, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hmin hm'.le]
    _ = ∑ s ∈ (Finset.range q).image t, f s := (Finset.sum_image hi).symm
    _ ≤ probability m k i e := by
      rw [probability_eq_sum]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro s hs
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
        exact Finset.mem_Ico.mpr ⟨(hb r hr).1, (hb r hr).2.1⟩
      · intro s _ _
        unfold f
        split
        · exact weight_nonneg m s
        · exact le_rfl

/-- The Bell loss is one quarter of the squared distance between the
two vectors of square-root probabilities. -/
theorem bellLoss_eq_sum (hm : 0 < m) (hn : 24 * m - 12 ≤ n) (k : Fin n) :
    bellLoss m k =
      (∑ e : Bool, (Real.sqrt (probability m k false e) -
        Real.sqrt (probability m k true e)) ^ 2) / 4 := by
  have h := probability_total hm hn k false
  have h' := probability_total hm hn k true
  simp only [bellLoss, Fintype.sum_bool]
  have hs (i e : Bool) := Real.sq_sqrt (probability_nonneg m k i e)
  nlinarith only [h, h', hs false false, hs false true, hs true false, hs true true]

/-- The Bell failure is the weight of the phase flip in the recovered qubit channel. -/
theorem bellLoss_eq_coherence (hm : 0 < m) (hn : 24 * m - 12 ≤ n) (k : Fin n) :
    bellLoss m k = (1 - coherence m k false true) / 2 := by
  have hs (i e : Bool) := Real.sq_sqrt (probability_nonneg m k i e)
  rw [bellLoss_eq_sum hm hn]
  simp only [coherence, Fintype.sum_bool]
  nlinarith only [probability_total hm hn k false, probability_total hm hn k true,
    hs false false, hs false true, hs true false, hs true true]

/-- A common positive lower bound on the four probabilities converts the
square-root displacements to second order in the bit gap. -/
theorem bellLoss_le (hm : 6 ≤ m) (hn : 24 * m - 12 ≤ n) (k : Fin n) :
    bellLoss m k ≤ 1 / (m : ℝ) ^ 4 := by
  have hm' : 0 < m := by omega
  have hg : ∀ e : Bool, |probability m k false e - probability m k true e| ≤ 1 / (m : ℝ) ^ 2 := by
    intro e
    have h : |probability m k false true - probability m k true true| ≤ 1 / (m : ℝ) ^ 2 := by
      rw [probability_true, probability_true, mass_difference]
      exact weight_step _ _
    cases e
    · have hfalse (i : Bool) : probability m k i false = 1 - probability m k i true := by
        linarith only [probability_total hm' hn k i]
      rw [hfalse, hfalse,
        show 1 - probability m k false true - (1 - probability m k true true) =
          -(probability m k false true - probability m k true true) by ring, abs_neg]
      exact h
    · exact h
  have hs (e : Bool) : (Real.sqrt (probability m k false e) -
      Real.sqrt (probability m k true e)) ^ 2 ≤ 2 / (m : ℝ) ^ 4 := by
    let p := probability m k false e
    let q := probability m k true e
    have hp := Real.sq_sqrt (probability_nonneg m k false e)
    have hq := Real.sq_sqrt (probability_nonneg m k true e)
    change Real.sqrt p ^ 2 = p at hp
    change Real.sqrt q ^ 2 = q at hq
    have h₁ : (1 / 2 : ℝ) ≤ (Real.sqrt p + Real.sqrt q) ^ 2 := by
      calc
        (1 / 2 : ℝ) = (Real.sqrt (1/8) + Real.sqrt (1/8)) ^ 2 := by
          nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/8)]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (add_le_add
          (Real.sqrt_le_sqrt (probability_lower hm k false e))
          (Real.sqrt_le_sqrt (probability_lower hm k true e))) _
    have h₂ : (p - q) ^ 2 ≤ 1 / (m : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hg e) 2
      rw [sq_abs, div_pow, one_pow, ← pow_mul] at this
      exact this
    calc
      _ ≤ 2 * ((Real.sqrt p - Real.sqrt q) ^ 2 * (Real.sqrt p + Real.sqrt q) ^ 2) := by
        nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (Real.sqrt p - Real.sqrt q))]
      _ = 2 * (p - q) ^ 2 := by rw [← mul_pow, mul_comm (_ - _), ← sq_sub_sq, hp, hq]
      _ ≤ _ := by
        rw [← mul_one_div]
        exact mul_le_mul_of_nonneg_left h₂ (by norm_num)
  rw [bellLoss_eq_sum hm' hn, Fintype.sum_bool]
  simp only [div_eq_mul_inv] at hs ⊢
  linarith only [hs false, hs true]

/-- Beyond the last adjacent weight difference, a singleton loss has zero Bell loss. -/
theorem bellLoss_eq_zero_iff (hm : 0 < m) (hn : 24 * m - 12 ≤ n) (k : Fin n) :
    bellLoss m k = 0 ↔ 2 * m ≤ k.val := by
  have h (i : Bool) := probability_total hm hn k i
  rw [bellLoss_eq_sum hm hn, Fintype.sum_bool]
  have ht : probability m k false true = probability m k true true ↔ 2 * m ≤ k.val := by
    rw [probability_true, probability_true, ← sub_eq_zero, mass_difference, sub_eq_zero, weight,
      weight, div_left_inj₀ (by positivity), Nat.cast_inj]
    omega
  constructor
  · intro hz
    have hs : Real.sqrt (probability m k false true) -
        Real.sqrt (probability m k true true) = 0 := by
      nlinarith only [hz, sq_nonneg (Real.sqrt (probability m k false false) -
        Real.sqrt (probability m k true false))]
    apply ht.mp
    exact (Real.sqrt_inj (probability_nonneg _ _ _ _) (probability_nonneg _ _ _ _)).mp
      (sub_eq_zero.mp hs)
  · intro hk
    have ht' := ht.mpr hk
    have hf : probability m k false false = probability m k true false := by
      linarith only [h false, h true, ht']
    rw [ht', hf]
    norm_num

/-- Every site before the exact-correction tail attains the full bit gap. -/
theorem abs_gap_eq (hm : 0 < m) (hk : k.val < 2 * m) :
    |mass (column m n false) k - mass (column m n true) k| = 1 / (m : ℝ) ^ 2 := by
  rw [mass_difference, weight, weight, ← sub_div, abs_div, abs_of_nonneg (sq_nonneg (m : ℝ))]
  congr 1
  by_cases h : k.val < m
  · have h₁ : min (k.val + 1) (2 * m - (k.val + 1)) = k.val + 1 := by omega
    have h₂ : min k.val (2 * m - k.val) = k.val := by omega
    rw [h₁, h₂, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, abs_one]
  · have h₁ : min (k.val + 1) (2 * m - (k.val + 1)) = 2 * m - (k.val + 1) := by omega
    have h₂ : min k.val (2 * m - k.val) = 2 * m - k.val := by omega
    have he : 2 * m - k.val = (2 * m - (k.val + 1)) + 1 := by omega
    rw [h₁, h₂, he, Nat.cast_add, Nat.cast_one, sub_add_cancel_left, abs_neg, abs_one]

/-- Every site before the exact-correction tail has Bell loss at least
`1 / (4 * m^4)`, even with an optimal decoder. -/
theorem bellLoss_ge (hm : 0 < m) (hn : 24 * m - 12 ≤ n) (hk : k.val < 2 * m) :
    1 / (4 * (m : ℝ) ^ 4) ≤ bellLoss m k := by
  obtain ⟨D, hD⟩ := exists_decodes hm hn k
  have hb (i j : Bool) : TDCSG.Physics.Code.overlap (bellBasis i) (bellBasis j) =
      if i = j then 1 else 0 := by
    cases i <;> cases j <;> simp [TDCSG.Physics.Code.overlap, bellBasis]
  have h := gap_le_infidelity (isCode hm hn) (by decide : false ≠ true) bellBasis hb k D
  rw [mix_basis, mix_basis, hD.infidelity_eq, ← sq_abs, abs_gap_eq hm hk, div_pow, one_pow,
    ← pow_mul, div_div, mul_comm ((m : ℝ) ^ 4)] at h
  exact h

/-- On the actual golden encoder the optimal decoder has loss at most `1/m^4`
at every site, and every decoder incurs at least `1/(4*m^4)` at the first site. -/
theorem inverse_fourth (hm : 6 ≤ m) (hn : 24 * m - 12 ≤ n) :
    (∀ k : Fin n, ∃ D : Decoder Bool (Survivor k) Bool, Decodes m k D ∧
      infidelity (column m n) false true bellBasis k D ≤ 1 / (m : ℝ) ^ 4) ∧
    ∃ k : Fin n, k.val = 0 ∧ ∀ (B : Type) [Fintype B] (D : Decoder Bool (Survivor k) B),
      1 / (4 * (m : ℝ) ^ 4) ≤ infidelity (column m n) false true bellBasis k D := by
  have hm' : 0 < m := by omega
  constructor
  · intro k
    obtain ⟨D, hD⟩ := exists_decodes hm' hn k
    exact ⟨D, hD, hD.infidelity_eq.le.trans (bellLoss_le hm hn k)⟩
  · exact ⟨⟨0, by omega⟩, rfl, fun _ _ D ↦
      (bellLoss_ge hm' hn (by dsimp; omega)).trans (loss_le_infidelity D)⟩

/-- Some known singleton site maximizes the optimal Bell loss. That worst loss
is of inverse-fourth order and the optimal decoder at that site attains it. -/
theorem worst_site (hm : 6 ≤ m) (hn : 24 * m - 12 ≤ n) :
    ∃ k : Fin n, (∀ l : Fin n, bellLoss m l ≤ bellLoss m k) ∧
      1 / (4 * (m : ℝ) ^ 4) ≤ bellLoss m k ∧ bellLoss m k ≤ 1 / (m : ℝ) ^ 4 ∧
      ∃ D : Decoder Bool (Survivor k) Bool, Decodes m k D ∧
        infidelity (column m n) false true bellBasis k D = bellLoss m k := by
  have hm' : 0 < m := by omega
  let first : Fin n := ⟨0, by omega⟩
  obtain ⟨k, _, hk⟩ := (Finset.univ : Finset (Fin n)).exists_max_image
    (bellLoss m) ⟨first, Finset.mem_univ _⟩
  have hfirst : first.val < 2 * m := by dsimp [first]; omega
  obtain ⟨D, hD⟩ := exists_decodes hm' hn k
  exact ⟨k, fun l ↦ hk l (Finset.mem_univ _),
    (bellLoss_ge hm' hn hfirst).trans (hk first (Finset.mem_univ _)),
    bellLoss_le hm hn k, D, hD, hD.infidelity_eq⟩

end TDCSG.Tiling.GoldenBell

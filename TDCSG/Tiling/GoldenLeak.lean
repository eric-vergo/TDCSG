/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.GoldenLeakWords

/-! # Sharp order of one-bit leakage for a fixed golden return path -/

@[expose] public noncomputable section

open Set TDCSG.Physics TDCSG.Physics.Code TDCSG.Suspension
open TDCSG.Tiling.Distance TDCSG.Tiling.FactorLeak
open scoped ComplexConjugate

namespace TDCSG.Tiling.GoldenLeak

variable {m n : ℕ}

/-- A qubit code on one fixed return path with diagonal one-site Grams.
The basis attains the indicated maximum bit gap over all sites and all unit inputs. -/
def Quiet (n : ℕ) (δ : ℝ) : Prop :=
  ∃ V : Bool → (Fin n → Bool) → ℂ, IsCode V ∧
    (∀ i w, V i w ≠ 0 → ∀ N : ℕ, ∃ s ≥ N, ∀ k, w k = Fibonacci.record 0 (s + k.val)) ∧
    (∀ k : Fin n, ∀ e f : ({k} : Finset _) → Bool, ∀ i j,
      e ≠ f ∨ i ≠ j → unitGram V {k} e f i j = 0) ∧
    (∀ k c d, overlap c c = 1 → overlap d d = 1 →
      |mass (mix (V false) (V true) c) k - mass (mix (V false) (V true) d) k| ≤ δ) ∧
    (∃ k, |mass (V false) k - mass (V true) k| = δ)

/-- Triangle probabilities supported on the interior of `[0, 2m]`. -/
def weight (m t : ℕ) : ℝ := ↑(min t (2 * m - t)) / (m : ℝ) ^ 2

/-- Nonnegative amplitudes on the right and left neighbors of the phase cuts. -/
def column (m n : ℕ) (b : Bool) (w : Fin n → Bool) : ℂ :=
  ↑(Real.sqrt (∑ t ∈ Finset.Ico 1 (2 * m), if word n b t = w then weight m t else 0))

theorem sum_weight (hm : 0 < m) : ∑ t ∈ Finset.Ico 1 (2 * m), weight m t = 1 := by
  have hw (t : ℕ) (ht : t ∈ Finset.range m) :
      weight m t + weight m (m + t) = m / (m : ℝ) ^ 2 := by
    have ht' := Finset.mem_range.mp ht
    rw [weight, weight, ← add_div, ← Nat.cast_add]
    congr 2
    omega
  rw [Finset.sum_Ico_eq_sub _ (show 1 ≤ 2 * m by omega), Finset.sum_range_one,
    show weight m 0 = 0 by simp [weight], sub_zero, two_mul m, Finset.sum_range_add,
    ← Finset.sum_add_distrib, Finset.sum_congr rfl hw, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  field_simp

theorem weight_step (m t : ℕ) :
    |weight m (t + 1) - weight m t| ≤ 1 / (m : ℝ) ^ 2 := by
  rw [weight, weight, ← sub_div, abs_div, abs_of_nonneg (sq_nonneg (m : ℝ))]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
  constructor <;> exact_mod_cast (by omega)

private theorem weight_single (m j : ℕ) :
    ∑ t ∈ Finset.Ico 1 (2 * m), (if t = j then weight m t else 0) = weight m j := by
  rw [Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h
    rw [Finset.mem_Ico] at h
    rw [weight, show min j (2 * m - j) = 0 by omega]
    simp

private theorem column_sq (m n : ℕ) (b : Bool) (w : Fin n → Bool) :
    ‖column m n b w‖ ^ 2 = ∑ t ∈ Finset.Ico 1 (2 * m),
      if word n b t = w then weight m t else 0 := by
  rw [column, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt]
  exact Finset.sum_nonneg fun _ _ ↦ by unfold weight; split <;> positivity

private theorem weighted (m n : ℕ) (b : Bool) (f : (Fin n → Bool) → ℝ) :
    ∑ w, ‖column m n b w‖ ^ 2 * f w =
      ∑ t ∈ Finset.Ico 1 (2 * m), weight m t * f (word n b t) := by
  simp_rw [column_sq, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ ↦ by simp [ite_mul]

private theorem support {b : Bool} {w : Fin n → Bool} (hw : column m n b w ≠ 0) :
    ∃ t, 0 < t ∧ t ≤ 2 * m - 1 ∧ word n b t = w := by
  by_contra! h
  have hz (t : ℕ) (ht : t ∈ Finset.Ico 1 (2 * m)) :
      (if word n b t = w then weight m t else 0) = 0 := by
    have := Finset.mem_Ico.mp ht
    simp [h t (by omega) (by omega)]
  exact hw (by rw [column, Finset.sum_eq_zero hz]; simp)

theorem column_record (b : Bool) (w : Fin n → Bool) (hw : column m n b w ≠ 0) (N : ℕ) :
    ∃ s ≥ N, ∀ k, w k = Fibonacci.record 0 (s + k.val) := by
  obtain ⟨t, ht, _, rfl⟩ := support hw
  exact word_record n b ht N

private theorem no_collision (hm : 0 < m) (hn : 24 * m - 12 ≤ n) {b c : Bool}
    {v w : Fin n → Bool} (hv : column m n b v ≠ 0) (hw : column m n c w ≠ 0)
    (k : Fin n) (he : ∀ i, i ≠ k → v i = w i) : b = c ∧ v = w := by
  obtain ⟨s, hs, hs', rfl⟩ := support hv
  obtain ⟨t, ht, ht', rfl⟩ := support hw
  obtain ⟨rfl, rfl⟩ := word_identify (by omega) (by omega) hs hs' ht ht' k he
  exact ⟨rfl, rfl⟩

private theorem disjoint (hm : 0 < m) (hn : 24 * m - 12 ≤ n) {b c : Bool}
    (hne : b ≠ c) (w : Fin n → Bool) : column m n b w = 0 ∨ column m n c w = 0 :=
  or_iff_not_imp_left.mpr fun hb ↦ by_contra fun hc ↦
    hne (no_collision hm hn hb hc ⟨0, by omega⟩ (fun _ _ ↦ rfl)).1

theorem isCode (hm : 0 < m) (hn : 24 * m - 12 ≤ n) : IsCode (column m n) := by
  intro b c
  split
  · subst c
    have h : ∑ w, ‖column m n b w‖ ^ 2 = 1 := by
      simpa only [mul_one, sum_weight hm] using weighted m n b (fun _ ↦ 1)
    simpa only [Complex.ofReal_sum, Complex.sq_norm, Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_one, overlap] using congrArg Complex.ofReal h
  · rename_i hne
    apply Finset.sum_eq_zero
    intro w _
    rcases disjoint hm hn hne w with h | h <;> simp [h]

/-- The physical off-diagonal matrix units and the logical cross terms vanish.
The comparison uses the entire surviving register. -/
theorem gram_zero (hm : 0 < m) (hn : 24 * m - 12 ≤ n) (k : Fin n)
    (e f : ({k} : Finset _) → Bool) (b c : Bool) (h : e ≠ f ∨ b ≠ c) :
    unitGram (column m n) {k} e f b c = 0 := by
  unfold unitGram overlap branch
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  let w (a) := (split {k}).symm (a, u)
  have hs (a) : (split {k}) (w a) = (a, u) := Equiv.apply_symm_apply _ _
  change conj (column m n b (w e)) * column m n c (w f) = 0
  by_cases he : column m n b (w e) = 0
  · simp [he]
  by_cases hf : column m n c (w f) = 0
  · simp [hf]
  have same (i : Fin n) (hi : i ≠ k) : w e i = w f i := by
    have hx (a) : w a i = u ⟨i, by simpa using hi⟩ :=
      congrFun (congrArg Prod.snd (hs a)) ⟨i, by simpa using hi⟩
    exact (hx e).trans (hx f).symm
  obtain ⟨rfl, hw⟩ := no_collision hm hn he hf k same
  have heq : e = f := congrArg Prod.fst ((hs e).symm.trans (hw ▸ hs f))
  simp [heq] at h

private theorem mass_eq (m n : ℕ) (b : Bool) (k : Fin n) :
    mass (column m n b) k = ∑ t ∈ Finset.Ico 1 (2 * m),
      weight m t * (if word n b t k then 1 else 0) := by
  simpa only [mass, mul_ite, mul_one, mul_zero] using
    weighted m n b (fun w ↦ if w k then 1 else 0)

/-- Signed gap in the logical basis. -/
theorem mass_difference (m : ℕ) (k : Fin n) :
    mass (column m n false) k - mass (column m n true) k =
      weight m (k.val + 1) - weight m k.val := by
  rw [mass_eq, mass_eq, ← Finset.sum_sub_distrib, ← weight_single m (k.val + 1),
    ← weight_single m k.val, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [← mul_sub, bit_difference (Finset.mem_Ico.mp ht).1, mul_sub]
  simp only [mul_ite, mul_one, mul_zero]

/-- Logical phases are invisible to this measurement. -/
theorem mass_mix (hm : 0 < m) (hn : 24 * m - 12 ≤ n) (c : Bool → ℂ) (k : Fin n) :
    mass (mix (column m n false) (column m n true) c) k =
      ‖c false‖ ^ 2 * mass (column m n false) k + ‖c true‖ ^ 2 * mass (column m n true) k := by
  simp only [mass, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rcases disjoint hm hn (b := false) (c := true) (by decide) w with h | h <;>
    cases w k <;> simp [mix, h, mul_pow]

/-- The upper bound compares every pair of unit inputs, including all changes of basis. -/
theorem all_inputs (hm : 0 < m) (hn : 24 * m - 12 ≤ n) (k : Fin n)
    (c d : Bool → ℂ) (hc : overlap c c = 1) (hd : overlap d d = 1) :
    |mass (mix (column m n false) (column m n true) c) k -
      mass (mix (column m n false) (column m n true) d) k| ≤ 1 / (m : ℝ) ^ 2 := by
  have total (u : Bool → ℂ) (hu : overlap u u = 1) : ‖u true‖ ^ 2 + ‖u false‖ ^ 2 = 1 := by
    apply Complex.ofReal_inj.mp
    simpa only [Complex.ofReal_add, Complex.sq_norm, Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_one, overlap, Fintype.sum_bool] using hu
  have hc' := total c hc
  have hd' := total d hd
  have hle : |‖c false‖ ^ 2 - ‖d false‖ ^ 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [sq_nonneg ‖c false‖, sq_nonneg ‖d false‖, sq_nonneg ‖c true‖,
      sq_nonneg ‖d true‖]
  rw [mass_mix hm hn, mass_mix hm hn, eq_sub_of_add_eq hc', eq_sub_of_add_eq hd',
    show ∀ a b p q : ℝ, a * p + (1 - a) * q - (b * p + (1 - b) * q) =
      (a - b) * (p - q) by intros; ring, abs_mul, mass_difference]
  exact (mul_le_of_le_one_left (abs_nonneg _) hle).trans (weight_step _ _)

/-- The maximum is attained by the logical basis at the very first site. -/
theorem first_site (hm : 0 < m) (hn : 0 < n) :
    |mass (column m n false) ⟨0, hn⟩ - mass (column m n true) ⟨0, hn⟩| =
      1 / (m : ℝ) ^ 2 := by
  rw [mass_difference, weight, weight]
  simp [show min 1 (2 * m - 1) = 1 by omega]

/-- Exact maximum for a family of encoders with support on a fixed path. -/
theorem attain (hm : 0 < m) (hn : 24 * m - 12 ≤ n) : Quiet n (1 / (m : ℝ) ^ 2) :=
  ⟨column m n, isCode hm hn, column_record, gram_zero hm hn, all_inputs hm hn,
    ⟨_, first_site hm (by omega)⟩⟩

/-- No code with this support condition can beat the inverse-square order. -/
theorem Quiet.lower {δ : ℝ} (h : Quiet n δ) :
    2 / ((n : ℝ) * (n + 1)) ≤ δ := by
  obtain ⟨V, hV, hs, _, hb, _⟩ := h
  have hmech (i w) (hw : V i w ≠ 0) : Mechanical alpha w := by
    obtain ⟨s, _, he⟩ := hs i w hw 0
    rw [funext he]
    exact mechanical_record ⟨le_rfl, zero_lt_one⟩ _
  obtain ⟨U, k, hU, hg⟩ := leakage hV ⟨alpha_mem_Ioo.1.le, alpha_mem_Ioo.2.le⟩ hmech
    (i := false) (j := true) (by decide)
  exact hg.trans (hb k _ _ (by simp [hU]) (by simp [hU]))

/-- Inverse-square leakage is attained at every length from twelve onward,
on a single golden path. The numerical constants are sufficient. -/
theorem inverse_square (hn : 12 ≤ n) :
    ∃ δ, 2 / ((n : ℝ) * (n + 1)) ≤ δ ∧ δ ≤ 1225 / (n : ℝ) ^ 2 ∧ Quiet n δ := by
  let m := (n + 12) / 24
  have hm : 0 < m := by unfold m; omega
  have h := attain hm (n := n) (by unfold m; omega)
  refine ⟨_, h.lower, ?_, h⟩
  have hnm : (n : ℝ) ≤ 35 * m := by
    exact_mod_cast (show n ≤ 35 * m by unfold m; omega)
  have hn' : 0 < n := by omega
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hnm 2]

end TDCSG.Tiling.GoldenLeak

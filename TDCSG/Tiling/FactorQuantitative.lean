/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.FactorLeak

/-! # Quantitative single-site leakage on mechanical factors -/

@[expose] public noncomputable section

open Set TDCSG.CriticalRadius.Sturmian TDCSG.Physics TDCSG.Physics.Code TDCSG.Suspension
open TDCSG.Tiling.Distance
open scoped ComplexConjugate

namespace TDCSG.Tiling.FactorLeak

variable {n : ℕ} {a : ℝ}

/-- Choose one intercept for every word in a finite dictionary. -/
private theorem phases (T : Finset (Fin n → Bool)) (h : ∀ w ∈ T, Mechanical a w) :
    ∃ x : (Fin n → Bool) → ℝ, ∀ w ∈ T, ∀ k, w k = bit a (x w) k.val := by
  choose! x hx using h
  exact ⟨x, hx⟩

private def level (a x : ℝ) (k : ℕ) := ⌊x + k * a⌋

private def rest (a x : ℝ) (k : ℕ) := Int.fract (x + k * a)

private theorem diff_mono (a x y : ℝ) (i j : ℕ) (h : rest a x i ≤ rest a x j) :
    level a y i - level a x i ≤ level a y j - level a x j := by
  unfold level
  rw [← Int.floor_sub_intCast, ← Int.floor_sub_intCast]
  apply Int.floor_mono
  unfold rest Int.fract at h
  linarith

private theorem diff_le (a x y : ℝ) (i j : ℕ) :
    level a y j - level a x j ≤ level a y i - level a x i + 1 := by
  unfold level
  rw [← Int.floor_sub_intCast, ← Int.floor_sub_intCast, ← Int.floor_add_one]
  apply Int.floor_mono
  have h := Int.fract_lt_one (x + j * a)
  have h' := Int.fract_nonneg (x + i * a)
  unfold Int.fract at h h'
  linarith

private theorem same {w v : Fin n → Bool} {x y : ℝ}
    (hw : ∀ k, w k = bit a x k.val) (hv : ∀ k, v k = bit a y k.val)
    {z : ℤ} (h : ∀ k ≤ n, level a y k - level a x k = z) : w = v := by
  funext k
  rw [hw, hv]
  have h₀ := h k.val k.isLt.le
  have h₁ := h (k.val + 1) k.isLt
  unfold level at h₀ h₁
  rw [Bool.eq_iff_iff]
  simp only [bit, decide_eq_true_eq]
  omega

/-- A fixed slope allows at most one word per minimizing prefix index. -/
theorem card_le (T : Finset (Fin n → Bool)) (h : ∀ w ∈ T, Mechanical a w) :
    T.card ≤ n + 1 := by
  classical
  obtain ⟨x, hx⟩ := phases T h
  let I := Finset.range (n + 1)
  have hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  choose i hi hmin using fun w ↦ I.exists_min_image (rest a (x w)) hI
  rw [← Finset.card_range (n + 1)]
  apply Finset.card_le_card_of_injOn i (fun w _ ↦ hi w)
  intro w hw v hv he
  apply same (hx w hw) (hx v hv) (z := level a (x v) (i w) - level a (x w) (i w))
  intro k hk
  have hk' : k ∈ I := Finset.mem_range.mpr (by omega)
  have h₁ := diff_mono a (x w) (x v) _ _ (hmin w k hk')
  have h₂ := diff_mono a (x v) (x w) _ _ (hmin v k hk')
  rw [← he] at h₂
  omega

private theorem step (ha : a ∈ Icc (0 : ℝ) 1) (x : ℝ) (k : ℕ) :
    level a x (k + 1) - level a x k = if bit a x k then 1 else 0 := by
  have hl := Int.floor_mono (show x + k * a ≤ x + (↑(k + 1 : ℕ) : ℝ) * a by
    push_cast; linarith [ha.1])
  have hu := Int.floor_mono (show x + (↑(k + 1 : ℕ) : ℝ) * a ≤ x + k * a + 1 by
    push_cast; linarith [ha.2])
  rw [Int.floor_add_one] at hu
  simp only [bit, level, decide_eq_true_eq]
  split <;> omega

private theorem bound_diff {P : ℕ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ k < n, |P (k + 1) - P k| ≤ δ) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    |P i - P j| ≤ n * δ := by
  have aux (r s : ℕ) (hrs : r ≤ s) (hs : s ≤ n) : |P s - P r| ≤ s * δ := by
    induction s, hrs using Nat.le_induction with
    | base => simpa using mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hδ
    | succ s hrs ih =>
      have ht := abs_sub_le (P (s + 1)) (P s) (P r)
      push_cast
      linarith [h s hs, ih (by omega)]
  rcases le_total i j with hij | hji
  · rw [abs_sub_comm]
    exact (aux i j hij hj).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hδ)
  exact (aux j i hji hi).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hδ)

/-- Inverting the singleton measurements on zero-total real weights.
The row is isolated by subtracting two prefix counts, up to a constant. -/
theorem weight_bound (ha : a ∈ Icc (0 : ℝ) 1) (f : (Fin n → Bool) → ℝ)
    (hf : ∀ w, f w ≠ 0 → Mechanical a w) (ht : ∑ w, f w = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (hs : ∀ k, |∑ w, if w k then f w else 0| ≤ δ)
    (w : Fin n → Bool) : |f w| ≤ n * δ := by
  classical
  by_cases hw : f w = 0
  · simpa [hw] using mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ
  let T := Finset.univ.filter fun w ↦ f w ≠ 0
  have mem (v) : v ∈ T ↔ f v ≠ 0 := by simp [T]
  obtain ⟨x, hx⟩ := phases T (a := a) fun v hv ↦ hf v ((mem v).mp hv)
  let P (k : ℕ) := ∑ v, (level a (x v) k : ℝ) * f v
  have hP (k : ℕ) (hk : k < n) : |P (k + 1) - P k| ≤ δ := by
    convert hs ⟨k, hk⟩ using 2
    unfold P
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : f v = 0
    · simp [hv]
    rw [← sub_mul, ← Int.cast_sub, step ha, hx v ((mem v).mpr hv)]
    simp
  let I := Finset.range (n + 1)
  have hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨i, hi, hmin⟩ := I.exists_min_image (rest a (x w)) hI
  obtain ⟨j, hj, hmax⟩ := I.exists_max_image (rest a (x w)) hI
  let c := level a (x w) i - level a (x w) j - 1
  have isolate (v) (hv : v ≠ w) (hv' : f v ≠ 0) :
      level a (x v) i - level a (x v) j = c := by
    have hd := diff_le a (x w) (x v) i j
    by_contra hn
    apply hv
    symm
    apply same (hx w ((mem w).mpr hw)) (hx v ((mem v).mpr hv'))
      (z := level a (x v) i - level a (x w) i)
    intro k hk
    have hk' : k ∈ I := Finset.mem_range.mpr (by omega)
    have hl := diff_mono a (x w) (x v) _ _ (hmin k hk')
    have hu := diff_mono a (x w) (x v) _ _ (hmax k hk')
    unfold c at hn
    omega
  have he : P i - P j - (c : ℝ) * ∑ v, f v = f w := by
    unfold P
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single w]
    · unfold c
      push_cast
      ring
    · intro v _ hv
      by_cases hv' : f v = 0
      · simp [hv']
      rw [← sub_mul, ← Int.cast_sub, isolate v hv hv', sub_self]
    · simp
  rw [ht, mul_zero, sub_zero] at he
  rw [← he]
  exact bound_diff hδ hP (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

/-- Probability of seeing a one in a single-site measurement of a normalized state. -/
def mass (x : (Fin n → Bool) → ℂ) (k : Fin n) : ℝ :=
  ∑ w, if w k then ‖x w‖ ^ 2 else 0

/-- Encode a superposition in the plane spanned by two columns. -/
def mix (p q : (Fin n → Bool) → ℂ) (c : Bool → ℂ) (w : Fin n → Bool) : ℂ :=
  c false * p w + c true * q w

theorem total_mass {p : (Fin n → Bool) → ℂ} (hp : overlap p p = 1) :
    ∑ w, ‖p w‖ ^ 2 = 1 := by
  apply Complex.ofReal_inj.mp
  simpa only [Complex.ofReal_sum, Complex.sq_norm, Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_one, overlap] using hp

variable {L : Type} [DecidableEq L] {V : L → (Fin n → Bool) → ℂ} {i j : L}

theorem mix_overlap (h : IsCode V) (hne : i ≠ j) (c d : Bool → ℂ) :
    overlap (mix (V i) (V j) c) (mix (V i) (V j) d) = overlap c d := by
  have he (w : Fin n → Bool) :
      conj (mix (V i) (V j) c w) * mix (V i) (V j) d w =
        conj (c false) * d false * (conj (V i w) * V i w) +
        conj (c false) * d true * (conj (V i w) * V j w) +
        conj (c true) * d false * (conj (V j w) * V i w) +
        conj (c true) * d true * (conj (V j w) * V j w) := by
    simp only [mix, map_add, map_mul]
    ring
  unfold IsCode overlap at h
  simp only [overlap, he, Finset.sum_add_distrib, ← Finset.mul_sum, h, hne, hne.symm,
    ite_false, ite_true, Fintype.sum_bool]
  ring

private theorem rotate (p q : (Fin n → Bool) → ℂ) (w : Fin n → Bool)
    (hp : 0 < ‖p w‖ ^ 2 + ‖q w‖ ^ 2) :
    ∃ U : Bool → Bool → ℂ, (∀ b c, overlap (U b) (U c) = if b = c then 1 else 0) ∧
      ‖mix p q (U false) w‖ ^ 2 - ‖mix p q (U true) w‖ ^ 2 = ‖p w‖ ^ 2 + ‖q w‖ ^ 2 := by
  let r := Real.sqrt (‖p w‖ ^ 2 + ‖q w‖ ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hsq : r ^ 2 = ‖p w‖ ^ 2 + ‖q w‖ ^ 2 := Real.sq_sqrt hp.le
  have hc := congrArg Complex.ofReal hsq
  simp only [Complex.ofReal_add, Complex.sq_norm, Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_pow] at hc
  let U (b c : Bool) : ℂ :=
    (if b then (if c then p w else -q w) else (if c then conj (q w) else conj (p w))) / r
  refine ⟨U, ?_, ?_⟩
  · intro b c
    cases b <;> cases c <;> simp [U, overlap] <;>
      field_simp <;> first | ring1 | linear_combination -hc
  have h₀ : mix p q (U false) w = r := by
    simp [mix, U]
    field_simp
    linear_combination -hc
  have h₁ : mix p q (U true) w = 0 := by
    simp [mix, U]
    ring
  rw [h₀, h₁, norm_zero, Complex.norm_of_nonneg hr.le, hsq]
  ring

private theorem heavy (h : IsCode V) (hV : ∀ l w, V l w ≠ 0 → Mechanical a w)
    (i j : L) :
    ∃ w, 2 ≤ ((n : ℝ) + 1) * (‖V i w‖ ^ 2 + ‖V j w‖ ^ 2) := by
  classical
  let m (w) := ‖V i w‖ ^ 2 + ‖V j w‖ ^ 2
  let T := Finset.univ.filter (Mechanical (n := n) a)
  have ht : T.card ≤ n + 1 := card_le T fun _ hw ↦ (Finset.mem_filter.mp hw).2
  obtain ⟨w, _, hw⟩ := Finset.univ.exists_max_image m Finset.univ_nonempty
  refine ⟨w, ?_⟩
  calc
    (2 : ℝ) = ∑ v, m v := by
      simp only [m, Finset.sum_add_distrib, total_mass (show overlap (V i) (V i) = 1 by
        simp [h i i]), total_mass (show overlap (V j) (V j) = 1 by simp [h j j])]
      norm_num
    _ = ∑ v ∈ T, m v := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v hv hv'
      have hz (l : L) : V l v = 0 := by_contra fun hn ↦
        hv' (Finset.mem_filter.mpr ⟨hv, hV l v hn⟩)
      simp [m, hz]
    _ ≤ T.card • m w := Finset.sum_le_card_nsmul T m _ fun v _ ↦ hw v (Finset.mem_univ _)
    _ ≤ _ := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by unfold m; positivity)

/-- Every specified logical coordinate plane admits an orthonormal basis
distinguished by one bit. The basis and bit may depend on the plane. -/
theorem leakage (h : IsCode V) (ha : a ∈ Icc (0 : ℝ) 1)
    (hV : ∀ l w, V l w ≠ 0 → Mechanical a w) (hne : i ≠ j) :
    ∃ (U : Bool → Bool → ℂ) (k : Fin n),
      (∀ b c, overlap (U b) (U c) = if b = c then 1 else 0) ∧
      2 / ((n : ℝ) * (n + 1)) ≤
        |mass (mix (V i) (V j) (U false)) k - mass (mix (V i) (V j) (U true)) k| := by
  classical
  obtain ⟨w, hw⟩ := heavy h hV i j
  have hm : 0 < ‖V i w‖ ^ 2 + ‖V j w‖ ^ 2 := pos_of_mul_pos_right
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hw) (by positivity)
  obtain ⟨U, hU, hrow⟩ := rotate _ _ w hm
  let W := mix (V i) (V j) ∘ U
  have hn (b) : overlap (W b) (W b) = 1 := by simp [W, mix_overlap h hne, hU]
  let f (v) := ‖W false v‖ ^ 2 - ‖W true v‖ ^ 2
  have hf (v) (hv : f v ≠ 0) : Mechanical a v := by
    by_contra hc
    have hz (l) : V l v = 0 := by_contra fun h' ↦ hc (hV l v h')
    exact hv (by simp [f, W, mix, hz])
  have ht : ∑ v, f v = 0 := by simp [f, Finset.sum_sub_distrib, total_mass (hn _)]
  let δ (k) := |mass (W false) k - mass (W true) k|
  have : Nontrivial L := ⟨i, j, hne⟩
  obtain ⟨k₀, _⟩ := exists_leak h ha hV
  obtain ⟨k, _, hk⟩ := Finset.univ.exists_max_image δ ⟨k₀, Finset.mem_univ _⟩
  have hs (l) : |∑ v, if v l then f v else 0| ≤ δ k := by
    apply le_trans _ (hk l (Finset.mem_univ _))
    unfold δ mass
    rw [← Finset.sum_sub_distrib]
    apply le_of_eq
    congr 1
    exact Finset.sum_congr rfl fun v _ ↦ by split <;> simp [f]
  have hb := weight_bound ha f hf ht (show 0 ≤ δ k from abs_nonneg _) hs w
  change |‖mix _ _ _ w‖ ^ 2 - ‖mix _ _ _ w‖ ^ 2| ≤ _ at hb
  rw [hrow, abs_of_pos hm] at hb
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le k.val).trans_lt k.isLt
  refine ⟨U, k, hU, (div_le_iff₀ (by positivity)).mpr ?_⟩
  apply hw.trans
  exact (mul_le_mul_of_nonneg_left hb (show 0 ≤ (n : ℝ) + 1 by positivity)).trans_eq
    (by change _ = δ k * _; ring)

end TDCSG.Tiling.FactorLeak

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.PatternSynthesisBasic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-! # Arithmetic progressions giving the full interval table -/

@[expose] public noncomputable section

open Set TDCSG.CriticalRadius TDCSG.CriticalRadius.Sturmian TDCSG.Physics TDCSG.Suspension

namespace TDCSG.Tiling.PatternSynthesis

variable {m k : ℕ} {a b : ℝ}

private theorem hit (ha : Irrational a) {l u : ℝ} (h : l < u) :
    ∃ (n : ℕ) (z : ℤ) (x : ℝ), x ∈ Ioo l u ∧ n * a = x + z := by
  have hd : DenseRange (fun n : ℕ ↦ n • (a : AddCircle (1 : ℝ))) := by
    rw [← denseRange_zsmul_iff_nsmul, AddCircle.denseRange_zsmul_coe_iff]
    simpa using ha
  have ho : IsOpenMap ((↑) : ℝ → AddCircle (1 : ℝ)) := QuotientAddGroup.isOpenMap_coe
  obtain ⟨n, x, hx, e⟩ := hd.exists_mem_open (ho _ isOpen_Ioo) ((nonempty_Ioo.mpr h).image _)
  change (x : AddCircle (1 : ℝ)) = n • (a : AddCircle (1 : ℝ)) at e
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul] at e
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := n * a - x)).mp
    (by rw [AddCircle.coe_sub, e, sub_self])
  rw [zsmul_eq_mul, mul_one] at hz
  exact ⟨n, z, x, hx, by linarith⟩

private theorem band {x : ℝ} {n : ℕ} {z : ℤ} (he : n * a = x + z)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ico 0 (2 - a)) :
    bit a 0 n = true ↔ 1 - a ≤ x ∧ x < 1 := by
  rcases ha with ⟨ha, ha'⟩
  rcases hx with ⟨hx, hx'⟩
  rw [bit, decide_eq_true_eq, Nat.cast_add, Nat.cast_one, add_mul, one_mul, zero_add, zero_add,
    he, add_right_comm x, Int.floor_add_intCast, Int.floor_add_intCast, add_sub_add_right_eq_sub]
  have hz {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) : ⌊y⌋ = 0 :=
    Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  have ho {y : ℝ} (hy : 1 ≤ y) (hy' : y < 2) : ⌊y⌋ = 1 :=
    Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  by_cases h : 1 - a ≤ x
  · rw [ho (show 1 ≤ x + a by linarith) (by linarith)]
    rcases lt_or_ge x 1 with e | e
    · simp [hz hx e, h, e]
    · simp [ho e (by linarith), e.not_gt]
  · rw [hz (show 0 ≤ x + a by linarith) (by linarith), hz hx (by linarith)]
    simp [h]

private def base (a b : ℝ) (i : Fin (2 * m)) : ℝ :=
  if i.val ≤ m then 1 - a + (i.val - 1 : ℝ) * b
  else 1 + (i.val - m - 1 : ℝ) * b

private theorem grid {u : ℝ} (hu : u ∈ Ico 0 b) (i j : ℕ) :
    0 ≤ (i - 1 : ℝ) * b + u - j * b ↔ j < i := by
  rcases hu with ⟨hu, hu'⟩
  rcases lt_or_ge j i with h | h
  · have hj : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    exact iff_of_true (by linarith [mul_le_mul_of_nonneg_right hj (hu.trans hu'.le)]) h
  · have hj : (i : ℝ) ≤ j := by exact_mod_cast h
    exact iff_of_false (by linarith [mul_le_mul_of_nonneg_right hj (hu.trans hu'.le)]) h.not_gt

private theorem slot (ha : a ∈ Ioo (0 : ℝ) 1) (hb : m * b ≤ min a (1 - a))
    {u : ℝ} (hu : u ∈ Ico 0 b) (i : Fin (2 * m)) (j : Fin m)
    {n : ℕ} {z : ℤ} (he : n * a = base a b i + u - j.val * b + z) :
    bit a 0 n = row i j := by
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hb
  have hp := hu.1.trans_lt hu.2
  have hj : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
  have hjb := mul_le_mul_of_nonneg_right hj hp.le
  have hj0 : 0 ≤ (j.val : ℝ) * b := by positivity
  have hi0 : 0 ≤ (i.val : ℝ) * b := by positivity
  have hgrid := grid hu i.val
  have h₀ := hu.1
  have h₃ := hu.2
  rw [Bool.eq_iff_iff, row_true]
  unfold base at he
  split at he
  next hi =>
    have hib := mul_le_mul_of_nonneg_right (show (i.val : ℝ) ≤ m by exact_mod_cast hi) hp.le
    rw [band he ha (by constructor <;> linarith), ← hgrid j.val]
    refine and_congr (by constructor <;> intro <;> linarith) ?_
    exact iff_of_true (by linarith) (by omega)
  next hi =>
    have hib := mul_le_mul_of_nonneg_right
      (show (m : ℝ) + 1 ≤ i.val by exact_mod_cast Nat.lt_of_not_le hi) hp.le
    have hi' := mul_le_mul_of_nonneg_right
      (show (i.val : ℝ) < 2 * m by exact_mod_cast i.isLt).le hp.le
    rw [band he ha (by constructor <;> linarith)]
    refine and_congr (iff_of_true (by linarith) (by omega)) ?_
    rw [← not_lt, ← hgrid (j.val + m), Nat.cast_add]
    constructor <;> intro <;> linarith

/-- The same stride works arbitrarily far along the zero-intercept word. -/
theorem irrational_table (ha : Irrational a) (ha' : a ∈ Ioo (0 : ℝ) 1) (hm : 0 < m) :
    ∃ k > 0, ∀ N : ℕ, ∃ s, (∀ i, N ≤ s i) ∧ Reads m k s (bit a 0) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let d := min a (1 - a) / m
  have hd : 0 < d := div_pos (lt_min ha'.1 (sub_pos.mpr ha'.2)) hm'
  have hd' : d < 1 := by
    unfold d
    rw [div_lt_iff₀ hm', one_mul]
    exact lt_of_lt_of_le ((min_le_left _ _).trans_lt ha'.2) (by exact_mod_cast hm)
  obtain ⟨k, p, x, ⟨hx, hx'⟩, hk⟩ := hit ha (show 1 - d < 1 by linarith)
  have hk' : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul] at hk
    have h₁ : (-1 : ℝ) < p := by linarith
    have h₂ : (p : ℝ) < 0 := by linarith
    have : -1 < p := by exact_mod_cast h₁
    have : p < 0 := by exact_mod_cast h₂
    omega
  let b := 1 - x
  have hb : 0 < b := sub_pos.mpr hx'
  have hb' : m * b ≤ min a (1 - a) := by
    rw [mul_comm]
    exact (le_div_iff₀ hm').mp (show b ≤ d by unfold b; linarith)
  refine ⟨k, hk', fun N ↦ ?_⟩
  choose s z y hy hs using fun i : Fin (2 * m) ↦ hit ha
    (show base a b i - N * a < base a b i - N * a + b by linarith)
  refine ⟨fun i ↦ N + s i, fun i ↦ Nat.le_add_right _ _, fun i j ↦ ?_⟩
  apply slot ha' hb' (u := y i - (base a b i - N * a)) _ i j
    (z := z i + j.val * (p + 1))
  · push_cast
    rw [add_mul, add_mul, hs, mul_assoc, hk]
    unfold b
    ring
  · constructor <;> linarith [(hy i).1, (hy i).2]

/-- The actual fivefold return record contains the full language on one progression. -/
theorem fivefold (hm : 0 < m) :
    ∃ k > 0, language alpha (fun j : Fin m ↦ j.val * k) = Finset.univ.image row ∧
      ∀ N : ℕ, ∃ s, (∀ i, N ≤ s i) ∧ Reads m k s (Fibonacci.record 0) := by
  obtain ⟨k, hk, h⟩ := irrational_table alpha_irrational alpha_mem_Ioo hm
  obtain ⟨s, -, hs⟩ := h 0
  refine ⟨k, hk, hs.exhaust hm, fun N ↦ ?_⟩
  obtain ⟨t, ht, he⟩ := h N
  refine ⟨t, ht, fun i j ↦ ?_⟩
  rw [← he i j, Bool.eq_iff_iff, Fibonacci.record_eq (by norm_num : (0 : ℝ) ∈ Ico 0 1),
    Fibonacci.lower, bit, decide_eq_true_eq, Int.cast_natCast, Nat.cast_add_one]

/-- The rational comparison changes with the size of the experiment. -/
def slope (m : ℕ) : ℝ := m / (2 * (m : ℝ) + 1)

/-- Starting times on the periodic comparison word. -/
def start (i : Fin (2 * m)) : ℕ := 2 * (2 * m + 1) + 1 - 2 * i.val

theorem periodic (m : ℕ) : Function.Periodic (bit (slope m) 0) (2 * m + 1) := by
  have he : (↑(2 * m + 1 : ℕ) : ℝ) * slope m = (↑(m : ℤ) : ℝ) := by
    unfold slope
    push_cast
    field_simp
  intro n
  rw [Nat.add_comm, bit_shift, zero_add, he]
  simp only [bit, zero_add, add_comm (↑(m : ℤ) : ℝ), Int.floor_add_intCast,
    add_sub_add_right_eq_sub]

/-- At stride two the rational comparison hits the left endpoints of the same slots. -/
theorem periodic_table (hm : 0 < m) : Reads m 2 start (bit (slope m) 0) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let b : ℝ := 1 / (2 * (m : ℝ) + 1)
  have hb : 0 < b := by unfold b; positivity
  have ha : slope m ∈ Ioo (0 : ℝ) 1 := by
    unfold slope
    exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩
  have he : m * b ≤ min (slope m) (1 - slope m) := by
    unfold b slope
    apply le_min <;> field_simp <;> linarith
  intro i j
  refine slot ha he (show (0 : ℝ) ∈ Ico 0 b from ⟨le_rfl, hb⟩) i j
    (z := 2 * (m : ℤ) - i.val + j.val) ?_
  unfold base start slope b
  rw [Nat.cast_add, Nat.cast_sub (by omega)]
  push_cast
  split <;> field_simp <;> ring

end TDCSG.Tiling.PatternSynthesis

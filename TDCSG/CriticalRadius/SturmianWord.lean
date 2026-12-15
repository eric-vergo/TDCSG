/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.SturmianFlip
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Interchanges in one-sided mechanical words

A finite window around a single integer crossing has two realizations.
Other floors in the window are locally constant by irrationality.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.Sturmian

open Set

noncomputable section

/-- The lower mechanical word, using `true` for a unit increase. -/
def bit (a x : ℝ) (i : ℕ) : Bool :=
  decide (⌊x + (↑(i + 1 : ℕ) : ℝ) * a⌋ - ⌊x + i * a⌋ = 1)

private theorem shift (a x : ℝ) (i k : ℕ) :
    bit a x (i + k) = bit a (x + i * a) k := by
  simp only [bit, Nat.cast_add, Nat.cast_one, add_mul, add_assoc]

private theorem periodic (a x : ℝ) (z : ℤ) (i : ℕ) : bit a (x + z) i = bit a x i := by
  simp only [bit, add_right_comm x (z : ℝ), Int.floor_add_intCast, add_sub_add_right_eq_sub]

private theorem hit {a : ℝ} (ha : Irrational a) (x b d : ℝ) (hd : 0 < d) :
    ∃ (i : ℕ) (z : ℤ) (u : ℝ), 0 < u ∧ u < d ∧ x + i * a = b + u + z := by
  have hdense : DenseRange (fun k : ℕ ↦ k • (a : AddCircle (1 : ℝ))) := by
    rw [← denseRange_zsmul_iff_nsmul, AddCircle.denseRange_zsmul_coe_iff]
    simpa using ha
  have ho : IsOpenMap ((↑) : ℝ → AddCircle (1 : ℝ)) := QuotientAddGroup.isOpenMap_coe
  obtain ⟨i, t, ht, he⟩ := hdense.exists_mem_open (ho _ (isOpen_Ioo (a := b - x)
    (b := b - x + d))) ((nonempty_Ioo.mpr (by linarith)).image _)
  change (t : AddCircle (1 : ℝ)) = i • (a : AddCircle (1 : ℝ)) at he
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul] at he
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := i * a - t)).mp
    (by rw [AddCircle.coe_sub, he, sub_self])
  rw [zsmul_eq_mul, mul_one] at hz
  exact ⟨i, z, t - (b - x), by linarith [ht.1], by linarith [ht.2], by linarith⟩

private theorem stable (a x : ℝ) (n : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ u : ℝ, -d < u → u < d → ∀ k ≤ n,
      ⌊x + u + k * a⌋ = ⌊x + k * a⌋ -
        if x + k * a = ↑⌊x + k * a⌋ ∧ u < 0 then 1 else 0 := by
  have localStep (y : ℝ) : ∃ d : ℝ, 0 < d ∧ ∀ u : ℝ, -d < u → u < d →
      ⌊y + u⌋ = ⌊y⌋ - if y = ↑⌊y⌋ ∧ u < 0 then 1 else 0 := by
    rcases (Int.floor_le y).eq_or_lt with h | h
    · refine ⟨1, one_pos, fun u hu hu' ↦ ?_⟩
      split_ifs with he
      · rw [Int.floor_eq_iff, Int.cast_sub, Int.cast_one]
        constructor <;> linarith [he.2]
      · rw [sub_zero, Int.floor_eq_iff]
        constructor <;> linarith [not_lt.mp fun h' ↦ he ⟨h.symm, h'⟩]
    · refine ⟨min (y - ⌊y⌋) (↑⌊y⌋ + 1 - y),
        lt_min (by linarith) (by linarith [Int.lt_floor_add_one y]), fun u hu hu' ↦ ?_⟩
      rw [ite_eq_right (fun he ↦ h.ne' he.1), sub_zero, Int.floor_eq_iff]
      constructor <;> linarith [min_le_left (y - ↑⌊y⌋) (↑⌊y⌋ + 1 - y),
        min_le_right (y - ↑⌊y⌋) (↑⌊y⌋ + 1 - y)]
  induction n with
  | zero =>
    obtain ⟨d, hd, H⟩ := localStep x
    exact ⟨d, hd, fun u hu hu' k hk ↦ by simpa [Nat.eq_zero_of_le_zero hk] using H u hu hu'⟩
  | succ n ih =>
    obtain ⟨d, hd, H⟩ := ih
    obtain ⟨e, he, G⟩ := localStep (x + ↑(n + 1 : ℕ) * a)
    refine ⟨min d e, lt_min hd he, fun u hu hu' k hk ↦ ?_⟩
    rcases hk.eq_or_lt with rfl | hk
    · rw [add_right_comm x u]
      exact G u (by linarith [min_le_right d e]) (hu'.trans_le (min_le_right d e))
    · exact H u (by linarith [min_le_left d e]) (hu'.trans_le (min_le_left d e)) k (by omega)

private theorem window {b : ℝ} (hb : Irrational b) (a x y : ℝ) (n : ℕ) :
    ∃ i : ℕ, ∀ k < n, bit a (x + i * b) k = bit a y k := by
  obtain ⟨d, hd, H⟩ := stable a y n
  obtain ⟨i, z, u, hu, hu', e⟩ := hit hb x y d hd
  refine ⟨i, fun k hk ↦ ?_⟩
  have G := H u (by linarith) hu'
  rw [e, periodic, bit, bit, G _ hk, G _ hk.le]
  simp [hu.not_gt]

private theorem interchange {a y : ℝ} (ha : Irrational a) (hp : 0 < a) (ho : a < 1)
    (t N : ℕ) (ht : t + 2 ≤ N) (hy : y = -(↑t + 1) * a) :
    ∃ y' : ℝ, (∀ k < N, k ≠ t → k ≠ t + 1 → bit a y k = bit a y' k) ∧
      bit a y t = true ∧ bit a y (t + 1) = false ∧
      bit a y' t = false ∧ bit a y' (t + 1) = true := by
  obtain ⟨d, hd, h⟩ := stable a y N
  let u := -d / 2
  have hu : u < 0 := by unfold u; linarith
  have H := h u (by unfold u; linarith) (by linarith)
  have eq (k : ℕ) (hk : k ≤ N) (hne : k ≠ t + 1) :
      ⌊y + u + k * a⌋ = ⌊y + k * a⌋ := by
    have hi := ha.intCast_mul (m := (k : ℤ) - (t + 1)) (by omega)
    have hi' : Irrational (y + k * a) := by
      convert hi using 1
      rw [hy]
      push_cast
      ring
    rw [H k hk, ite_eq_right (fun he ↦ hi'.ne_int _ he.1), sub_zero]
  refine ⟨y + u, fun k hk h₁ h₂ ↦ ?_, ?_⟩
  · rw [bit, bit, eq (k + 1) hk (by omega), eq k hk.le h₂]
  have h₀ : ⌊y + t * a⌋ = -1 := by
    rw [Int.floor_eq_iff, hy]
    push_cast
    constructor <;> linarith
  have h₁ : y + ↑(t + 1 : ℕ) * a = 0 := by rw [hy]; push_cast; ring
  have h₂ : ⌊y + ↑(t + 1 + 1 : ℕ) * a⌋ = 0 := by
    rw [Int.floor_eq_iff, hy]
    push_cast
    constructor <;> linarith
  simp only [bit, eq t (by omega) (by omega), eq (t + 1 + 1) ht (by omega),
    H (t + 1) (by omega), h₀, h₁, h₂]
  norm_num [hu]

/-- All lower irrational mechanical words have interchanges around every factor,
including intercepts where one of the original floors is at a jump. -/
theorem flippable_bit {a : ℝ} (ha : Irrational a) (hp : 0 < a) (ho : a < 1) (x : ℝ) :
    Flippable (bit a x) := by
  intro i n
  obtain ⟨p, H⟩ := window ha.neg a (-(↑n + 1) * a) (x + i * a) n
  obtain ⟨q, G⟩ := window ha a a (x + i * a) n
  let t := n + p
  let h := t + 2 + q
  let y := -(↑t + 1) * a
  have hb : n ≤ t := by unfold t; omega
  have he : t + 2 ≤ h := by unfold h; omega
  have hleft : y = -(↑n + 1) * a + p * -a := by unfold y t; push_cast; ring
  have hright : y + h * a = a + q * a := by unfold y h; push_cast; ring
  obtain ⟨y', eq, e₁, e₂, e₃, e₄⟩ := interchange ha hp ho t (h + n) (by omega) (y := y) rfl
  obtain ⟨j, hj⟩ := window ha a x y (h + n)
  obtain ⟨l, hl⟩ := window ha a x y' (h + n)
  have J (k) (hk : k < h + n) : bit a x (j + k) = bit a y k :=
    (shift _ _ _ _).trans (hj k hk)
  have L (k) (hk : k < h + n) : bit a x (l + k) = bit a y' k :=
    (shift _ _ _ _).trans (hl k hk)
  refine ⟨j, l, t, h, hb, he, ?_, ?_, (J t (by omega)).trans e₁,
    (J (t + 1) (by omega)).trans e₂, (L t (by omega)).trans e₃,
    (L (t + 1) (by omega)).trans e₄⟩
  · intro k hk
    rw [J k (by omega), J (h + k) (by omega), shift a y h, hright, G k hk,
      hleft, H k hk, shift a x i]
    exact ⟨rfl, rfl⟩
  · intro k hk h₁ h₂
    rw [J k hk, L k hk, eq k hk h₁ h₂]

/-- Interchanging the labels preserves the hypothesis. -/
theorem Flippable.complement {s : ℕ → Bool} (f : Flippable s) :
    Flippable (fun i ↦ !(s i)) := by
  intro i n
  obtain ⟨j, l, t, h, g⟩ := f i n
  have hb := g.before
  have he := g.after
  refine ⟨l, j, t, h, hb, he, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    simp only [← g.common k (by omega) (by omega) (by omega),
      ← g.common (h + k) (by omega) (by omega) (by omega), (g.copies k hk).1,
      (g.copies k hk).2, and_self]
  · exact fun k hk ht ht' ↦ congrArg Bool.not (g.common k hk ht ht').symm
  · simp [g.first']
  · simp [g.second']
  · simp [g.first]
  · simp [g.second]

private theorem binary {a : ℝ} (hp : 0 < a) (ho : a < 1) (x : ℝ) (i : ℕ) :
    let m := ⌊x + (↑(i + 1 : ℕ) : ℝ) * a⌋ - ⌊x + i * a⌋
    m = 0 ∨ m = 1 := by
  have H := Int.floor_mono (show x + i * a ≤ x + ↑(i + 1 : ℕ) * a by push_cast; linarith)
  have G := Int.floor_mono (show x + ↑(i + 1 : ℕ) * a ≤ x + i * a + 1 by push_cast; linarith)
  rw [Int.floor_add_one] at G
  omega

/-- The convention using ceilings is covered even at exact ties. -/
theorem flippable_upper {a : ℝ} (ha : Irrational a) (hp : 0 < a) (ho : a < 1) (x : ℝ) :
    Flippable (fun i ↦ decide (⌈x + (↑(i + 1 : ℕ) : ℝ) * a⌉ - ⌈x + i * a⌉ = 1)) := by
  have hi : Irrational (1 - a) := by simpa using ha.ratCast_sub 1
  have h₁ : 0 < 1 - a := by linarith
  have h₂ : 1 - a < 1 := by linarith
  convert (flippable_bit hi h₁ h₂ (-x)).complement using 1
  funext i
  have e (k : ℕ) : ⌊-x + k * (1 - a)⌋ = k + -⌈x + k * a⌉ := by
    rw [show -x + k * (1 - a) = k + -(x + k * a) by ring,
      Int.floor_natCast_add, Int.floor_neg]
  have H := binary h₁ h₂ (-x) i
  simp only [bit, e] at H ⊢
  push_cast at H ⊢
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- Commuting translation control. The same word keeps the entire real walk
in the unit interval when the two increments are `a` and `a - 1`. -/
theorem translation_walk {a : ℝ} (hp : 0 < a) (ho : a < 1) (x : ℝ) :
    ∃ z : ℕ → ℝ, (∀ i, z i ∈ Ico (0 : ℝ) 1) ∧
      ∀ i, z (i + 1) = z i + if bit a x i then a - 1 else a := by
  refine ⟨fun i ↦ Int.fract (x + i * a), fun _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
    fun i ↦ ?_⟩
  rcases binary hp ho x i with h | h
  · simp only [Int.fract, bit, h, Int.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [sub_eq_zero.mp h]
    push_cast
    ring
  · simp only [Int.fract, bit, h, decide_true, ↓reduceIte]
    rw [sub_eq_iff_eq_add.mp h]
    push_cast
    ring

end

end TDCSG.CriticalRadius.Sturmian

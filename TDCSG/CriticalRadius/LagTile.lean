/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TDCSG.ForMathlib.LagDisplacements
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Lag displacements of a tile sequence

Reducing the multiples of a tile displacement by the two sides gives an injective sequence
when the displacement has infinite order modulo the integer span of the sides. At each lag,
the two integer carries give at most four possible displacements. Bounded lag counts and
infinite range also persist when each term is replaced by a block of finite offsets.
-/

@[expose] public section

open Set
open scoped Pointwise

namespace TDCSG.CriticalRadius

/-- The successive multiples of `d`, reduced by the integer parts of their two coordinates. -/
noncomputable def lagTile (v w d : ℂ) (α β : ℝ) (i : ℕ) : ℂ :=
  i • d - ⌊(i : ℝ) * α⌋ • v - ⌊(i : ℝ) * β⌋ • w

/-- The reduced multiples are distinct when `d` has infinite order modulo the integer span
of the sides. -/
theorem lagTile_injective {v w d : ℂ} {α β : ℝ}
    (hne : ∀ k : ℕ, 0 < k → ∀ i j : ℤ, k • d ≠ i • v + j • w) :
    Function.Injective (lagTile v w d α β) := by
  have hmultiple (i : ℕ) :
      i • d = lagTile v w d α β i + ⌊(i : ℝ) * α⌋ • v + ⌊(i : ℝ) * β⌋ • w := by
    unfold lagTile
    abel
  apply Function.Injective.of_lt_imp_ne
  intro i j hij heq
  apply hne (j - i) (Nat.sub_pos_of_lt hij) (⌊(j : ℝ) * α⌋ - ⌊(i : ℝ) * α⌋)
    (⌊(j : ℝ) * β⌋ - ⌊(i : ℝ) * β⌋)
  rw [sub_nsmul _ hij.le, hmultiple j, hmultiple i, heq, sub_zsmul, sub_zsmul]
  abel

private theorem exists_floor_mul_add_carry (t : ℝ) (i j : ℕ) :
    ∃ m ∈ ({0, 1} : Set ℤ),
      ⌊((i + j : ℕ) : ℝ) * t⌋ = ⌊(i : ℝ) * t⌋ + ⌊(j : ℝ) * t⌋ + m := by
  rw [Nat.cast_add, add_mul]
  rcases Int.floor_add_eq_or ((i : ℝ) * t) ((j : ℝ) * t) with h | h
  · exact ⟨0, by simp, by simpa only [add_zero] using h⟩
  · exact ⟨1, by simp, h⟩

/-- At any fixed lag, the floor differences give at most four tile displacements. -/
theorem lagDisplacements_lagTile (v w d : ℂ) (α β : ℝ) (j : ℕ) :
    (lagDisplacements (lagTile v w d α β) j).Finite ∧
      (lagDisplacements (lagTile v w d α β) j).ncard ≤ 4 := by
  let S : Set ℤ := {0, 1}
  let f (p : ℤ × ℤ) : ℂ := lagTile v w d α β j - p.1 • v - p.2 • w
  have hS : S.Finite := by simp [S]
  have hT : (f '' (S ×ˢ S)).Finite := (hS.prod hS).image f
  have hsub : lagDisplacements (lagTile v w d α β) j ⊆ f '' (S ×ˢ S) := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨m, hm, hα⟩ := exists_floor_mul_add_carry α i j
    obtain ⟨n, hn, hβ⟩ := exists_floor_mul_add_carry β i j
    refine ⟨(m, n), ⟨hm, hn⟩, ?_⟩
    simp only [f, lagTile, add_nsmul, hα, hβ, add_zsmul]
    abel
  refine ⟨hT.subset hsub, (ncard_le_ncard hsub hT).trans ?_⟩
  have hcard : S.ncard = 2 := ncard_pair zero_ne_one
  calc
    (f '' (S ×ˢ S)).ncard ≤ (S ×ˢ S).ncard := ncard_image_le (hS.prod hS)
    _ = 4 := by rw [ncard_prod, hcard]

private theorem lagTile_eq_smul {v w d : ℂ} {α β : ℝ} (hd : d = α • v + β • w) (i : ℕ) :
    lagTile v w d α β i = Int.fract ((i : ℝ) * α) • v + Int.fract ((i : ℝ) * β) • w := by
  simp only [lagTile, hd, Int.fract, ← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ,
    smul_add, mul_smul, sub_smul]
  abel

private theorem fract_succ_sub_eq_zero_or_neg_one {t : ℝ} (ht : t ∈ Icc 0 1) (i : ℕ) :
    let a := Int.fract ((i : ℝ) * t) + t
    Int.fract (((i + 1 : ℕ) : ℝ) * t) - a = 0 ∨
      Int.fract (((i + 1 : ℕ) : ℝ) * t) - a = -1 := by
  let a := Int.fract ((i : ℝ) * t) + t
  have ha : Int.fract (((i + 1 : ℕ) : ℝ) * t) = Int.fract a := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    dsimp only [a]
    rw [← Int.self_sub_floor ((i : ℝ) * t), sub_add_eq_add_sub, Int.fract_sub_intCast]
  have hnonneg : 0 ≤ ⌊a⌋ := Int.floor_nonneg.mpr (add_nonneg (Int.fract_nonneg _) ht.1)
  have hlt : a < 2 := by
    dsimp only [a]
    linarith only [Int.fract_lt_one ((i : ℝ) * t), ht.2]
  have hfloor_lt : ⌊a⌋ < 2 := Int.floor_lt.mpr (by exact_mod_cast hlt)
  have hfloor : ⌊a⌋ = 0 ∨ ⌊a⌋ = 1 := by omega
  change Int.fract (((i + 1 : ℕ) : ℝ) * t) - a = 0 ∨
    Int.fract (((i + 1 : ℕ) : ℝ) * t) - a = -1
  rw [ha, Int.fract, sub_sub_cancel_left]
  rcases hfloor with h | h <;> simp [h]

/-- Each tile step adds `d` and then subtracts each side at most once. The initial,
intermediate and final positions have both coordinates in `[0, 2]`. -/
theorem exists_lagTile_step {v w d : ℂ} {α β : ℝ} (hα : α ∈ Icc 0 1) (hβ : β ∈ Icc 0 1)
    (hd : d = α • v + β • w) (i : ℕ) :
    ∃ g₁ g₂ : ℂ, (g₁ = 0 ∨ g₁ = -v) ∧ (g₂ = 0 ∨ g₂ = -w) ∧
      lagTile v w d α β (i + 1) = lagTile v w d α β i + d + g₁ + g₂ ∧
      ∀ z ∈ ({lagTile v w d α β i, lagTile v w d α β i + d,
        lagTile v w d α β i + d + g₁, lagTile v w d α β (i + 1)} : Set ℂ),
        ∃ s ∈ Icc (0 : ℝ) 2, ∃ t ∈ Icc (0 : ℝ) 2, z = s • v + t • w := by
  let s (j : ℕ) := Int.fract ((j : ℝ) * α)
  let t (j : ℕ) := Int.fract ((j : ℝ) * β)
  let g₁ := (s (i + 1) - (s i + α)) • v
  let g₂ := (t (i + 1) - (t i + β)) • w
  have hcorrection {a : ℝ} (ha : a = 0 ∨ a = -1) (u : ℂ) : a • u = 0 ∨ a • u = -u := by
    rcases ha with rfl | rfl <;> simp
  have hcoord (j : ℕ) : lagTile v w d α β j = s j • v + t j • w := lagTile_eq_smul hd j
  have hadd : lagTile v w d α β i + d = (s i + α) • v + (t i + β) • w := by
    rw [hcoord, hd, add_smul, add_smul]
    abel
  have hsub : lagTile v w d α β i + d + g₁ = s (i + 1) • v + (t i + β) • w := by
    rw [hadd]
    dsimp only [g₁]
    rw [sub_smul]
    abel
  refine ⟨g₁, g₂, hcorrection (fract_succ_sub_eq_zero_or_neg_one hα i) v,
    hcorrection (fract_succ_sub_eq_zero_or_neg_one hβ i) w, ?_, ?_⟩
  · rw [hsub, hcoord]
    dsimp only [g₂]
    rw [sub_smul]
    abel
  · have hfract (x : ℝ) : Int.fract x ∈ Icc 0 2 :=
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le.trans (by norm_num)⟩
    have hfract_add (x : ℝ) {y : ℝ} (hy : y ∈ Icc 0 1) : Int.fract x + y ∈ Icc 0 2 :=
      ⟨add_nonneg (Int.fract_nonneg _) hy.1, by linarith only [Int.fract_lt_one x, hy.2]⟩
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨s i, hfract _, t i, hfract _, hcoord i⟩
    · exact ⟨s i + α, hfract_add _ hα, t i + β, hfract_add _ hβ, hadd⟩
    · exact ⟨s (i + 1), hfract _, t i + β, hfract_add _ hβ, hsub⟩
    · exact ⟨s (i + 1), hfract _, t (i + 1), hfract _, hcoord (i + 1)⟩

/-- Replacing each term of an injective sequence by a fixed positive number of terms
at offsets from a finite set preserves infinite range and bounded lag counts. -/
theorem infinite_range_and_hasBoundedLagDisplacements_of_block_offsets {G : Type*}
    [AddCommGroup G] {a z : ℕ → G} {L : ℕ} {F : Set G} (hL : 0 < L) (hF : F.Finite)
    (hinj : Function.Injective z) (hbound : HasBoundedLagDisplacements z)
    (hoffset : ∀ i, a i - z (i / L) ∈ F) :
    (range a).Infinite ∧ HasBoundedLagDisplacements a := by
  constructor
  · have hsub : range z ⊆ range a - F := by
      rintro _ ⟨i, rfl⟩
      have hdiv : i * L / L = i := Nat.mul_div_cancel _ hL
      refine mem_sub.mpr ⟨a (i * L), mem_range_self _, a (i * L) - z i, ?_, by abel⟩
      simpa only [hdiv] using hoffset (i * L)
    exact fun hfinite ↦ infinite_range_of_injective hinj ((hfinite.sub hF).subset hsub)
  · obtain ⟨C, hC⟩ := hbound
    refine ⟨2 * C * (F - F).ncard, fun j ↦ ?_⟩
    let U := lagDisplacements z (j / L) ∪ lagDisplacements z (j / L + 1)
    have hU : U.Finite := (hC _).1.union (hC _).1
    have hD := hU.add (hF.sub hF)
    have hsub : lagDisplacements a j ⊆ U + (F - F) := by
      rintro _ ⟨i, rfl⟩
      have hdisplacement : z ((i + j) / L) - z (i / L) ∈ U := by
        dsimp only [U]
        rw [Nat.add_div hL]
        split
        · exact Or.inr ⟨i / L, by rw [Nat.add_assoc]⟩
        · exact Or.inl ⟨i / L, by rw [Nat.add_zero]⟩
      exact mem_add.mpr ⟨_, hdisplacement, _,
        mem_sub.mpr ⟨_, hoffset (i + j), _, hoffset i, rfl⟩, by abel_nf⟩
    have hcount : U.ncard ≤ 2 * C := calc
      _ ≤ (lagDisplacements z (j / L)).ncard + (lagDisplacements z (j / L + 1)).ncard :=
        ncard_union_le _ _
      _ ≤ 2 * C := by simpa only [two_mul] using Nat.add_le_add (hC (j / L)).2 (hC _).2
    refine ⟨hD.subset hsub, (ncard_le_ncard hsub hD).trans ?_⟩
    exact (ncard_image2_le hU (hF.sub hF)).trans (Nat.mul_le_mul_right _ hcount)

end TDCSG.CriticalRadius

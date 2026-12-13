/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.Origami
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Packing arbitrarily many squares in a rotation

For a fixed number d of squares and an irrational τ, there are a positive
scale L, irrational speed s and a bound B such that every square gluing
on d labels is realized on the same intervals L(j + [0,1)) by between
one and B forward steps of the rotation by τ.
-/

@[expose] public section

open Set

namespace TDCSG.Suspension.Origami

variable {d : ℕ} {τ L : ℝ}

/-- Place all bottom edges consecutively, each with length L. -/
noncomputable def pack (L : ℝ) (p : State d) : ℝ := L * (p.1.val + p.2.val)

theorem pack_injective (hL : 0 < L) : Function.Injective (pack (d := d) L) := by
  intro p q h
  have he := mul_left_cancel₀ hL.ne' h
  have hi := congrArg Int.floor he
  rw [Int.floor_natCast_add, Int.floor_natCast_add, Int.floor_eq_zero_iff.mpr p.2.property,
    Int.floor_eq_zero_iff.mpr q.2.property, add_zero, add_zero] at hi
  have hj : p.1.val = q.1.val := by exact_mod_cast hi
  rw [hj] at he
  exact Prod.ext (Fin.ext hj) (Subtype.ext (add_left_cancel he))

theorem pack_mem (hL : L ∈ Ioo 0 (1 / (d + 1 : ℝ))) (p : State d) :
    pack L p ∈ Ico 0 1 := by
  have hj : (p.1.val : ℝ) < d := by exact_mod_cast p.1.isLt
  refine ⟨mul_nonneg hL.1.le (add_nonneg (Nat.cast_nonneg _) p.2.property.1), ?_⟩
  exact (mul_lt_mul_of_pos_left (by linarith [p.2.property.2] : p.1.val + p.2.val < d + 1)
    hL.1).trans ((lt_div_iff₀ (by positivity : (0 : ℝ) < d + 1)).mp hL.2)

private theorem small_multiple (d : ℕ) (hτ : Irrational τ) :
    ∃ k : ℕ, 0 < k ∧ Int.fract (k * τ) ∈ Ioo 0 (1 / (d + 1 : ℝ)) := by
  let : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hd : DenseRange (fun k : ℕ ↦ k • (τ : AddCircle (1 : ℝ))) := by
    rw [← denseRange_zsmul_iff_nsmul, AddCircle.denseRange_zsmul_coe_iff]
    simpa using hτ
  have ho : IsOpenMap ((↑) : ℝ → AddCircle (1 : ℝ)) := QuotientAddGroup.isOpenMap_coe
  have hpos : (0 : ℝ) < 1 / (d + 1 : ℝ) := by positivity
  obtain ⟨k, x, hx, he⟩ := hd.exists_mem_open (ho _ isOpen_Ioo)
    ((nonempty_Ioo.mpr hpos).image _)
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, ← AddCircle.coe_fract (k * τ)] at he
  have he' : x = Int.fract (k * τ) := by
    apply AddCircle.injOn_coe_Ico 1 0 _ _ he
    · rw [zero_add]
      exact ⟨hx.1.le, hx.2.trans_le (div_le_self zero_le_one (by simp))⟩
    · rw [zero_add]
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  subst x
  refine ⟨k, Nat.pos_of_ne_zero ?_, hx⟩
  rintro rfl
  simp at hx

/-- The packed coordinate of the next state is reached with a uniformly bounded
positive number of forward moves. The bound and speed work for every gluing. -/
theorem pack_rotation (d : ℕ) (hτ : Irrational τ) :
    ∃ (L s : ℝ) (B : ℕ), L ∈ Ioo 0 (1 / (d + 1 : ℝ)) ∧
      Irrational s ∧ s ∈ Ioo 0 1 ∧
      ∀ (O : Origami d) (p : State d), ∃ b ∈ Icc 1 B,
        Int.fract (pack L p + b * τ) = pack L (O.step s p) := by
  obtain ⟨k, hk, hL⟩ := small_multiple d hτ
  let L := Int.fract (k * τ)
  have hi : Irrational L := (hτ.natCast_mul hk.ne').sub_intCast _
  let N := ⌊L⁻¹⌋ + 1
  let s : ℝ := N - L⁻¹
  have hs : s ∈ Ioo 0 1 := by
    have hlt := lt_of_le_of_ne (Int.floor_le L⁻¹) (hi.inv.ne_int _).symm
    dsimp [s, N]
    push_cast
    constructor <;> linarith [Int.lt_floor_add_one L⁻¹]
  have hN : (d : ℤ) < N := by
    have h : (d : ℝ) + 1 < L⁻¹ := by
      rw [← one_div, lt_div_iff₀ hL.1, mul_comm]
      exact (lt_div_iff₀ (by positivity : (0 : ℝ) < d + 1)).mp hL.2
    have h' : (d : ℝ) < N := by
      simp only [N, Int.cast_add, Int.cast_one]
      linarith [Int.lt_floor_add_one L⁻¹]
    exact_mod_cast h'
  refine ⟨L, s, (N + d).toNat * k, hL, hi.inv.intCast_sub N, hs, ?_⟩
  intro O p
  let q := O.step s p
  let f := ⌊p.2.val + s⌋
  have hf : 0 ≤ f := Int.floor_nonneg.mpr (add_nonneg p.2.property.1 hs.1.le)
  have hf' : f < 2 := Int.floor_lt.mpr (by push_cast; linarith [p.2.property.2, hs.2])
  let m : ℤ := N + q.1.val - p.1.val - f
  have hm : 0 < m := by unfold m; omega
  have hm' : m ≤ N + d := by unfold m; omega
  refine ⟨m.toNat * k,
    ⟨Nat.mul_pos (by omega) hk, Nat.mul_le_mul_right _ (Int.toNat_le_toNat hm')⟩,
    ?_⟩
  have he : pack L p + (m : ℝ) * L = pack L q + 1 := by
    have hq : q.2.val = p.2.val + s - f := rfl
    rw [pack, pack, hq]
    unfold m s
    push_cast
    linear_combination mul_inv_cancel₀ (show L ≠ 0 from hL.1.ne')
  have he' : pack L p + (↑(m.toNat * k) : ℝ) * τ =
      pack L q + 1 + (↑(m * ⌊k * τ⌋) : ℝ) := by
    rw [← he, Nat.cast_mul, ← Int.cast_natCast m.toNat, Int.toNat_of_nonneg hm.le, Int.cast_mul]
    unfold L Int.fract
    ring
  rw [he', Int.fract_add_intCast, Int.fract_add_one, Int.fract_eq_self.mpr (pack_mem hL q)]

end TDCSG.Suspension.Origami
end

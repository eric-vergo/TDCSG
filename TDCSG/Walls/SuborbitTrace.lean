/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SuborbitBasic
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A trace bound for codes on finitely many sites

A stabilizer average singles out one site. Its other blocks are weighted
outer products of indicators. Equality in the trace bound would put every
indicator of the complement of a single site in the code.
-/

public section

open Matrix
open scoped ComplexOrder

namespace TDCSG.Suborbit

variable {X : Type*} {k d n : ℕ} {G : Subgroup (Equiv.Perm X)} {f : Fin k ↪ X}
    {C : Matrix (Fin k) (Fin d) ℂ}

/-- Scalar compression extends to all linear combinations of the restricted errors. -/
theorem KL.scalar_of_mem_span (h : KL G f C) {A : Matrix (Fin k) (Fin k) ℂ}
    (hA : A ∈ Submodule.span ℂ (Set.range fun g : G ↦ kernel f g.val)) :
    ∃ z : ℂ, Cᴴ * A * C = z • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  induction hA using Submodule.span_induction with
  | mem _ hg =>
    obtain ⟨g, rfl⟩ := hg
    exact h.2 g
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := jh
    exact ⟨a + b, by rw [Matrix.mul_add, Matrix.add_mul, ha, hb, add_smul]⟩
  | smul a _ _ ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨a * b, by rw [Matrix.mul_smul, Matrix.smul_mul, hb, mul_smul]⟩

private noncomputable def mass (v : Fin k → ℂ) : ℝ := (star v ⬝ᵥ v).re

private theorem mass_nonneg (v : Fin k → ℂ) : 0 ≤ mass v :=
  (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v)).1

private theorem coe_mass (v : Fin k → ℂ) : (mass v : ℂ) = star v ⬝ᵥ v :=
  Complex.ext rfl (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v)).2

private theorem mass_complement (hc : Cᴴ * C = 1) (v : Fin k → ℂ) :
    mass ((1 - C * Cᴴ) *ᵥ v) = mass v - mass (Cᴴ *ᵥ v) := by
  have he : (1 - C * Cᴴ)ᴴ * (1 - C * Cᴴ) = 1 - C * Cᴴ := by
    have hp : C * Cᴴ * (C * Cᴴ) = C * Cᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Cᴴ, hc, Matrix.one_mul]
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hp, sub_self, sub_zero]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, coe_mass, coe_mass, coe_mass, star_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec, he, sub_mulVec, one_mulVec, dotProduct_sub, star_mulVec,
    conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec]

private theorem compress_block (C : Matrix (Fin k) (Fin d) ℂ) (B : Finset (Fin k)) :
    Cᴴ * block B * C = vecMulVec (Cᴴ *ᵥ indicator B) (star (Cᴴ *ᵥ indicator B)) := by
  rw [block, mul_vecMulVec, vecMulVec_mul, star_mulVec, conjTranspose_conjTranspose]

private theorem trace_block (C : Matrix (Fin k) (Fin d) ℂ) (B : Finset (Fin k)) :
    (Cᴴ * block B * C).trace = (mass (Cᴴ *ᵥ indicator B) : ℂ) := by
  rw [compress_block, trace_vecMulVec, coe_mass, dotProduct_comm]

private theorem mass_sum (hc : Cᴴ * C = 1) :
    ∑ q : Fin k, mass (Cᴴ *ᵥ indicator {q}) = d := by
  have he : ∑ q : Fin k, block {q} = 1 := by
    ext i j
    simp [Matrix.sum_apply, block, indicator, vecMulVec, Matrix.one_apply, eq_comm]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_natCast]
  simp_rw [← trace_block]
  rw [← trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, he, Matrix.mul_one, hc,
    trace_one, Fintype.card_fin]

private theorem mass_indicator (B : Finset (Fin k)) :
    mass (indicator B) = ∑ i, if i ∈ B then (1 : ℝ) else 0 := by
  simp [mass, indicator, dotProduct]

private theorem trace_lower (q : Fin k) (w : Finset (Fin k) → ℝ) (hw : ∀ B, 0 ≤ w B)
    {a : ℂ} (ha : Cᴴ * (block {q} + ∑ B, (w B : ℂ) • block B) * C =
      a • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    (d - 1 : ℝ) * mass (Cᴴ *ᵥ indicator {q}) ≤
      ∑ B, w B * mass (Cᴴ *ᵥ indicator B) := by
  let v := Cᴴ *ᵥ indicator {q}
  rcases (mass_nonneg v).eq_or_lt with hv | hv
  · rw [← hv, mul_zero]
    exact Finset.sum_nonneg fun B _ ↦ mul_nonneg (hw B) (mass_nonneg _)
  have hpos : PosSemidef (∑ B, (w B : ℂ) • block B) :=
    posSemidef_sum _ fun B _ ↦ (posSemidef_vecMulVec_self_star (indicator B)).smul
      (show 0 ≤ (w B : ℂ) by exact_mod_cast hw B)
  rw [Matrix.mul_add, Matrix.add_mul] at ha
  have htest := (hpos.conjTranspose_mul_mul_same C).dotProduct_mulVec_nonneg v
  rw [eq_sub_of_add_eq' ha, compress_block, sub_mulVec, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_smul, dotProduct_mulVec _ (vecMulVec _ _) _,
    vecMul_vecMulVec, smul_dotProduct] at htest
  change 0 ≤ a * (star v ⬝ᵥ v) - (star v ⬝ᵥ v) * (star v ⬝ᵥ v) at htest
  rw [← coe_mass] at htest
  have hle : mass v ≤ a.re := by
    have hh := (Complex.nonneg_iff.mp htest).1
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero] at hh
    exact le_of_mul_le_mul_right (sub_nonneg.mp hh) hv
  have htr := congrArg trace ha
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    trace_add, trace_sum, trace_smul, trace_block, trace_one, Fintype.card_fin,
    smul_eq_mul] at htr
  have hreal := congrArg Complex.re htr
  simp only [Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at hreal
  change (d - 1 : ℝ) * mass v ≤ _
  change mass v + _ = _ at hreal
  linarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) d)]

private theorem mass_total (w : Finset (Fin k) → ℝ) :
    ∑ B, w B * mass (indicator B) = ∑ i, ∑ B, if i ∈ B then w B else 0 := by
  simp only [mass_indicator, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]

private theorem total_limit (q : Fin k) (n : ℕ) :
    (∑ i, if i = q then 0 else (n : ℝ)⁻¹) = (k - 1 : ℝ) * (n : ℝ)⁻¹ := by
  have he (i : Fin k) : (if i = q then 0 else (n : ℝ)⁻¹) =
      (n : ℝ)⁻¹ - if i = q then (n : ℝ)⁻¹ else 0 := by split <;> simp
  simp [he, Finset.sum_sub_distrib, sub_mul]

/-- Equality forces the weighted sum of block indicators into the code. -/
private theorem equality_case (hc : Cᴴ * C = 1) (q : Fin k) (hn : 1 < n)
    (w : Finset (Fin k) → ℝ)
    (hw : ∀ B, w B * mass (Cᴴ *ᵥ indicator B) = w B * mass (indicator B))
    (hi : ∀ i, (∑ B, if i ∈ B then w B else 0) = if i = q then 0 else (n : ℝ)⁻¹) :
    (1 - C * Cᴴ) *ᵥ (1 - indicator {q}) = 0 := by
  have he : (∑ B, (w B : ℂ) • indicator B) = (n : ℂ)⁻¹ • (1 - indicator {q}) := by
    funext i
    calc
      _ = ((∑ B, if i ∈ B then w B else 0 : ℝ) : ℂ) := by
        rw [Finset.sum_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        by_cases h : i ∈ B <;> simp [indicator, h]
      _ = _ := by rw [hi]; by_cases h : i = q <;> simp [indicator, h]
  have hz : (1 - C * Cᴴ) *ᵥ (∑ B, (w B : ℂ) • indicator B) = 0 := by
    rw [mulVec_sum]
    refine Finset.sum_eq_zero fun B _ ↦ ?_
    rw [mulVec_smul]
    by_cases h : w B = 0
    · simp [h]
    have hm := mul_left_cancel₀ h (hw B)
    have hr := mass_complement hc (indicator B)
    rw [hm, sub_self] at hr
    have hv := dotProduct_star_self_eq_zero.mp ((coe_mass _).symm.trans
      ((congrArg Complex.ofReal hr).trans Complex.ofReal_zero))
    rw [hv, smul_zero]
  rw [he, mulVec_smul] at hz
  exact (smul_eq_zero.mp hz).resolve_left (inv_ne_zero (by exact_mod_cast (by omega : n ≠ 0)))

private theorem site_bound (h : KL G f C) (hn : 1 < n) (q : Fin k)
    (w : Finset (Fin k) → ℝ) (hw : ∀ B, 0 ≤ w B)
    (hi : ∀ i, (∑ B, if i ∈ B then w B else 0) ≤ if i = q then 0 else (n : ℝ)⁻¹)
    (hs : block {q} + ∑ B, (w B : ℂ) • block B ∈
      Submodule.span ℂ (Set.range (fun g : G ↦ kernel f g.val))) :
    (d - 1 : ℝ) * mass (Cᴴ *ᵥ indicator {q}) ≤ (k - 1 : ℝ) * (n : ℝ)⁻¹ ∧
      ((d - 1 : ℝ) * mass (Cᴴ *ᵥ indicator {q}) = (k - 1 : ℝ) * (n : ℝ)⁻¹ →
        (1 - C * Cᴴ) *ᵥ (1 - indicator {q}) = 0) := by
  obtain ⟨a, ha⟩ := h.scalar_of_mem_span hs
  have hl := trace_lower q w hw ha
  have hb (B : Finset (Fin k)) :
      w B * mass (Cᴴ *ᵥ indicator B) ≤ w B * mass (indicator B) := by
    have hh := mass_nonneg ((1 - C * Cᴴ) *ᵥ indicator B)
    rw [mass_complement h.1] at hh
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hh) (hw B)
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun B _ ↦ hb B)
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hi i)
  rw [← mass_total, total_limit] at h₂
  refine ⟨hl.trans (h₁.trans h₂), fun he ↦ equality_case h.1 q hn w ?_ ?_⟩
  · have hm := h₁.antisymm ((h₂.trans_eq he.symm).trans hl)
    exact fun B ↦ (Finset.sum_eq_sum_iff_of_le (fun B _ ↦ hb B)).mp hm B (Finset.mem_univ B)
  · have hm := h₂.antisymm (he.symm.trans_le (hl.trans h₁))
    rw [mass_total, ← total_limit q] at hm
    exact fun i ↦ (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hi i)).mp hm i (Finset.mem_univ i)

/-- If every complement of a singleton lies in the code, the code is the
whole space. Indeed each column of the complementary projection must equal
the sum of all its columns. -/
private theorem full_of_complements (hc : Cᴴ * C = 1) (hk : 1 < k)
    (h : ∀ q : Fin k, (1 - C * Cᴴ) *ᵥ (1 - indicator {q}) = 0) : k = d := by
  let R := 1 - C * Cᴴ
  have hcol (i j : Fin k) : R i j = (R *ᵥ 1) i := by
    have hh := h j
    have he : indicator {j} = Pi.single j (1 : ℂ) := by
      ext t
      simp [indicator, Pi.single_apply]
    rw [he, mulVec_sub, sub_eq_zero, mulVec_single_one] at hh
    exact congrFun hh.symm i
  have hz : R = 0 := by
    ext i j
    have he : (R *ᵥ 1) i = (k : ℂ) * (R *ᵥ 1) i := by
      calc
        _ = ∑ j, R i j := by simp [mulVec, dotProduct]
        _ = _ := by simp [hcol i]
    have hn : (k : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk.ne')
    rw [hcol, Matrix.zero_apply]
    exact (mul_eq_zero.mp (show ((k : ℂ) - 1) * (R *ᵥ 1) i = 0 by
      rw [sub_mul, one_mul, ← he, sub_self])).resolve_left hn
  have ht := congrArg trace (show (1 : Matrix (Fin k) (Fin k) ℂ) = C * Cᴴ from sub_eq_zero.mp hz)
  rw [trace_mul_comm, hc, trace_one, trace_one, Fintype.card_fin, Fintype.card_fin] at ht
  exact_mod_cast ht

/-- A scalar compression for each stabilizer block sum forces a strict
support bound. The diagonal budget is at most `1 / n` away from the
distinguished site and zero there after removing its singleton block. -/
theorem KL.support_bound_of_blocks (h : KL G f C) (hn : 1 < n) (hd : 1 < d)
    (hblocks : ∀ q : Fin k, ∃ w : Finset (Fin k) → ℝ, (∀ B, 0 ≤ w B) ∧
      (∀ i, (∑ B, if i ∈ B then w B else 0) ≤ if i = q then 0 else (n : ℝ)⁻¹) ∧
      block {q} + ∑ B, (w B : ℂ) • block B ∈
        Submodule.span ℂ (Set.range (fun g : G ↦ kernel f g.val))) :
    n * d * (d - 1) < k * (k - 1) := by
  choose w hw hi hm using hblocks
  have hs (q : Fin k) := site_bound h hn q (w q) (hw q) (hi q) (hm q)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun q _ ↦ (hs q).1)
  have hl : ∑ q : Fin k, (d - 1 : ℝ) * mass (Cᴴ *ᵥ indicator {q}) = (d - 1 : ℝ) * d := by
    rw [← Finset.mul_sum, mass_sum h.1]
  have hu : (∑ _q : Fin k, (k - 1 : ℝ) * (n : ℝ)⁻¹) = (k : ℝ) * (k - 1) / n := by
    simp [div_eq_mul_inv, mul_assoc]
  have hweak := hl.symm.trans_le (hsum.trans_eq hu)
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  have hpos : 0 < (d - 1 : ℝ) * d := mul_pos (sub_pos.mpr hd') (by linarith)
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hk : 1 < k := by
    have hp := (lt_div_iff₀ hn₀).mp (hpos.trans_le hweak)
    by_contra! hle
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> norm_num at hp
  have hstrict := hsum.lt_of_ne fun he ↦ by
    have hall := (Finset.sum_eq_sum_iff_of_le (fun q _ ↦ (hs q).1)).mp he
    have heq := full_of_complements h.1 hk (fun q ↦ (hs q).2 (hall q (Finset.mem_univ q)))
    rw [heq] at hweak
    exact (not_lt_of_ge ((le_div_iff₀ hn₀).mp hweak))
      (by nlinarith only [mul_lt_mul_of_pos_left hn' hpos])
  have hfinal := (lt_div_iff₀ hn₀).mp (hl.symm.trans_lt (hstrict.trans_eq hu))
  rw [show (d - 1 : ℝ) * d * n = (n : ℝ) * d * (d - 1) by ring] at hfinal
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hd.le, ← Nat.cast_sub hk.le] at hfinal
  exact_mod_cast hfinal

end TDCSG.Suborbit

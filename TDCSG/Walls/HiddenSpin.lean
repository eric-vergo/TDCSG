/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.HiddenSpinSwap
import all TDCSG.Tiling.SpinReferenceChannel

/-! # Sharp guarantees with increasing survivors on the rephased code -/

@[expose] public noncomputable section

open scoped ComplexConjugate InnerProductSpace
open TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower TDCSG.Tiling.SpinFlip
open TDCSG.Tiling.SpinReference

namespace TDCSG.Walls.HiddenSpin

private def r : ℂ := ((Real.sqrt 3 / 3 : ℝ) : ℂ)

private def source (z : Fin 2 × Bool) := cut encoder z.1 z.2

/-- Give the antisymmetric combination a quarter turn. -/
private def mix (z : Fin 2 × Bool) (b : Fin 2 × Bool) : ℂ :=
  if (z.1 == 1) = z.2 then
    if (b.1 == 1) = b.2 then (r + if z.1 = b.1 then Complex.I else -Complex.I) / 2 else 0
  else if z = b then r else 0

private def target (z : Fin 2 × Bool) : Vec (Fin 2 × Bool) := WithLp.toLp 2 (mix z)

private theorem conj_r : conj r = r := Complex.conj_ofReal _

private theorem r_sq : r ^ 2 = 1 / 3 := qsq

set_option linter.flexible false in
private theorem gram_mix (z w : Fin 2 × Bool) :
    ⟪source z, source w⟫_ℂ = ⟪target z, target w⟫_ℂ := by
  obtain ⟨i, a⟩ := z
  obtain ⟨j, b⟩ := w
  have h : ⟪cut sixWordCode i a, cut sixWordCode j b⟫_ℂ =
      branchGram (TDCSG.Tiling.SpinFlip.phase 0) i j a b :=
    (inner_toLp_overlap _ _).trans (gram_sixWordCode 0 i j a b)
  have hp : TDCSG.Tiling.SpinFlip.phase 0 = 1 := rfl
  unfold source target
  rw [← undo.inner_map_map, cut_undo, cut_undo, h, hp, PiLp.inner_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fintype.sum_bool, RCLike.inner_apply]
  fin_cases i <;> fin_cases j <;> cases a <;> cases b <;>
    simp [branchGram, mix, conj_r, map_ofNat, ← pow_two, r_sq] <;>
    ring_nf <;> norm_num [r_sq, Complex.I_sq]

set_option linter.flexible false in
private theorem mixed_entries (t : Fin 3) (i j k l : Fin 2) :
    (∑ a, ∑ b, mix (swapOdd t (i, a)) (k, b) * conj (mix (swapOdd t (j, a)) (l, b))) =
      (if i = k ∧ j = l then 1 / 3 else 0) + (if i = j ∧ k = l then 1 / 3 else 0) := by
  by_cases h : t = 1 <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [mix, swapOdd, h, conj_r, map_ofNat] <;>
    ring_nf <;> norm_num [r_sq, Complex.I_sq]

set_option linter.flexible false in
/-- One common receiver with a binary environment. On every joint matrix the
channel is depolarizing with identity weight one third and zero failure. -/
theorem increasing_pauli : ∃ D : Receiver Bool, ∀ t (R : Type) (X : Op (Fin 2 × R)),
    ideal 0 X - recovered (increasing encoder t) 0 D X =
      ((1 / 6 : ℂ) • ((X - pauli true false X) + (X - pauli false true X) +
        (X - pauli true true X)), 0) := by
  obtain ⟨D, hD⟩ := (TDCSG.Physics.SiteDecoder.gram_iff_isometry source target).mp gram_mix
  refine ⟨D, fun t R X ↦ ?_⟩
  let V := increasing encoder t
  have hd (i : Fin 2) (a : Bool) : D (cut V i a) =
      conj (χ t) • WithLp.toLp 2 (0, target (swapOdd t (i, a))) := by
    rw [show V = increasing encoder t from rfl, cut_increasing, map_smul]
    exact congrArg _ (hD (swapOdd t (i, a)))
  have hf (i : Fin 2) (e : ({0} : Finset (Fin 3)) → Bool) :
      (D (WithLp.toLp 2 (branch V {0} i e))).fst = 0 := by
    obtain ⟨a, rfl⟩ := (bit 0).surjective e
    change (D (cut V i a)).fst = 0
    rw [hd]
    simp
  have he (i k : Fin 2) (a b : Bool) :
      env D (branch V {0}) i k (bit 0 a, b) =
        conj (χ t) * mix (swapOdd t (i, a)) (k, b) :=
    congrArg (fun z ↦ z.snd (k, b)) (hd i a)
  have hm (i j k l : Fin 2) :
      ⟪env D (branch V {0}) j l, env D (branch V {0}) i k⟫_ℂ =
        (if i = k ∧ j = l then 1 / 3 else 0) + (if i = j ∧ k = l then 1 / 3 else 0) := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type, ← (bit 0).sum_comp, ← mixed_entries t]
    have hu : conj (χ t) * χ t = 1 := (mul_comm _ _).trans (χ_unit t)
    simp only [RCLike.inner_apply, he, map_mul, starRingEnd_self_apply,
      mul_mul_mul_comm (conj (χ t)) _ (χ t), hu, one_mul]
  apply Prod.ext
  · ext ⟨k, z⟩ ⟨l, w⟩
    fin_cases k <;> fin_cases l <;>
      simp [ideal, recovered, pauli, shift, TDCSG.Tiling.SpinReference.phase,
        Fin.sum_univ_two, ← show V = increasing encoder t from rfl, hm] <;> ring
  ext
  simp [ideal, recovered, ← show V = increasing encoder t from rfl, hf]

/-- The increasing-order guarantees on this encoder, all with one receiver. -/
theorem increasing_attain : ∃ D : Receiver Bool, ∀ t,
    Fidelity (increasing encoder t) 0 D (1 / 2) ∧ Gap (increasing encoder t) 0 D (1 / 2) ∧
    Diamond (increasing encoder t) 0 D 1 := by
  obtain ⟨D, hD⟩ := increasing_pauli
  obtain ⟨E, hE⟩ := sixWord_pauli 0
  let c := 2 * (2 + Real.sqrt 3)
  have hc : 0 ≤ c := by unfold c; positivity
  have hs : (c : ℂ) * (weight : ℂ) = 1 / 6 := by
    have h : c * weight = 1 / 6 := by
      unfold c weight
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [← Complex.ofReal_mul, h]
    norm_num
  refine ⟨D, fun t ↦ ?_⟩
  have he (R : Type) (X : Op (Fin 2 × R)) :
      ideal 0 X - recovered (increasing encoder t) 0 D X =
        ((c : ℂ) • (ideal 0 X - recovered sixWordCode 0 E X).1,
          (c : ℂ) • (ideal 0 X - recovered sixWordCode 0 E X).2) := by
    rw [hD, hE]
    simp only [smul_smul, hs, smul_zero]
  have hg : Gap (increasing encoder t) 0 D (1 / 2) := by
    intro R _ X hX f g hf hg
    rw [he, map_smul, map_smul, ← smul_add,
      smul_eq_mul, Complex.re_ofReal_mul, abs_mul, abs_of_nonneg hc]
    apply (mul_le_mul_of_nonneg_left (hE.gap R X hX f g hf hg) hc).trans
    unfold c
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  refine ⟨by simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hg.fidelity, hg, ?_⟩
  intro R _ X hX f g hf hg'
  rw [he, map_smul, map_smul, ← smul_add,
    smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  apply (mul_le_mul_of_nonneg_left (hE.diamond R X hX f g hf hg') hc).trans
  unfold c
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem increasing_optimal : IsGreatest (Scores (increasing encoder)) (1 / 2) := by
  obtain ⟨D, h⟩ := increasing_attain
  refine ⟨⟨Bool, inferInstance, D, fun t ↦ (h t).1.bell_bound⟩, ?_⟩
  rintro d ⟨B, _, E, hE⟩
  linarith [increasing_bound E, hE 0, hE 1]

end TDCSG.Walls.HiddenSpin

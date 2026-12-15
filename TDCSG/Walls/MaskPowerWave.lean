/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MaskSpectrumBasic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A discrete estimate at a vanishing Fourier multiplier

Averaging two character sums moves a singularity from the displacement
`d` to `2 * d`. The coefficient at zero stays fixed, while the mass
at the successive displacements tends to zero.
-/

open Complex Filter
open scoped Real Topology

namespace TDCSG.Walls.MaskPower

noncomputable section

/-- An additive phase on the discrete plane. -/
@[expose] public def wave (p : ℂ →+ ℝ) (z : ℂ) : ℂ := exp (↑(p z) * I)

/-- Character sum with positive phase. -/
@[expose] public def reading (c : ℂ → ℂ) (p : ℂ →+ ℝ) : ℂ := ∑' z, c z * wave p z

public theorem wave_norm (p : ℂ →+ ℝ) (z : ℂ) : ‖wave p z‖ = 1 :=
  norm_exp_ofReal_mul_I _

public theorem wave_add (p : ℂ →+ ℝ) (z a : ℂ) :
    wave p (z + a) = wave p z * wave p a := by
  rw [wave, map_add, ofReal_add, add_mul, exp_add]
  rfl

private theorem wave_sum (p q : ℂ →+ ℝ) (z : ℂ) :
    wave (p + q) z = wave p z * wave q z := by
  rw [wave, AddMonoidHom.add_apply, ofReal_add, add_mul, exp_add]
  rfl

private theorem exists_wave {y : ℂ} (hy : y ≠ 0) : ∃ q : ℂ →+ ℝ, wave q y = -1 := by
  let q : ℂ →+ ℝ := {
    toFun := fun z ↦ (z / y).re * π
    map_zero' := by simp
    map_add' := fun a b ↦ by rw [add_div, add_re, add_mul] }
  refine ⟨q, ?_⟩
  change exp (↑((y / y).re * π) * I) = -1
  rw [div_self hy, one_re, one_mul, exp_pi_mul_I]

variable {c : ℂ → ℂ} {A B : ℝ} {d : ℂ}

private theorem summable_wave (hc : Summable c) (p : ℂ →+ ℝ) :
    Summable (fun z ↦ c z * wave p z) :=
  .of_norm_bounded hc.norm fun z ↦ by simp [wave_norm]

private def average (c : ℂ → ℂ) (q : ℂ →+ ℝ) (z : ℂ) : ℂ :=
  (c z + c z * wave q z) / 2

private theorem average_le (c : ℂ → ℂ) (q : ℂ →+ ℝ) (z : ℂ) :
    ‖average c q z‖ ≤ ‖c z‖ := by
  rw [average, norm_div, norm_ofNat, div_le_iff₀ (by norm_num)]
  apply (norm_add_le ..).trans
  rw [norm_mul, wave_norm, mul_one, mul_two]

private theorem average_zero (c : ℂ → ℂ) (q : ℂ →+ ℝ) : average c q 0 = c 0 := by
  simp [average, wave, add_self_div_two]

private theorem reading_average (hc : Summable c) (q p : ℂ →+ ℝ) :
    ‖reading (average c q) p‖ ≤ (‖reading c p‖ + ‖reading c (p + q)‖) / 2 := by
  have he : reading (average c q) p = (reading c p + reading c (p + q)) / 2 := by
    rw [reading, reading, reading, ← (summable_wave hc p).tsum_add (summable_wave hc (p + q)),
      ← tsum_div_const]
    refine tsum_congr fun z ↦ ?_
    rw [average, wave_sum]
    ring
  rw [he, norm_div, norm_ofNat]
  exact div_le_div_of_nonneg_right (norm_add_le ..) (by norm_num)

private theorem isolate (hc : Summable c) (hf : ∀ p, ‖reading c p‖ ≤ B) (S : Finset ℂ) :
    ∃ g : ℂ → ℂ, (∀ z, ‖g z‖ ≤ ‖c z‖) ∧ g 0 = c 0 ∧ (∀ z ∈ S, z ≠ 0 → g z = 0) ∧
      ∀ p, ‖reading g p‖ ≤ B := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨c, fun _ ↦ le_rfl, rfl, by simp, hf⟩
  | @insert y S _ ih =>
    obtain ⟨g, hle, hg, hz, hb⟩ := ih
    by_cases hy : y = 0
    · exact ⟨g, hle, hg, fun z h hne ↦ hz z ((Finset.mem_insert.mp h).resolve_left
        (hy ▸ hne)) hne, hb⟩
    obtain ⟨q, hq⟩ := exists_wave hy
    refine ⟨average g q, fun z ↦ (average_le ..).trans (hle z), (average_zero ..).trans hg, ?_, ?_⟩
    · intro z h hne
      rcases Finset.mem_insert.mp h with rfl | hm
      · simp [average, hq]
      · simp [average, hz z hm hne]
    · intro p
      refine (reading_average (.of_norm_bounded hc.norm hle) q p).trans ?_
      linarith [hb p, hb (p + q)]

/-- A uniform bound on character sums bounds the coefficient at zero. -/
public theorem atom_le (hc : Summable c) (hf : ∀ p, ‖reading c p‖ ≤ B) : ‖c 0‖ ≤ B := by
  classical
  choose g hle hg hz hb using isolate hc hf
  let f (z : ℂ) := if z = 0 then c 0 else 0
  have lim : Tendsto (fun S ↦ ∑' z, g S z) atTop (𝓝 (∑' z, f z)) := by
    refine tendsto_tsum_of_dominated_convergence hc.norm (fun z ↦ ?_) (.of_forall hle)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ({z} : Finset ℂ)] with S hS
    by_cases he : z = 0
    · simp [he, f, hg]
    · simp [f, he, hz S z (hS (Finset.mem_singleton_self _)) he]
  simp [f] at lim
  exact le_of_tendsto lim.norm (.of_forall fun S ↦ by simpa [reading, wave] using hb S 0)

private theorem gap_le (p : ℂ →+ ℝ) (d : ℂ) : ‖1 - wave p d‖ ≤ 2 := by
  apply (norm_sub_le ..).trans
  norm_num [wave_norm]

private theorem root_sum {u v : ℝ} (hu : u ≤ 2) (hv : v ≤ 2) :
    √u + √v ≤ 3 / 2 + 2 / 3 * (√u * √v) := by
  have h₁ : √u ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have h₂ : √v ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

private def Majorant (c : ℂ → ℂ) (d : ℂ) (A B : ℝ) : Prop :=
  ∀ p, √‖1 - wave p d‖ * ‖reading c p‖ ≤ A * √‖1 - wave p d‖ + B

private theorem double (hc : Summable c) (hf : Majorant c d A B) (hB : 0 ≤ B)
    {q : ℂ →+ ℝ} (hq : wave q d = -1) :
    Majorant (average c q) (d + d) (A + B / 3) (3 * B / 4) := by
  intro p
  have he : wave (p + q) d = -wave p d := by rw [wave_sum, hq, mul_neg_one]
  have hp : 1 - wave p (d + d) = (1 - wave p d) * (1 - wave (p + q) d) := by
    rw [he, wave_add]
    ring
  rw [hp, norm_mul, Real.sqrt_mul (norm_nonneg _)]
  have ht := root_sum (gap_le p d) (gap_le (p + q) d)
  apply (mul_le_mul_of_nonneg_left (reading_average hc q p) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_left (hf p) (Real.sqrt_nonneg ‖1 - wave (p + q) d‖),
    mul_le_mul_of_nonneg_left (hf (p + q)) (Real.sqrt_nonneg ‖1 - wave p d‖),
    mul_le_mul_of_nonneg_left ht hB]

private theorem difference (hc : Summable c) (hf : Majorant c d A B) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    ‖c 0 - c (-d)‖ ≤ 2 * A + 3 * B := by
  let g (z : ℂ) := c (z - d)
  have hg : Summable g := (Equiv.subRight d).summable_iff.mpr hc
  have h : ‖c 0 - g 0‖ ≤ 2 * A + 3 * B := by
    apply atom_le (hc.sub hg)
    intro p
    have he : reading g p = reading c p * wave p d := by
      rw [reading, reading, ← (Equiv.addRight d).tsum_eq, ← tsum_mul_right]
      refine tsum_congr fun z ↦ ?_
      change c (z + d - d) * wave p (z + d) = _
      rw [add_sub_cancel_right, wave_add, mul_assoc]
    have hs : reading (fun z ↦ c z - g z) p = (1 - wave p d) * reading c p := by
      simp only [reading, sub_mul,
        (summable_wave hc p).tsum_sub (summable_wave hg p)]
      change reading c p - reading g p = 1 * reading c p - wave p d * reading c p
      rw [he]
      ring
    rw [hs, norm_mul, ← Real.sq_sqrt (norm_nonneg (1 - wave p d)), sq, mul_assoc]
    have hroot : √‖1 - wave p d‖ ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [gap_le p d]⟩
    apply (mul_le_mul_of_nonneg_left (hf p) (Real.sqrt_nonneg _)).trans
    rw [mul_add, mul_left_comm, ← sq, Real.sq_sqrt (norm_nonneg _), mul_comm A]
    exact add_le_add (mul_le_mul_of_nonneg_right (gap_le p d) ha)
      (mul_le_mul_of_nonneg_right hroot hb)
  simpa only [g, zero_sub] using h

private theorem majorant_le (hc : Summable c) (hd : d ≠ 0) (hf : Majorant c d A B)
    (ha : 0 ≤ A) (hb : 0 ≤ B) : ‖c 0‖ ≤ 2 * A + 3 * B := by
  let y (k : ℕ) := (2 ^ k : ℕ) • d
  have hi : Function.Injective (fun k ↦ -y k) := by
    intro i j h
    apply (pow_right_strictMono₀ (show 1 < (2 : ℕ) by decide)).injective
    apply Nat.cast_injective (R := ℂ)
    exact mul_right_cancel₀ hd (by simpa only [neg_inj, y, nsmul_eq_mul] using h)
  have hlim := (hc.comp_injective hi).tendsto_atTop_zero.norm
  rw [norm_zero] at hlim
  have bound (k : ℕ) : ∃ (g : ℂ → ℂ) (a b : ℝ), (∀ z, ‖g z‖ ≤ ‖c z‖) ∧ g 0 = c 0 ∧
      0 ≤ a ∧ 0 ≤ b ∧ 2 * a + 3 * b ≤ 2 * A + 3 * B ∧ Majorant g (y k) a b := by
    induction k with
    | zero => exact ⟨c, A, B, fun _ ↦ le_rfl, rfl, ha, hb, le_rfl, by simpa [y]⟩
    | succ k ih =>
      obtain ⟨g, a, b, hgc, hg, ha', hb', hle, hm⟩ := ih
      obtain ⟨q, hq⟩ := exists_wave (show y k ≠ 0 by
        unfold y
        rw [nsmul_eq_mul]
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (by positivity)) hd)
      refine ⟨average g q, a + b / 3, 3 * b / 4, fun z ↦ (average_le ..).trans (hgc z),
        (average_zero ..).trans hg, by positivity, by positivity, by linarith, ?_⟩
      rw [show y (k + 1) = y k + y k by simp [y, pow_succ, mul_two, add_mul]]
      exact double (.of_norm_bounded hc.norm hgc) hm hb' hq
  have ht := tendsto_const_nhds (x := ‖c 0‖) |>.sub hlim
  rw [sub_zero] at ht
  apply le_of_tendsto ht
  refine .of_forall fun k ↦ ?_
  obtain ⟨g, a, b, hgc, hg, ha', hb', hle, hm⟩ := bound k
  exact le_trans (sub_le_sub (le_of_eq (congrArg norm hg.symm)) (hgc _))
    ((norm_sub_norm_le ..).trans ((difference (.of_norm_bounded hc.norm hgc) hm ha' hb').trans hle))

private theorem initial {t u : ℝ} {r : ℕ} (hr : 2 ≤ r) (hb : 0 ≤ B) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hu' : u ≤ 2) (h : u * t ^ r ≤ B ^ r) :
    √u * t ≤ B / 2 * √u + B := by
  rcases le_total t B with htB | htB
  · have h₁ : √u ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    linarith only [mul_le_mul_of_nonneg_left htB (Real.sqrt_nonneg u),
      mul_le_mul_of_nonneg_right h₁ hb]
  by_cases ht₀ : t = 0
  · rw [ht₀, mul_zero]
    positivity
  have h₂ : √u * t ≤ B := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) hb
    rw [mul_pow, Real.sq_sqrt hu]
    apply le_of_mul_le_mul_right _ (pow_pos (ht.lt_of_ne (Ne.symm ht₀)) (r - 2))
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hr]
    apply h.trans
    nth_rw 1 [← Nat.add_sub_of_le hr]
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb htB _) (by positivity)
  exact h₂.trans (le_add_of_nonneg_left (by positivity))

/-- A single vanishing factor can be discarded in a power bound for an atom.
The constant is independent of both the displacement and the support. -/
public theorem weighted_atom (hc : Summable c) (hd : d ≠ 0) {r : ℕ} (hr : 2 ≤ r)
    (hb : 0 ≤ B) (hf : ∀ p, ‖1 - wave p d‖ * ‖reading c p‖ ^ r ≤ B) :
    ‖c 0‖ ^ r ≤ 4 ^ r * B := by
  let b := B ^ (r : ℝ)⁻¹
  have hb₀ : 0 ≤ b := Real.rpow_nonneg hb _
  have he : b ^ r = B := Real.rpow_inv_natCast_pow hb (by omega)
  have hm : Majorant c d (b / 2) b := fun p ↦
    initial hr hb₀ (norm_nonneg _) (norm_nonneg _) (gap_le p d) ((hf p).trans_eq he.symm)
  have hle : ‖c 0‖ ≤ 4 * b := by linarith [majorant_le hc hd hm (by positivity) hb₀]
  simpa only [mul_pow, he] using pow_le_pow_left₀ (norm_nonneg _) hle r

end

end TDCSG.Walls.MaskPower

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.FrameRateSeparation
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import TDCSG.CriticalRadius.LineDegree

/-!
# Short pairs of integral displacements

Two successive dimension estimates give a nonzero vector whose first
two multiples by the slope still belong to the rational displacement
space. Clearing denominators and using irrationality gives small pairs
in the original integer span.
-/

@[expose] public noncomputable section

open Set Submodule Complex

namespace TDCSG.CriticalRadius.Sturmian.QuarticTracks

variable {a ε : ℝ} {v w : ℂ} {N : ℕ} {S : Set ℂ}

/-- Multiplication by the slope as a rational linear map. -/
def scale (a : ℝ) := LinearMap.mulLeft ℚ (a : ℂ)

/-- The dimension test uses the actual sum of the two spaces. This
can be smaller than the rotation field, for instance on a chord. -/
def RankTest (a : ℝ) (V : Submodule ℚ ℂ) : Prop :=
  2 * Module.finrank ℚ ↥(V ⊔ V.map (scale a)) < 3 * Module.finrank ℚ V

/-- Three consecutive slope multiples in one rational subspace. -/
def HasTriple (a : ℝ) (V : Submodule ℚ ℂ) : Prop :=
  ∃ x ∈ V, x ≠ 0 ∧ a • x ∈ V ∧ a • a • x ∈ V

/-- Apply the dimension formula to the original space and then to
its intersection with its image. -/
theorem RankTest.triple {V : Submodule ℚ ℂ} (h : RankTest a V) (ha : a ≠ 0) :
    HasTriple a V := by
  let : FiniteDimensional ℚ V :=
    Module.finite_of_finrank_pos (by unfold RankTest at h; omega)
  let f := scale a
  let W := V ⊓ V.map f
  have hi : Function.Injective f := mul_right_injective₀ (ofReal_ne_zero.mpr ha)
  have he (U : Submodule ℚ ℂ) : Module.finrank ℚ U = Module.finrank ℚ (U.map f) :=
    (U.equivMapOfInjective f hi).finrank_eq
  have h₁ := finrank_sup_add_finrank_inf_eq V (V.map f)
  have h₂ := finrank_sup_add_finrank_inf_eq W (W.map f)
  have hle : W ⊔ W.map f ≤ V.map f := sup_le inf_le_right (map_mono inf_le_left)
  have hne : W ⊓ W.map f ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at h₂
    change Module.finrank ℚ ↥(V ⊔ V.map f) + Module.finrank ℚ W = _ at h₁
    change 2 * Module.finrank ℚ ↥(V ⊔ V.map f) < _ at h
    have := Submodule.finrank_mono hle
    have := he V
    have := he W
    omega
  obtain ⟨_, ⟨hz, _, ⟨hfx, x, hx, rfl⟩, rfl⟩, hn⟩ := (Submodule.ne_bot_iff _).mp hne
  exact ⟨x, hx, fun h ↦ hn (by rw [h, map_zero, map_zero]), hfx, hz.1⟩

private theorem clear_denominator {x : ℂ} (hx : x ∈ span ℚ S) :
    ∃ n : ℕ, 0 < n ∧ n • x ∈ span ℤ S := by
  induction hx using span_induction with
  | mem x hx => exact ⟨1, one_pos, by simpa using (subset_span hx : x ∈ span ℤ S)⟩
  | zero => exact ⟨1, one_pos, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨i, hi, hx⟩ := hx
    obtain ⟨j, hj, hy⟩ := hy
    refine ⟨i * j, Nat.mul_pos hi hj, ?_⟩
    rw [smul_add, mul_smul, smul_comm i j, mul_smul]
    exact add_mem (nsmul_mem hx _) (nsmul_mem hy _)
  | smul r x _ hx =>
    obtain ⟨i, hi, hx⟩ := hx
    refine ⟨r.den * i, Nat.mul_pos r.den_pos hi, ?_⟩
    rw [mul_smul, smul_comm i r, ← Nat.cast_smul_eq_nsmul ℚ r.den, smul_smul,
      Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
    exact (span ℤ S).smul_mem _ hx

private theorem integral_triple
    (h : HasTriple a (span ℚ S)) :
    ∃ x ∈ span ℤ S, x ≠ 0 ∧ a • x ∈ span ℤ S ∧ a • a • x ∈ span ℤ S := by
  obtain ⟨x, hx, hn, hy, hz⟩ := h
  obtain ⟨i, hi, hi'⟩ := clear_denominator hx
  obtain ⟨j, hj, hj'⟩ := clear_denominator hy
  obtain ⟨k, hk, hk'⟩ := clear_denominator hz
  refine ⟨(i * j * k) • x, ?_, ?_, ?_, ?_⟩
  · rw [mul_right_comm, mul_comm i k, mul_smul, mul_smul, smul_comm i j]
    exact nsmul_mem (nsmul_mem hi' _) _
  · rw [nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by positivity)) hn
  · rw [smul_comm, mul_comm (i * j), mul_smul, mul_smul]
    exact nsmul_mem (nsmul_mem hj' _) _
  · rw [smul_comm a (i * j * k), smul_comm a (i * j * k), mul_smul]
    exact nsmul_mem hk' _

/-- The integer span contains arbitrarily small nonzero vectors together
with their exact multiples by the irrational slope. -/
theorem small_pair_of_triple (ha : Irrational a)
    (h : HasTriple a (span ℚ S)) (hε : 0 < ε) :
    ∃ x ∈ span ℤ S, x ≠ 0 ∧ ‖x‖ < ε ∧ a • x ∈ span ℤ S := by
  obtain ⟨x, hx, hn, hy, hz⟩ := integral_triple h
  have hd : Dense (AddSubgroup.closure {a, 1} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using ha)
  have hp := norm_pos_iff.mpr hn
  obtain ⟨t, ht, hl, hu⟩ := hd.exists_mem_open (isOpen_Ioo (a := 0) (b := ε / ‖x‖))
    (nonempty_Ioo.mpr (by positivity))
  have hm {y : ℂ} (hy : y ∈ span ℤ S) (hz : a • y ∈ span ℤ S) :
      t • y ∈ span ℤ S := by
    change t ∈ AddSubgroup.closure {a, 1} at ht
    clear hl hu
    induction ht using AddSubgroup.closure_induction with
    | mem t ht =>
      rcases ht with rfl | rfl
      · exact hz
      · simpa using hy
    | zero => simp
    | add t u _ _ ht hu => rw [add_smul]; exact add_mem ht hu
    | neg t _ ht => rw [neg_smul]; exact neg_mem ht
  refine ⟨t • x, hm hx hy, smul_ne_zero hl.ne' hn, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hl.le]
    exact (lt_div_iff₀ hp).mp hu
  · rw [smul_comm]
    exact hm hy hz

/-- The rank test supplies arbitrarily small simultaneous pairs. -/
theorem small_pair (ha : Irrational a) (h : RankTest a (span ℚ S)) (hε : 0 < ε) :
    ∃ x ∈ span ℤ S, x ≠ 0 ∧ ‖x‖ < ε ∧ a • x ∈ span ℤ S :=
  small_pair_of_triple ha (h.triple ha.ne_zero) hε

private theorem enlarged_le {V : Submodule ℚ ℂ}
    (hV : V ≤ (cyclotomicField N).toSubmodule) (ha : (a : ℂ) ∈ cyclotomicField N) :
    V ⊔ V.map (scale a) ≤ (cyclotomicField N).toSubmodule := by
  apply sup_le hV
  rintro _ ⟨x, hx, rfl⟩
  exact (cyclotomicField N).mul_mem ha (hV hx)

/-- In the full rotation field, rational rank greater than two thirds
of the degree suffices. -/
theorem rankTest_of_degree {V : Submodule ℚ ℂ} (hN : N ≠ 0)
    (hV : V ≤ (cyclotomicField N).toSubmodule) (ha : (a : ℂ) ∈ cyclotomicField N)
    (h : 2 * N.totient < 3 * Module.finrank ℚ V) : RankTest a V := by
  have hd : Module.finrank ℚ (cyclotomicField N).toSubmodule = N.totient :=
    finrank_cyclotomicField_of_ne_zero hN
  let : FiniteDimensional ℚ (cyclotomicField N).toSubmodule :=
    Module.finite_of_finrank_pos (hd.symm ▸ Nat.totient_pos.mpr (Nat.pos_of_ne_zero hN))
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ ((Submodule.finrank_mono
    (enlarged_le hV ha)).trans_eq hd)) h

/-- The rational dimension of any subspace on a real line is at
most half the degree of the rotation field. -/
theorem line_rank {U : Submodule ℚ ℂ} (hN : 3 ≤ N) (hv : v ≠ 0)
    (hU : U ≤ (cyclotomicField N).toSubmodule)
    (hL : ∀ x ∈ U, x ∈ span ℝ ({v} : Set ℂ)) :
    2 * Module.finrank ℚ U ≤ N.totient := by
  let K := (cyclotomicField N).toSubmodule
  let q := Letter.factor N .a
  have hq : q ∈ cyclotomicField N := IntermediateField.subset_adjoin _ _ (mem_singleton _)
  let f := LinearMap.mulLeft ℚ q
  have hi : Function.Injective f := mul_right_injective₀ (show q ≠ 0 from Complex.exp_ne_zero _)
  have hd : Module.finrank ℚ K = N.totient :=
    finrank_cyclotomicField_of_ne_zero (by omega)
  let : FiniteDimensional ℚ K :=
    Module.finite_of_finrank_pos (hd.symm ▸ Nat.totient_pos.mpr (by omega))
  let : FiniteDimensional ℚ U := finiteDimensional_of_le hU
  have hle : U ⊔ U.map f ≤ K := by
    apply sup_le hU
    rintro _ ⟨x, hx, rfl⟩
    exact (cyclotomicField N).mul_mem hq (hU hx)
  have hb : U ⊓ U.map f = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨hx, y, hy, rfl⟩
    obtain ⟨s, hs⟩ := mem_span_singleton.mp (hL _ hx)
    obtain ⟨t, rfl⟩ := mem_span_singleton.mp (hL _ hy)
    change s • v = q * (t • v) at hs
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc] at hs
    have e := congrArg Complex.im (mul_right_cancel₀ hv hs)
    rw [ofReal_im, im_mul_ofReal] at e
    have ht := (mul_eq_zero.mp e.symm).resolve_left (im_factor_a_ne_zero hN)
    simp [ht]
  have e := finrank_sup_add_finrank_inf_eq U (U.map f)
  rw [hb, finrank_bot, add_zero, ← (U.equivMapOfInjective f hi).finrank_eq] at e
  rw [two_mul, ← e]
  exact (Submodule.finrank_mono hle).trans_eq hd

/-- A line in the plane cuts the available rational dimension by at
least half. At degree six a line of rational rank three suffices. -/
theorem rankTest_of_line {V : Submodule ℚ ℂ} (hN : 3 ≤ N) (hv : v ≠ 0)
    (hV : V ≤ (cyclotomicField N).toSubmodule) (ha : (a : ℂ) ∈ cyclotomicField N)
    (hL : ∀ x ∈ V, x ∈ span ℝ ({v} : Set ℂ))
    (h : N.totient < 3 * Module.finrank ℚ V) : RankTest a V := by
  refine lt_of_le_of_lt (line_rank hN hv (enlarged_le hV ha) ?_) h
  intro x hx
  obtain ⟨y, hy, _, ⟨z, hz, rfl⟩, rfl⟩ := mem_sup.mp hx
  exact add_mem (hL _ hy) (show a • z ∈ span ℝ ({v} : Set ℂ) from
    (span ℝ ({v} : Set ℂ)).smul_mem _ (hL _ hz))

/-- A family of integral shifts accumulating at zero escapes the
rational span of any bounded-height subset of a rational plane whose
generators are independent over the reals. -/
theorem outside (hN : 3 ≤ N) (hd : determinant v w ≠ 0)
    (hsize : ∀ z ∈ S, ∃ H, CyclotomicSize N H z)
    (hsmall : ∀ δ > 0, ∃ z ∈ S, z ≠ 0 ∧ ‖z‖ < δ)
    {T : Set ℂ} (ht : T ⊆ span ℚ ({v, w} : Set ℂ)) {H : ℝ}
    (hs : ∀ z ∈ T, CyclotomicSize N H z) : ∃ z ∈ S, z ∉ span ℚ T := by
  let B := max H 1
  let K := (4 * B ^ 2) ^ (N.totient / 2 - 1)
  have hb := le_max_right H 1
  have hk : 0 < K := by unfold K B; positivity
  obtain ⟨z, hz, hn, hl⟩ := hsmall (1 / K) (by positivity)
  obtain ⟨R, hr⟩ := hsize z hz
  refine ⟨z, hz, fun hm ↦ (lt_div_iff₀ hk |>.mp hl).not_ge ?_⟩
  refine FrameRate.span_gap hN hb hd ?_ hr hn
  exact span_mono (s := T) (t := {x ∈ span ℚ ({v, w} : Set ℂ) | CyclotomicSize N B x})
    (fun x hx ↦ ⟨ht hx, (hs x hx).mono (le_max_left _ _)⟩) hm

/-- Arbitrarily short nonzero integral shifts in a quartic field
satisfy the rank test for every real slope belonging to the field. -/
theorem rankTest_quartic (hN : 3 ≤ N) (hd : N.totient = 4)
    (ha : (a : ℂ) ∈ cyclotomicField N)
    (hsize : ∀ z ∈ S, ∃ H, CyclotomicSize N H z)
    (hsmall : ∀ δ > 0, ∃ z ∈ S, z ≠ 0 ∧ ‖z‖ < δ) :
    RankTest a (span ℚ S) := by
  have hV : span ℚ S ≤ (cyclotomicField N).toSubmodule := by
    apply span_le.mpr
    intro z hz
    obtain ⟨_, x, rfl, _⟩ := hsize _ hz
    exact x.2
  have he : Module.finrank ℚ (cyclotomicField N).toSubmodule = 4 :=
    (finrank_cyclotomicField_of_ne_zero (by omega)).trans hd
  let : FiniteDimensional ℚ (cyclotomicField N).toSubmodule :=
    Module.finite_of_finrank_pos (by rw [he]; decide)
  let : FiniteDimensional ℚ (span ℚ S) := finiteDimensional_of_le hV
  obtain ⟨v, hv, hv₀, _⟩ := hsmall 1 one_pos
  obtain ⟨A, hA⟩ := hsize _ hv
  have hdet : determinant v (I * v) ≠ 0 := by
    rw [determinant_I_mul]
    exact mul_ne_zero two_ne_zero (normSq_pos.2 hv₀).ne'
  have hdim : 1 < Module.finrank ℚ (span ℚ S) := by
    obtain ⟨z, hz, hn⟩ := outside hN hdet hsize hsmall
      (T := {v}) (singleton_subset_iff.mpr (subset_span (by simp)))
      (H := A) (by simpa using hA)
    rw [← finrank_span_singleton (K := ℚ) hv₀]
    exact finrank_lt_finrank_of_lt (lt_of_le_not_ge
      (span_mono (singleton_subset_iff.mpr hv)) (fun e ↦ hn (e (subset_span hz))))
  by_cases hpair : ∃ w ∈ S, determinant v w ≠ 0
  · obtain ⟨w, hw, hne⟩ := hpair
    obtain ⟨B, hB⟩ := hsize _ hw
    obtain ⟨z, hz, hn⟩ := outside hN hne hsize hsmall (T := {v, w}) subset_span
      (H := max A B) (by
        rintro _ (rfl | rfl)
        · exact hA.mono (le_max_left _ _)
        · exact hB.mono (le_max_right _ _))
    have h₂ : span ℚ ({v, w} : Set ℂ) < span ℚ S := lt_of_le_not_ge
      (span_mono (pair_subset_iff.mpr ⟨hv, hw⟩)) (fun e ↦ hn (e (subset_span hz)))
    have h₁ : span ℚ ({v} : Set ℂ) < span ℚ ({v, w} : Set ℂ) := by
      apply lt_of_le_not_ge (span_mono (singleton_subset_iff.mpr (mem_insert _ _)))
      intro h
      obtain ⟨t, rfl⟩ := mem_span_singleton.mp (h (subset_span (by simp : w ∈ ({v, w} : Set ℂ))))
      apply hne
      rw [← Rat.cast_smul_eq_qsmul ℝ]
      simp only [determinant, smul_re, smul_im, smul_eq_mul]
      ring
    let : FiniteDimensional ℚ (span ℚ ({v, w} : Set ℂ)) := finiteDimensional_of_le h₂.le
    apply rankTest_of_degree (by omega) hV ha
    have h₃ := finrank_lt_finrank_of_lt h₁
    rw [finrank_span_singleton hv₀] at h₃
    have := finrank_lt_finrank_of_lt h₂
    omega
  have hL : span ℚ S ≤ (span ℝ ({v} : Set ℂ)).restrictScalars ℚ := by
    apply span_le.mpr
    intro z hz
    have hd₀ : determinant v z = 0 := by_contra fun h ↦ hpair ⟨_, hz, h⟩
    exact mem_span_singleton.mpr ⟨determinant z (I * v) / determinant v (I * v), by
      simpa [hd₀] using (eq_smul_add_smul_of_determinant_ne_zero (z := z) hdet).symm⟩
  exact rankTest_of_line hN hv₀ hV ha (fun _ hx ↦ hL hx) (by omega)

end TDCSG.CriticalRadius.Sturmian.QuarticTracks

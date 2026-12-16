/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.CubicItinerary

/-!
# Two independent directions from the no-line alternative

The intersection of a rank-four space with its scaled copy has dimension at least two.
If it lies on a real line, it fills the part of that line in the original space, forcing
three consecutive slope multiples there.
-/

@[expose] public noncomputable section

namespace TDCSG.CriticalRadius.Sturmian.CubicTorus

open Set Submodule CubicRank QuarticTracks

variable {N : ℕ} {S : Set ℂ} {a ε : ℝ} {v w : ℂ}

/-- In the no-line case the two directions can be taken with their exact multiples
by any given irrational slope in the real rotation field. -/
theorem directions {V : Submodule ℚ ℂ} (hN : 3 ≤ N) (hd : N.totient = 6)
    (ha : Irrational a) (hk : (a : ℂ) ∈ cyclotomicField N)
    (hV : V ≤ (cyclotomicField N).toSubmodule) (hr : 4 ≤ Module.finrank ℚ V)
    (hl : ¬ Line N V) :
    ∃ v w : ℂ, LinearIndependent ℝ ![v, w] ∧ v ∈ V ∧ a • v ∈ V ∧ w ∈ V ∧ a • w ∈ V := by
  let f := scale a
  let W := V ⊓ V.map f
  have hi : Function.Injective f :=
    mul_right_injective₀ (Complex.ofReal_ne_zero.mpr ha.ne_zero)
  have hK : Module.finrank ℚ (cyclotomicField N).toSubmodule = 6 :=
    (finrank_cyclotomicField_of_ne_zero (by omega)).trans hd
  let : FiniteDimensional ℚ (cyclotomicField N).toSubmodule :=
    Module.finite_of_finrank_pos (by rw [hK]; decide)
  let : FiniteDimensional ℚ V := finiteDimensional_of_le hV
  have hW : 2 ≤ Module.finrank ℚ W := by
    have hle : V ⊔ V.map f ≤ (cyclotomicField N).toSubmodule := by
      apply sup_le hV
      rintro _ ⟨x, hx, rfl⟩
      exact (cyclotomicField N).mul_mem hk (hV hx)
    have hs := Submodule.finrank_mono hle
    have he := finrank_sup_add_finrank_inf_eq V (V.map f)
    rw [← (V.equivMapOfInjective f hi).finrank_eq] at he
    unfold W
    omega
  obtain ⟨w, hw, hw₀, haw⟩ := exists_pair_of_rank (by omega) hd hV hk ha.ne_zero hr
  let U := V ⊓ (span ℝ {w}).restrictScalars ℚ
  have hu : U ≤ V := inf_le_left
  let : FiniteDimensional ℚ U := finiteDimensional_of_le hu
  have hrU : Module.finrank ℚ U ≤ 2 := by
    by_contra! hb
    have ht := rankTest_of_line hN hw₀ (hu.trans hV) hk (fun _ hx ↦ hx.2) (by omega)
    exact hl (((hasTriple_iff_line hN hd ha hk).mp (ht.triple ha.ne_zero)).mono hu)
  have hn : ¬ W ≤ U := by
    intro h
    have he := Submodule.eq_of_le_of_finrank_le h (hrU.trans hW)
    have hw' : w ∈ U := ⟨hw, subset_span (mem_singleton _)⟩
    rw [← he] at hw'
    obtain ⟨x, hx, hxw⟩ := hw'.2
    change a • x = w at hxw
    apply hl
    apply (hasTriple_iff_line hN hd ha hk).mp
    exact ⟨x, hx, fun hz ↦ hw₀ (by rw [← hxw, hz, smul_zero]), hxw.symm ▸ hw, by rwa [hxw]⟩
  obtain ⟨_, ⟨hav, v, hv, rfl⟩, hn'⟩ := Set.not_subset.mp hn
  refine ⟨v, w, linearIndependent_fin2.mpr ⟨hw₀, ?_⟩, hv, hav, hw, haw⟩
  intro c he
  apply hn'
  refine ⟨hav, mem_span_singleton.mpr ⟨a * c, ?_⟩⟩
  change c • w = v at he
  rw [mul_smul, he]
  rfl

/-- Rational independence of the prescribed coordinates, including the period. -/
theorem powers (hN : 3 ≤ N) (hd : N.totient = 6)
    (ha : Irrational a) (hk : (a : ℂ) ∈ cyclotomicField N) :
    LinearIndependent ℚ ![(1 : ℝ), a, a ^ 2] := by
  apply LinearIndependent.of_comp (Complex.ofRealAm.restrictScalars ℚ).toLinearMap
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank]
  have he : range ((Complex.ofRealAm.restrictScalars ℚ).toLinearMap ∘ ![(1 : ℝ), a, a ^ 2]) =
      {1, (a : ℂ), (a : ℂ) ^ 2} := by
    ext z
    simp [Set.range_comp]
    tauto
  rw [he, ← realField_eq_span hN hd ha hk]
  exact (finrank_realField hN hd).symm

/-- Shift the generator by a rational number to make its product with the square
a rational combination of the generator and one. -/
theorem reduction (hN : 3 ≤ N) (hd : N.totient = 6)
    (ha : Irrational a) (hk : (a : ℂ) ∈ cyclotomicField N) :
    ∃ p q r : ℚ, a ^ 2 * (a - p) = q * a + r := by
  have h : (a : ℂ) ^ 3 ∈ (realField N).toSubmodule :=
    pow_mem (show (a : ℂ) ∈ realField N from ⟨hk, a, rfl⟩) _
  rw [realField_eq_span hN hd ha hk] at h
  obtain ⟨r, z, hz, he⟩ := mem_span_insert.mp h
  obtain ⟨q, p, rfl⟩ := mem_span_pair.mp hz
  simp only [← Rat.cast_smul_eq_qsmul ℂ, smul_eq_mul] at he
  have he' : a ^ 3 = r * (1 : ℝ) + (q * a + p * a ^ 2) := by
    apply Complex.ofReal_injective
    push_cast
    exact he
  exact ⟨p, q, r, by linarith⟩

/-- The sheared slopes retain rational independence. -/
theorem shear (hi : LinearIndependent ℚ ![(1 : ℝ), a, a ^ 2]) (p : ℚ) :
    LinearIndependent ℚ ![(1 : ℝ), a * (a - p), a - p] := by
  rw [Fintype.linearIndependent_iff] at *
  intro f hf i
  let g : Fin 3 → ℚ := ![f 0 - p * f 2, f 2 - p * f 1, f 1]
  have hg : ∑ j, g j • ![(1 : ℝ), a, a ^ 2] j = 0 := by
    rw [Fin.sum_univ_three] at hf ⊢
    change f 0 • (1 : ℝ) + f 1 • (a * (a - p)) + f 2 • (a - p) = 0 at hf
    change (f 0 - p * f 2) • (1 : ℝ) + (f 2 - p * f 1) • a + f 1 • a ^ 2 = 0
    simp only [← Rat.cast_smul_eq_qsmul ℝ, smul_eq_mul] at hf ⊢
    push_cast
    linarith
  have h₁ : f 1 = 0 := hi g hg 2
  have h₂ : f 2 - p * f 1 = 0 := hi g hg 1
  have h₀ : f 0 - p * f 2 = 0 := hi g hg 0
  simp [h₁] at h₂
  simp [h₂] at h₀
  fin_cases i <;> assumption

private theorem multiple {x : ℂ} (hx : x ∈ span ℚ S) :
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
  | smul q x _ hx =>
    obtain ⟨i, hi, hx⟩ := hx
    refine ⟨q.den * i, Nat.mul_pos q.den_pos hi, ?_⟩
    rw [mul_smul, smul_comm i q, ← Nat.cast_smul_eq_nsmul ℚ q.den, smul_smul,
      Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
    exact (span ℤ S).smul_mem _ hx

/-- Clear denominators along a direction before looking for short differences. -/
theorem clear_direction {p q r : ℚ} (he : a ^ 2 * (a - p) = q * a + r)
    (hv : v ∈ span ℚ S) (hav : a • v ∈ span ℚ S) :
    ∃ d : ℝ, 0 < d ∧ d • v ∈ span ℤ S ∧ a • d • v ∈ span ℤ S ∧
      (a - p) • d • v ∈ span ℤ S ∧ (a ^ 2 * (a - p)) • d • v ∈ span ℤ S := by
  have ht : (a - p) • v ∈ span ℚ S := by
    rw [sub_smul, Rat.cast_smul_eq_qsmul]
    exact sub_mem hav ((span ℚ S).smul_mem _ hv)
  have hz : (a ^ 2 * (a - p)) • v ∈ span ℚ S := by
    rw [he, add_smul, mul_smul, Rat.cast_smul_eq_qsmul, Rat.cast_smul_eq_qsmul]
    exact add_mem ((span ℚ S).smul_mem _ hav) ((span ℚ S).smul_mem _ hv)
  obtain ⟨i, hi, h₁⟩ := multiple hv
  obtain ⟨j, hj, h₂⟩ := multiple hav
  obtain ⟨k, hk, h₃⟩ := multiple ht
  obtain ⟨l, hl, h₄⟩ := multiple hz
  refine ⟨↑(i * j * (k * l)), by positivity, ?_, ?_, ?_, ?_⟩
  · rw [Nat.cast_smul_eq_nsmul, mul_comm, mul_smul, mul_comm i j, mul_smul j i]
    exact nsmul_mem (nsmul_mem h₁ _) _
  · rw [smul_comm, Nat.cast_smul_eq_nsmul, mul_comm, mul_smul, mul_smul i j]
    exact nsmul_mem (nsmul_mem h₂ _) _
  · rw [smul_comm, Nat.cast_smul_eq_nsmul, mul_smul, mul_comm k l, mul_smul l k]
    exact nsmul_mem (nsmul_mem h₃ _) _
  · rw [smul_comm, Nat.cast_smul_eq_nsmul, mul_smul, mul_smul k l]
    exact nsmul_mem (nsmul_mem h₄ _) _

end TDCSG.CriticalRadius.Sturmian.CubicTorus

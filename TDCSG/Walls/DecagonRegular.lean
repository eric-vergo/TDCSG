/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.DecagonOrigin

/-!
# Rational scales of the internal decagon

For p q : ℕ, a weight-zero label a with q * labelGauge a = 2 * p * (2 + (φ − 1))
exists if and only if q divides p. In particular the decagon at scale 3/2
has no weight-zero projected labels on its boundary.
-/

@[expose] public section

open Complex
open scoped goldenRatio ComplexConjugate Real

namespace TDCSG.Five.Label

/-- The sum of absolute residuals is twice the sum of the positive residuals. -/
theorem labelGauge_even {a : Label} (hw : weight a = 0) :
    ∃ m n : ℤ, labelGauge a = 2 * ((m : ℝ) + n * φ) := by
  let f := fun j ↦ (φ - 1) * (a j : ℝ) - (goldenStep a j : ℝ)
  have h : ∑ j, f j = 0 := by
    unfold f
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Int.cast_sum, ← Int.cast_sum,
      ← weight_apply, ← weight_apply, weight_goldenStep, hw]
    simp
  let s := Finset.univ.filter (fun j ↦ 0 ≤ f j)
  refine ⟨-(∑ j ∈ s, a j) - ∑ j ∈ s, goldenStep a j, ∑ j ∈ s, a j, ?_⟩
  calc
    labelGauge a = ∑ j, (|f j| + f j) := by rw [Finset.sum_add_distrib, h, add_zero]; rfl
    _ = 2 * ∑ j ∈ s, f j := by
      unfold s
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · rw [abs_of_nonneg hi, two_mul]
      · rw [abs_of_neg (lt_of_not_ge hi)]; ring
    _ = _ := by
      unfold f
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      push_cast
      ring

theorem internal_nsmul (n : ℕ) (a : Label) : internal (n • a) = (n : ℂ) * internal a := by
  induction n with
  | zero => simp [internal, Lattice.mode]
  | succ n ih => rw [succ_nsmul, internal_add, ih, Nat.cast_succ, add_mul, one_mul]

theorem labelGauge_nsmul (n : ℕ) (a : Label) : labelGauge (n • a) = n * labelGauge a := by
  unfold labelGauge
  rw [map_nsmul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_left_comm
    (φ - 1) (n : ℝ), ← mul_sub, abs_mul, Nat.abs_cast]

/-- An adjacent root realizes equality for the base decagon. -/
theorem labelGauge_adjacent (i : Fin 5) :
    labelGauge (goldenRoot 0 i) = 2 * (2 + (φ - 1)) := by
  have h := weight_goldenRoot 0 i
  rw [labelGauge_eq_internalGauge h]
  apply le_antisymm
  · have hm : proj (goldenRoot 0 i) ∈ switchLimit := proj_basis_sub_mem_switchLimit i (i + 1)
    rw [switchLimit_eq_internalGauge] at hm
    obtain ⟨b, hb, he, hg⟩ := hm
    rwa [eq_of_weight_proj (hb.trans h.symm) he] at hg
  · have hb := (internalGauge_le_iff.mp (le_refl (internalGauge (internal (goldenRoot 0 i)))))
      (i + i)
    rw [(adjacent_root_faces i).1, abs_of_pos (by have := Real.goldenRatio_pos; positivity)] at hb
    refine le_trans (le_of_eq ?_) hb
    field_simp [Real.goldenRatio_pos]
    nlinarith [Real.goldenRatio_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- A rational dilation has a boundary hit precisely at integral scales. -/
theorem labelGauge_eq_budget_iff (p q : ℕ) :
    (∃ a : Label, weight a = 0 ∧ (q : ℝ) * labelGauge a = 2 * p * (2 + (φ - 1))) ↔
      q ∣ p := by
  constructor
  · rintro ⟨a, hw, he⟩
    obtain ⟨m, n, hm⟩ := labelGauge_even hw
    rw [hm] at he
    have h : (((q : ℤ) * m - p : ℤ) : ℝ) + (((q : ℤ) * n - p : ℤ) : ℝ) * φ = 0 := by
      push_cast
      linarith
    have hd : (q : ℤ) ∣ (p : ℤ) := ⟨m, (sub_eq_zero.mp
      (eq_zero_of_add_mul_phi_eq_zero h).1).symm⟩
    exact_mod_cast hd
  · rintro ⟨n, rfl⟩
    exact ⟨n • goldenRoot 0 0, by rw [map_nsmul, weight_goldenRoot, smul_zero],
      by rw [labelGauge_nsmul, labelGauge_adjacent, Nat.cast_mul]; ring⟩

theorem labelGauge_ne_three {a : Label} (hw : weight a = 0) :
    labelGauge a ≠ 3 * (2 + (φ - 1)) := by
  intro he
  have hd : 2 ∣ (3 : ℕ) := (labelGauge_eq_budget_iff 3 2).mp
    ⟨a, hw, by rw [he]; norm_num; ring⟩
  omega

theorem internalGauge_ne_three {a : Label} (hw : weight a = 0) :
    internalGauge (internal a) ≠ 3 * (2 + (φ - 1)) := by
  rw [← labelGauge_eq_internalGauge hw]
  exact labelGauge_ne_three hw

/-- Closed strips for an arbitrary scaling of the gauge budget. -/
theorem internalGauge_le_scaled_iff {z : ℂ} (p : ℝ) :
    internalGauge z ≤ 2 * p * (2 + (φ - 1)) ↔
      ∀ i : Fin 5, |(z * conj (dir i)).re| ≤ p * (φ * √5 / 2) := by
  have hp : 0 < 4 * φ / √5 := by have := Real.goldenRatio_pos; positivity
  have he : 2 * p * (2 + (φ - 1)) = 4 * φ / √5 * (p * (φ * √5 / 2)) := by
    have h : 2 * (2 + (φ - 1)) = 4 * φ / √5 * (φ * √5 / 2) := by
      field_simp [Real.goldenRatio_pos]
      nlinarith [Real.goldenRatio_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    linear_combination p * h
  rw [internalGauge_le_iff, he]
  exact forall_congr' fun _ ↦ mul_le_mul_iff_right₀ hp

theorem internalGauge_le_three_iff {z : ℂ} :
    internalGauge z ≤ 3 * (2 + (φ - 1)) ↔
      ∀ i : Fin 5, |(z * conj (dir i)).re| ≤ 3 * (2 + φ) / 4 := by
  have h := internalGauge_le_scaled_iff (z := z) (3 / 2)
  rw [decagon_apothem, show (3 : ℝ) / 2 * (1 + φ / 2) = 3 * (2 + φ) / 4 by ring,
    show (2 : ℝ) * (3 / 2) = 3 by norm_num] at h
  exact h

theorem thirdSwitchLimit_eq_decagon :
    thirdSwitchLimit = {z | ∃ a : Label, weight a = 0 ∧ proj a = z ∧
      ∀ i : Fin 5, |(internal a * conj (dir i)).re| ≤ 3 * (2 + φ) / 4} := by
  ext z
  simp only [thirdSwitchLimit, Set.mem_ofPred_eq]
  exact exists_congr fun a ↦ and_congr_right fun hw ↦ by
    rw [labelGauge_eq_internalGauge hw, internalGauge_le_three_iff]

theorem rationalSwitchLimit_eq_decagon (p q : ℕ) :
    rationalSwitchLimit p q = {z | ∃ a : Label, weight a = 0 ∧ proj a = z ∧
      ∀ i : Fin 5, (q : ℝ) * |(internal a * conj (dir i)).re| ≤ p * (φ * √5 / 2)} := by
  ext z
  simp only [rationalSwitchLimit, Set.mem_ofPred_eq]
  refine exists_congr fun a ↦ and_congr_right fun hw ↦ and_congr_right fun _ ↦ ?_
  have hq : weight (q • a) = 0 := by rw [map_nsmul, hw, smul_zero]
  rw [← labelGauge_nsmul, labelGauge_eq_internalGauge hq, internalGauge_le_scaled_iff,
    internal_nsmul]
  apply forall_congr'
  intro i
  rw [mul_assoc, mul_re, natCast_re, natCast_im, zero_mul, sub_zero, abs_mul, Nat.abs_cast]

/-- At each positive integer scale the correspondingly scaled pentagon occurs only
at the origin. The equivalence also holds at scale zero. -/
theorem scaled_adjacent_translate_iff (p : ℕ) (z : ℂ) :
    (∀ i, z + p • proj (goldenRoot 0 i) ∈ rationalSwitchLimit p 1) ↔ z = 0 := by
  have hw (i) : weight (p • goldenRoot 0 i) = 0 := by
    rw [map_nsmul, weight_goldenRoot, smul_zero]
  constructor
  · intro h
    obtain ⟨b, hb, he, -⟩ := h 0
    let a := b - p • goldenRoot 0 0
    have ha : weight a = 0 := by unfold a; rw [map_sub, hb, hw, sub_zero]
    have hp : proj a = z := by unfold a; rw [map_sub, map_nsmul, he, add_sub_cancel_right]
    suffices a = 0 by rw [← hp, this, map_zero]
    apply eq_zero_of_scaled_components ha p
    intro i j
    have hi := h i
    rw [rationalSwitchLimit_eq_decagon] at hi
    obtain ⟨c, hc, hec, hgc⟩ := hi
    have he' : c = a + p • goldenRoot 0 i := by
      apply eq_of_weight_proj
      · rw [hc, map_add, ha, hw, add_zero]
      · rw [hec, map_add, hp, map_nsmul]
    have hg := hgc j
    rw [he', Nat.cast_one, one_mul, internal_add, internal_nsmul, add_mul, add_re,
      mul_assoc (p : ℂ), mul_re (p : ℂ), natCast_re, natCast_im, zero_mul, sub_zero] at hg
    exact hg
  · rintro rfl i
    rw [zero_add]
    refine ⟨p • goldenRoot 0 i, hw i, map_nsmul _ _ _, ?_⟩
    rw [Nat.cast_one, one_mul, labelGauge_nsmul, labelGauge_adjacent]
    exact le_of_eq (by ring)

/-- Rewriting a positive rational representation of an integer preserves uniqueness. -/
theorem rational_adjacent_translate_iff (p q : ℕ) (hq : 0 < q) (z : ℂ) :
    (∀ i, z + p • proj (goldenRoot 0 i) ∈ rationalSwitchLimit (q * p) q) ↔ z = 0 := by
  have hs : rationalSwitchLimit (q * p) q = rationalSwitchLimit p 1 := by
    ext w
    simp only [rationalSwitchLimit, Set.mem_ofPred_eq, Nat.cast_mul, Nat.cast_one, one_mul]
    refine exists_congr fun a ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [show 2 * ((q : ℝ) * p) * (2 + (φ - 1)) = q * (2 * p * (2 + (φ - 1))) by ring]
    exact mul_le_mul_iff_right₀ (by exact_mod_cast hq : (0 : ℝ) < q)
  rw [hs, scaled_adjacent_translate_iff]

end TDCSG.Five.Label

end

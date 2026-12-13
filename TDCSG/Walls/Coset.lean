/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.WindowPattern

/-!
# The four residue classes of the right layer

Under golden rescaling the right layer has labels b of weight zero with projection
5z and common residue −3^k modulo five. Its exact cost condition is
switchLength (goldenStep^[k] b - cosetOffset) ≤ 10m. The classes repeat with
period four, are pairwise disjoint, and miss every rational gauge boundary.
-/

@[expose] public section

open scoped goldenRatio

namespace TDCSG.Five.Label

/-- The weight-zero representative of five times the displacement between layers. -/
def cosetOffset : Label := (5 : ℕ) • basis 0 - (fun _ ↦ 1 : Label)

/-- The common coordinate residue of the rescaled right layer at level k. -/
def InCoset (k : ℕ) (b : Label) : Prop := ∀ j, (b j : ZMod 5) = -((3 : ZMod 5) ^ k)

private theorem three_pow_mod_four (k : ℕ) : (3 : ZMod 5) ^ (k % 4) = 3 ^ k := by
  calc
    _ = (3 : ZMod 5) ^ (k % 4 + 4 * (k / 4)) := by
      rw [pow_add, pow_mul, show (3 : ZMod 5) ^ 4 = 1 by decide, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem inCoset_mod_four (k : ℕ) (b : Label) : InCoset (k % 4) b ↔ InCoset k b := by
  simp only [InCoset, three_pow_mod_four]

theorem inCoset_add_four (k : ℕ) (b : Label) : InCoset (k + 4) b ↔ InCoset k b := by
  simp only [InCoset, pow_add, show (3 : ZMod 5) ^ 4 = 1 by decide, mul_one]

theorem InCoset.mod_four_eq {k l : ℕ} {b : Label} (hk : InCoset k b) (hl : InCoset l b) :
    k % 4 = l % 4 := by
  have hi : ∀ x y : Fin 4, (3 : ZMod 5) ^ x.val = 3 ^ y.val → x.val = y.val := by decide
  apply hi ⟨k % 4, by omega⟩ ⟨l % 4, by omega⟩
  simpa only [three_pow_mod_four] using neg_injective ((hk 0).symm.trans (hl 0))

theorem InCoset.residue_ne_zero {k : ℕ} {b : Label} (hc : InCoset k b) (j : Fin 5) :
    (b j : ZMod 5) ≠ 0 := by
  rw [hc, ← three_pow_mod_four]
  exact (by decide : ∀ i : Fin 4, -((3 : ZMod 5) ^ i.val) ≠ 0) ⟨k % 4, by omega⟩

theorem weight_cosetOffset : weight cosetOffset = 0 := by
  rw [cosetOffset, map_sub, map_nsmul, weight_basis, weight_apply]
  simp

theorem proj_cosetOffset : proj cosetOffset = 5 := by
  have hs : proj (fun _ ↦ 1) = 0 := by
    simp only [proj_apply, Int.cast_one, one_mul, dir]
    rw [Fin.sum_univ_eq_sum_range, isPrimitiveRoot_zeta.geom_sum_eq_zero (by decide)]
  rw [cosetOffset, map_sub, map_nsmul, proj_basis, dir_zero, hs]
  norm_num

theorem inCoset_cosetOffset : InCoset 0 cosetOffset := by
  intro j
  simp [cosetOffset, nsmul_eq_mul, show (5 : ZMod 5) = 0 by decide]

theorem inCoset_goldenStep_iterate_iff (k : ℕ) {b : Label} (hw : weight b = 0) :
    InCoset 0 (goldenStep^[k] b) ↔ InCoset k b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (by simp [weight_goldenStep, hw])]
    constructor
    · intro h j
      have he := congrFun (goldenStep_add_goldenStep hw) j
      rw [map_add, Pi.add_apply] at he
      rw [← he, Int.cast_add, goldenStep_apply (goldenStep b), Int.cast_add,
        h, h, h, pow_succ]
      ring
    · intro h j
      rw [goldenStep_apply, Int.cast_add, h, h, pow_succ]
      exact (by decide : ∀ x : ZMod 5, -(x * 3) + -(x * 3) = -x) _

theorem inCoset_zero_iff {d : Label} (hw : weight d = 0) :
    InCoset 0 d ↔ ∃ a : Label, weight a = 0 ∧ d = cosetOffset - (5 : ℕ) • a := by
  constructor
  · intro h
    have hd (j : Fin 5) : (5 : ℤ) ∣ cosetOffset j - d j := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      rw [Int.cast_sub, inCoset_cosetOffset, h, sub_self]
    choose a ha using hd
    have he : d = cosetOffset - (5 : ℕ) • a := by
      funext j
      rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
      specialize ha j
      omega
    refine ⟨a, ?_, he⟩
    rw [he, map_sub, weight_cosetOffset, map_nsmul, nsmul_eq_mul] at hw
    omega
  · rintro ⟨a, -, rfl⟩ j
    rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Int.cast_sub, inCoset_cosetOffset,
      Int.cast_mul, Int.cast_natCast]
    rw [show ((5 : ℕ) : ZMod 5) = 0 by decide, zero_mul, sub_zero]

private theorem offset_length (a : Label) :
    switchLength (cosetOffset - (5 : ℕ) • a - cosetOffset) = 5 * switchLength a := by
  rw [sub_right_comm, sub_self, zero_sub, switchLength_neg]
  simp only [switchLength, Pi.smul_apply, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast,
    Finset.mul_sum]

/-- Exact reindexing of the right centres, including the finite-budget offset. -/
theorem rightLayer_iff (m k : ℕ) (z : ℂ) :
    (∃ a : Label, weight a = 0 ∧ 1 - proj a = ((φ : ℂ) - 1) ^ k * z ∧
      switchLength a ≤ 2 * m) ↔
    ∃ b : Label, weight b = 0 ∧ InCoset k b ∧ proj b = 5 * z ∧
      switchLength (goldenStep^[k] b - cosetOffset) ≤ 10 * m := by
  constructor
  · rintro ⟨a, ha, hp, hl⟩
    have hw : weight (cosetOffset - (5 : ℕ) • a) = 0 := by
      rw [map_sub, weight_cosetOffset, map_nsmul, ha, smul_zero, sub_zero]
    obtain ⟨b, hb, he⟩ := (goldenStep_iterate_bijOn k).surjOn hw
    refine ⟨b, hb, (inCoset_goldenStep_iterate_iff k hb).mp ?_, ?_, ?_⟩
    · rw [he]
      exact (inCoset_zero_iff hw).mpr ⟨a, ha, rfl⟩
    · have h := congrArg proj he
      rw [proj_goldenStep_iterate, map_sub, proj_cosetOffset, map_nsmul, nsmul_eq_mul] at h
      have hn : (φ : ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_pos.mpr Real.one_lt_goldenRatio).ne'
      apply mul_left_cancel₀ (pow_ne_zero k hn)
      linear_combination h + 5 * hp
    · rw [he, offset_length]
      omega
  · rintro ⟨b, hb, hc, hp, hl⟩
    obtain ⟨a, ha, he⟩ := (inCoset_zero_iff (weight_goldenStep_iterate k hb)).mp
      ((inCoset_goldenStep_iterate_iff k hb).mpr hc)
    refine ⟨a, ha, ?_, ?_⟩
    · have h := congrArg proj he
      rw [proj_goldenStep_iterate, hp, map_sub, proj_cosetOffset, map_nsmul, nsmul_eq_mul] at h
      linear_combination -h / 5
    · rw [he, offset_length] at hl
      omega

private theorem gauge_ne_zero {k : ℕ} {b : Label} (hc : InCoset k b) : labelGauge b ≠ 0 := by
  intro he
  have hz := abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ abs_nonneg _)).mp he 0 (Finset.mem_univ _))
  have hi := (eq_zero_of_add_mul_phi_eq_zero (a := -b 0 - goldenStep b 0) (b := b 0)
    (by push_cast; linarith)).2
  exact hc.residue_ne_zero 0 (by rw [hi, Int.cast_zero])

private theorem coset_sum_ne {k : ℕ} {b : Label} (hc : InCoset k b) (s : Finset (Fin 5))
    (hs : s.Nonempty) (hlt : s.card < 5) :
    2 * ∑ j ∈ s, b j + ∑ j ∈ s, goldenStep b j ≠ 0 := by
  intro he
  have h := congrArg (Int.cast : ℤ → ZMod 5) he
  have hh (j : Fin 5) : (b j : ZMod 5) = -((3 : ZMod 5) ^ k) := hc j
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sum, goldenStep_apply, hh,
    Finset.sum_const, nsmul_eq_mul, Int.cast_zero] at h
  let x : ZMod 5 := -(3 ^ k : ZMod 5)
  have hx : x ≠ 0 := by rw [show x = (b 0 : ZMod 5) from (hc 0).symm]; exact hc.residue_ne_zero 0
  have hr : (s.card : ZMod 5) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Finset.card_pos.mpr hs) hlt
  have hn : ∀ u v : ZMod 5, u ≠ 0 → v ≠ 0 → 2 * (u * v) + u * (v + v) ≠ 0 := by decide
  exact hn _ _ hr hx h

/-- No rational budget has a boundary point in a right-layer residue class. -/
theorem InCoset.labelGauge_ne {k p q : ℕ} {b : Label} (hc : InCoset k b)
    (hw : weight b = 0) (hq : 0 < q) :
    (q : ℝ) * labelGauge b ≠ 10 * p * (2 + (φ - 1)) := by
  intro he
  let f := fun j ↦ (φ - 1) * (b j : ℝ) - (goldenStep b j : ℝ)
  have h : ∑ j, f j = 0 := by
    unfold f
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Int.cast_sum, ← Int.cast_sum,
      ← weight_apply, ← weight_apply, weight_goldenStep, hw]
    simp
  let s := Finset.univ.filter (fun j ↦ 0 ≤ f j)
  have hg : labelGauge b = 2 * ∑ j ∈ s, f j := by
    calc
      _ = ∑ j, (|f j| + f j) := by rw [Finset.sum_add_distrib, h, add_zero]; rfl
      _ = _ := by
        unfold s
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with hi
        · rw [abs_of_nonneg hi, two_mul]
        · rw [abs_of_neg (lt_of_not_ge hi)]; ring
  have hs : s.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty, mul_zero] at hg
    exact gauge_ne_zero hc hg
  have hlt : s.card < 5 := by
    have hn : s ≠ Finset.univ := by
      intro hu
      rw [hu, h, mul_zero] at hg
      exact gauge_ne_zero hc hg
    simpa using lt_of_le_of_ne (Finset.card_le_univ s)
      (mt (Finset.card_eq_iff_eq_univ s).mp hn)
  let u := ∑ j ∈ s, b j
  let v := ∑ j ∈ s, goldenStep b j
  rw [hg] at he
  unfold f at he
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Int.cast_sum, ← Int.cast_sum] at he
  have he' : (((q : ℤ) * (-u - v) - 5 * p : ℤ) : ℝ) +
      (((q : ℤ) * u - 5 * p : ℤ) : ℝ) * φ = 0 := by
    unfold u v
    push_cast at he ⊢
    linarith
  obtain ⟨h₁, h₂⟩ := eq_zero_of_add_mul_phi_eq_zero he'
  apply coset_sum_ne hc s hs hlt
  change 2 * u + v = 0
  apply mul_left_cancel₀ (show (q : ℤ) ≠ 0 by omega)
  linear_combination h₂ - h₁

theorem labelGauge_goldenStep {b : Label} (hw : weight b = 0) :
    labelGauge (goldenStep b) = φ * labelGauge b := by
  unfold labelGauge
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have he := congrFun (goldenStep_add_goldenStep hw) j
  rw [map_add, Pi.add_apply] at he
  have ht : goldenStep (goldenStep b) j = b j - goldenStep b j := by omega
  rw [ht, Int.cast_sub, show (φ - 1) * (goldenStep b j : ℝ) -
    ((b j : ℝ) - goldenStep b j) = -φ * ((φ - 1) * (b j : ℝ) - goldenStep b j) by
      linear_combination (b j : ℝ) * Real.goldenRatio_sq,
    abs_mul, abs_neg, abs_of_pos Real.goldenRatio_pos]

theorem labelGauge_goldenStep_iterate (k : ℕ) {b : Label} (hw : weight b = 0) :
    labelGauge (goldenStep^[k] b) = φ ^ k * labelGauge b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', labelGauge_goldenStep (weight_goldenStep_iterate k hw),
      ih, pow_succ', mul_assoc]

/-- Every phase contributes a right centre in the interior of every positive window. -/
theorem exists_inCoset_lt (s : ℕ) {p q : ℕ} (hp : 0 < p) (_hq : 0 < q) :
    ∃ b : Label, weight b = 0 ∧ InCoset s b ∧
      (q : ℝ) * labelGauge b < 10 * p * (2 + (φ - 1)) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((q : ℝ) * labelGauge cosetOffset)
    Real.one_lt_goldenRatio
  let k := s + 4 * n
  obtain ⟨b, hb, he⟩ := (goldenStep_iterate_bijOn k).surjOn weight_cosetOffset
  have hw : weight b = 0 := hb
  have hc := (inCoset_goldenStep_iterate_iff k hw).mp (by rw [he]; exact inCoset_cosetOffset)
  refine ⟨b, hw, ?_, ?_⟩
  · intro j
    rw [hc, show k = s + 4 * n by rfl, pow_add, pow_mul,
      show (3 : ZMod 5) ^ 4 = 1 by decide, one_pow, mul_one]
  · have ht : (q : ℝ) * labelGauge b < 1 := by
      apply lt_of_mul_lt_mul_left _ (pow_pos Real.goldenRatio_pos k).le
      rw [mul_one, mul_left_comm, ← labelGauge_goldenStep_iterate k hw, he]
      exact hn.trans_le (pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by unfold k; omega))
    have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp
    exact ht.trans (by nlinarith [Real.one_lt_goldenRatio])

end TDCSG.Five.Label

end

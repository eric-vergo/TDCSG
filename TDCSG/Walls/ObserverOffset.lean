/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ObserverPeriod
import all TDCSG.Walls.ObserverPeriod

/-!
# Alternating boundary conventions at the observer 9

For the left layer at unit scale, translating the observer from −1 to 9
adds the label Ω. Its subset sums decide all equality cases.
-/

@[expose] public section

open Filter Topology TDCSG.Five TDCSG.Five.Label
open scoped goldenRatio

namespace TDCSG.Five.Label

/-- The sum of limiting signed coordinates on a subset. -/
noncomputable def residualSum (a : Label) (s : Finset (Fin 5)) : ℝ :=
  ∑ j ∈ s, ((φ - 1) * (a j : ℝ) - (goldenStep a j : ℝ))

/-- At an even stage equality is allowed on subsets omitting zero.
At an odd stage it is allowed on the complementary family. -/
def OffsetWindow (k : ℕ) (a : Label) : Prop :=
  ∀ s, residualSum a s < 2 + (φ - 1) ∨
    (residualSum a s = 2 + (φ - 1) ∧ (0 ∈ s ↔ Odd k))

private theorem subset_budget {a : Label} (hw : weight a = 0) (m : ℕ) :
    switchLength a ≤ 2 * m ↔ ∀ s : Finset (Fin 5), ∑ j ∈ s, a j ≤ (m : ℤ) := by
  rw [weight_apply] at hw
  rw [← Int.ofNat_le, switchLength, Nat.cast_sum]
  simp only [Int.natCast_natAbs, Nat.cast_mul, Nat.cast_ofNat]
  constructor
  · intro h s
    have he : (∑ i ∈ s, a i) + ∑ i ∈ sᶜ, a i = 0 := (Finset.sum_add_sum_compl s a).trans hw
    have hh := add_le_add (Finset.sum_le_sum (s := s) fun i _ ↦ le_abs_self (a i))
      (Finset.sum_le_sum (s := sᶜ) fun i _ ↦ neg_le_abs (a i))
    rw [Finset.sum_neg_distrib, Finset.sum_add_sum_compl] at hh
    omega
  · intro h
    let s := Finset.univ.filter (fun j ↦ 0 ≤ a j)
    have he : ∑ i, |a i| = 2 * ∑ i ∈ s, a i := by
      unfold s
      rw [← show (∑ i, |a i|) + ∑ i, a i = ∑ i, |a i| by rw [hw, add_zero], ← Finset.sum_add_distrib,
        Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with hi
      · rw [abs_of_nonneg hi, two_mul]
      · rw [abs_of_neg (lt_of_not_ge hi)]
        ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (h s) (by decide)

private theorem eventually_affine_test (u v w : ℤ) :
    ∀ᶠ k : ℕ in atTop, Nat.fib k * u - Nat.fib (k + 1) * v + w ≤ 0 ↔
      (φ - 1) * (u : ℝ) < v ∨ ((φ - 1) * (u : ℝ) = v ∧ w ≤ 0) := by
  by_cases hh : (φ - 1) * (u : ℝ) = v
  · have hu : u = 0 := by
      by_contra h
      apply Real.goldenRatio_irrational.ne_rat ((v : ℚ) / u + 1)
      push_cast
      exact sub_eq_iff_eq_add.mp ((eq_div_iff (by exact_mod_cast h : (u : ℝ) ≠ 0)).mpr hh)
    have hv : v = 0 := by simpa [hu] using hh.symm
    simp [hu, hv]
  have ht := tendsto_fib_div_fib_succ_atTop
  rw [show -ψ = φ - 1 by linarith [Real.goldenRatio_add_goldenConj]] at ht
  have hw : Tendsto (fun k ↦ (w : ℝ) / Nat.fib (k + 1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ?_)
    apply tendsto_atTop_mono _ tendsto_id
    intro k
    change k ≤ Nat.fib (k + 1)
    have := Nat.le_fib_add_one (k + 1)
    omega
  let f (k : ℕ) := (Nat.fib k : ℝ) / Nat.fib (k + 1) * u + w / (Nat.fib (k + 1) : ℝ)
  have hf : Tendsto f atTop (𝓝 ((φ - 1) * (u : ℝ))) := by
    simpa only [add_zero] using (ht.mul_const (u : ℝ)).add hw
  have he (k : ℕ) : Nat.fib k * u - Nat.fib (k + 1) * v + w ≤ 0 ↔ f k ≤ v := by
    have hd : 0 < (Nat.fib (k + 1) : ℝ) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
    rw [← mul_le_mul_iff_right₀ hd, show (Nat.fib (k + 1) : ℝ) * f k =
      Nat.fib k * (u : ℝ) + w by unfold f; field_simp]
    norm_cast
    omega
  simp only [he, hh, false_and, or_false]
  rcases lt_or_gt_of_ne hh with h | h
  · filter_upwards [hf.eventually (gt_mem_nhds h)] with k hk
    exact iff_of_true (le_of_lt hk) h
  · filter_upwards [hf.eventually (lt_mem_nhds h)] with k hk
    exact iff_of_false (not_le.mpr hk) (not_lt.mpr h.le)

theorem sum_cosetOffset (s : Finset (Fin 5)) :
    ∑ j ∈ s, cosetOffset j = (if 0 ∈ s then 5 else 0) - (s.card : ℤ) := by
  simp [cosetOffset, basis_apply, nsmul_eq_mul, Finset.sum_sub_distrib]

private theorem offset_tie {a : Label} (ha : weight a = 0) {s : Finset (Fin 5)}
    (he : residualSum a s = 2 + (φ - 1)) (k : ℕ) :
    (-1 : ℤ) ^ k * (∑ j ∈ s, cosetOffset j) ≤ 0 ↔ (0 ∈ s ↔ Odd k) := by
  have hs : s.card ≠ 0 := by
    intro h
    rw [Finset.card_eq_zero.mp h, residualSum, Finset.sum_empty] at he
    linarith [Real.goldenRatio_pos]
  have hs' : s.card < 5 := by
    have hc := Finset.card_le_univ s
    rw [Fintype.card_fin] at hc
    by_contra! h
    rw [Finset.eq_univ_of_card s (by rw [Fintype.card_fin]; omega), residualSum,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Int.cast_sum, ← Int.cast_sum,
      ← weight_apply, ← weight_apply, weight_goldenStep, ha] at he
    norm_num at he
    linarith [Real.goldenRatio_pos]
  rw [sum_cosetOffset]
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow, one_mul, iff_false_intro (Nat.not_odd_iff_even.mpr h)]
    by_cases hz : 0 ∈ s <;> simp [hz]; omega
  · rw [h.neg_one_pow, neg_one_mul, iff_true_intro h]
    by_cases hz : 0 ∈ s <;> simp only [hz, ite_true, ite_false, iff_true, iff_false] <;> omega

private theorem normalized_budget {a : Label} (hw : weight a = 0) (k m : ℕ) :
    switchLength a ≤ 2 * m ↔ ∀ s : Finset (Fin 5),
      (-1 : ℤ) ^ k * (∑ j ∈ s, a j) ≤ (m : ℤ) := by
  rcases Nat.even_or_odd k with h | h
  · simpa only [h.neg_one_pow, one_mul] using subset_budget hw m
  · have he : weight (-a) = 0 := by rw [map_neg, hw, neg_zero]
    simpa only [h.neg_one_pow, neg_one_mul, switchLength_neg, Pi.neg_apply,
      Finset.sum_neg_distrib] using subset_budget he m

private theorem eventually_subset_iff {a : Label} (ha : weight a = 0) (s : Finset (Fin 5)) :
    ∀ᶠ k : ℕ in atTop,
      (-1 : ℤ) ^ (k + 1) * (∑ j ∈ s, (goldenStep^[k + 1] a + cosetOffset) j) ≤
        Nat.fib (k + 1 + 2) ↔
      residualSum a s < 2 + (φ - 1) ∨
        (residualSum a s = 2 + (φ - 1) ∧ (0 ∈ s ↔ Odd (k + 1))) := by
  let u : ℤ := (∑ j ∈ s, a j) - 1
  let v : ℤ := (∑ j ∈ s, goldenStep a j) + 2
  let w : ℤ := ∑ j ∈ s, cosetOffset j
  have hr : residualSum a s - (2 + (φ - 1)) = (φ - 1) * (u : ℝ) - v := by
    unfold residualSum u v
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    push_cast
    ring
  filter_upwards [eventually_affine_test u v w, eventually_affine_test u v (-w)] with k hp hn
  have ht : Nat.fib k * u - Nat.fib (k + 1) * v + (-1 : ℤ) ^ (k + 1) * w ≤ 0 ↔
      (φ - 1) * (u : ℝ) < v ∨
        ((φ - 1) * (u : ℝ) = v ∧ (-1 : ℤ) ^ (k + 1) * w ≤ 0) := by
    rcases Nat.even_or_odd (k + 1) with h | h
    · simpa only [h.neg_one_pow, one_mul] using hp
    · simpa only [h.neg_one_pow, neg_one_mul] using hn
  have he : (-1 : ℤ) ^ (k + 1) * (∑ j ∈ s, (goldenStep^[k + 1] a + cosetOffset) j) -
      Nat.fib (k + 1 + 2) = Nat.fib k * u - Nat.fib (k + 1) * v + (-1 : ℤ) ^ (k + 1) * w := by
    simp only [Pi.add_apply, goldenStep_iterate_succ_apply k ha, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib, Nat.fib_add_two, Nat.cast_add]
    unfold u v w
    rcases Nat.even_or_odd (k + 1) with h | h <;> rw [h.neg_one_pow] <;> ring
  rw [← sub_nonpos, he, ht]
  have hlt : (φ - 1) * (u : ℝ) < v ↔ residualSum a s < 2 + (φ - 1) := by
    constructor <;> intro h <;> linarith
  have heq : (φ - 1) * (u : ℝ) = v ↔ residualSum a s = 2 + (φ - 1) := by
    constructor <;> intro h <;> linarith
  rw [hlt, heq]
  exact or_congr Iff.rfl (and_congr_right fun h ↦ offset_tie ha h _)

/-- The offset decides all boundary ties at once for a fixed label. -/
theorem eventually_offsetWindow_iff {a : Label} (ha : weight a = 0) :
    ∀ᶠ k : ℕ in atTop, switchLength (goldenStep^[k] a + cosetOffset) ≤
      2 * Nat.fib (k + 2) ↔ OffsetWindow k a := by
  obtain ⟨N, hn⟩ := eventually_atTop.mp (eventually_all.mpr (eventually_subset_iff ha))
  filter_upwards [eventually_ge_atTop (N + 1)] with k hk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hw : weight (goldenStep^[k + 1] a + cosetOffset) = 0 := by
    rw [map_add, weight_goldenStep_iterate _ ha, weight_cosetOffset, add_zero]
  rw [normalized_budget hw (k + 1)]
  exact forall_congr' (hn k (by omega))

theorem offsetWindow_add_two (a : Label) (k : ℕ) : OffsetWindow (k + 2) a ↔ OffsetWindow k a := by
  simp only [OffsetWindow, Nat.odd_iff, Nat.add_mod_right]

end TDCSG.Five.Label

namespace TDCSG.Exterior

private theorem offset_internal_bound {a : Label} {k : ℕ}
    (hl : switchLength (goldenStep^[k] a + cosetOffset) ≤ 2 * Nat.fib (k + 2)) :
    ‖internal a‖ ≤ 2 * ((1 + switchLength cosetOffset : ℕ) : ℝ) * φ := by
  exact internal_bound_of_offset (a := a) (k := k) zero_lt_one (by simpa using hl)

private theorem offset_limit_bound {a : Label} {k : ℕ} (ha : weight a = 0)
    (hl : OffsetWindow k a) :
    ‖internal a‖ ≤ 2 * ((1 + switchLength cosetOffset : ℕ) : ℝ) * φ := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp (eventually_offsetWindow_iff ha)
  apply offset_internal_bound ((hn (k + 2 * n) (by omega)).mpr _)
  have he : Odd (k + 2 * n) ↔ Odd k := by rw [Nat.odd_iff, Nat.odd_iff]; omega
  simpa only [OffsetWindow, he] using hl

theorem observerLayer_nine_iff (k : ℕ) (z : ℂ) :
    observerLayer 9 z 1 1 k ↔ ∃ a : Label, weight a = 0 ∧ proj a = z ∧
      switchLength (goldenStep^[k] a + cosetOffset) ≤ 2 * Nat.fib (k + 2) := by
  have he : ((1 : ℕ) : ℂ) * ((9 + 1) / 2) = proj cosetOffset := by
    rw [proj_cosetOffset]
    norm_num
  rw [observerLayer_iff zero_lt_one zero_lt_one weight_cosetOffset he]
  simp only [Nat.cast_one, one_mul, mul_one, Subsingleton.elim
    (residue 1 _ + residue 1 cosetOffset) 0, true_and]

/-- The left layer at 9 eventually selects precisely the alternating window. -/
theorem eventually_observerLayer_nine_iff (R : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ R →
      (observerLayer 9 z 1 1 k ↔ ∃ a : Label, weight a = 0 ∧ proj a = z ∧ OffsetWindow k a) := by
  let B : ℝ := 2 * ((1 + switchLength cosetOffset : ℕ) : ℝ) * φ
  have hs := finite_window 0 R B
  filter_upwards [(eventually_all_finite hs).mpr
    (fun a ha ↦ eventually_offsetWindow_iff ha.1)] with k hk z hz
  rw [observerLayer_nine_iff]
  refine exists_congr fun a ↦ and_congr_right fun ha ↦ and_congr_right fun he ↦ ?_
  by_cases hu : ‖internal a‖ ≤ B
  · exact hk a ⟨ha, he.symm ▸ hz, hu⟩
  · exact iff_of_false (mt offset_internal_bound hu) (mt (offset_limit_bound ha) hu)

private theorem right_nine_coset {k : ℕ} {z : ℂ} (h : observerLayer (-9) (-z) 1 1 k) :
    ∃ a : Label, weight a = 0 ∧ proj a = 5 * z ∧ InCoset k a := by
  obtain ⟨d, hd, he, -⟩ := h
  have hw : weight (d + cosetOffset) = 0 := by rw [map_add, hd, weight_cosetOffset, zero_add]
  have hw' : weight (cosetOffset - (5 : ℕ) • (d + cosetOffset)) = 0 := by
    rw [map_sub, weight_cosetOffset, map_nsmul, hw, smul_zero, sub_zero]
  obtain ⟨a, ha, h⟩ := (goldenStep_iterate_bijOn k).surjOn hw'
  refine ⟨a, ha, ?_, (inCoset_goldenStep_iterate_iff k ha).mp ?_⟩
  · have hp := congrArg proj h
    rw [proj_goldenStep_iterate, map_sub, map_nsmul, nsmul_eq_mul, map_add,
      proj_cosetOffset, Nat.cast_ofNat] at hp
    have hn : (φ : ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_pos.mpr Real.one_lt_goldenRatio).ne'
    apply mul_left_cancel₀ (pow_ne_zero k hn)
    linear_combination hp + 5 * he / 2
  · rw [h]
    exact (inCoset_zero_iff hw').mpr ⟨_, hw, rfl⟩

/-- Points visible two stages apart, with no layer colours supplied. -/
def persistentObserver (r : ℝ) (k : ℕ) : Set ℂ :=
  observerPattern r 9 k (Nat.fib (k + 2)) ∩
    observerPattern r 9 (k + 2) (Nat.fib (k + 2 + 2))

/-- Intersecting two uncoloured observations recovers the entire alternating
left window, simultaneously on any fixed ball. -/
theorem eventually_persistentObserver_iff (R : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℝ, 0 < r → ∀ z : ℂ, ‖z‖ ≤ R →
      (z ∈ persistentObserver r k ↔ ∃ a : Label, weight a = 0 ∧ proj a = z ∧ OffsetWindow k a) := by
  have h := eventually_observerLayer_nine_iff R
  filter_upwards [h, (tendsto_add_atTop_nat 2).eventually h] with k hk hl r hr z hz
  have he (l : ℕ) : z ∈ observerPattern r 9 l (Nat.fib (l + 2)) ↔
      observerLayer 9 z 1 1 l ∨ observerLayer (-9) (-z) 1 1 l := by
    simpa only [one_mul, Nat.div_one] using observerPattern_iff hr 9 z 1 1 l
  rw [persistentObserver, Set.mem_inter_iff, he, he, hk z hz, hl z hz]
  simp only [offsetWindow_add_two]
  constructor
  · rintro ⟨h | h, hl'⟩
    · exact h
    rcases hl' with h' | h'
    · exact h'
    obtain ⟨a, ha, hp, hc⟩ := right_nine_coset h
    obtain ⟨b, hb, hp', hc'⟩ := right_nine_coset h'
    obtain rfl := eq_of_weight_proj (ha.trans hb.symm) (hp.trans hp'.symm)
    have := hc.mod_four_eq hc'
    omega
  · exact fun h ↦ ⟨.inl h, .inl h⟩

end TDCSG.Exterior

end

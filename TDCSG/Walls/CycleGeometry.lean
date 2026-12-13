/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.CycleLimit
public import TDCSG.Walls.ModelSet
import all TDCSG.Walls.ModelSet

/-!
# Geometry of the uncoloured exterior phases

For p, q > 0, observableLimit p q k = observableLimit p q l iff k % 4 = l % 4.
Distinct phases intersect in rationalSwitchLimit p q. Each phase is Delone, Meyer
and aperiodic. Each is repetitive iff q does not divide p.
-/

@[expose] public section

open Filter TDCSG.Five TDCSG.Five.Label
open scoped goldenRatio Topology Pointwise

namespace TDCSG.Exterior

private theorem five_weight {a : Label} (ha : weight a = 0) :
    weight ((5 : ℕ) • a) = 0 := by rw [map_nsmul, ha, smul_zero]

private theorem five_proj (a : Label) : proj ((5 : ℕ) • a) = 5 * proj a := by
  rw [map_nsmul, nsmul_eq_mul]
  norm_num

private theorem five_residue (a : Label) (j : Fin 5) :
    (((5 : ℕ) • a) j : ZMod 5) = 0 := by
  simp [show (5 : ZMod 5) = 0 by decide]

/-- A single physical coordinate cannot come from both layers. -/
theorem left_disjoint_rightLimit (p q k : ℕ) :
    Disjoint (rationalSwitchLimit p q) (rightLimit p q k) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨a, ha, rfl, -⟩ ⟨b, hb, hc, he, -⟩
  have h := eq_of_weight_proj (hb.trans (five_weight ha).symm)
    (he.trans (five_proj a).symm)
  exact hc.residue_ne_zero 0 (by rw [h, five_residue])

theorem rightLimit_disjoint (p q : ℕ) {k l : ℕ} (h : k % 4 ≠ l % 4) :
    Disjoint (rightLimit p q k) (rightLimit p q l) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨a, ha, hc, he, -⟩ ⟨b, hb, hd, hf, -⟩
  rw [eq_of_weight_proj (hb.trans ha.symm) (hf.trans he.symm)] at hd
  exact h (hc.mod_four_eq hd)

theorem rightLimit_nonempty {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (k : ℕ) :
    (rightLimit p q k).Nonempty := by
  obtain ⟨b, hb, hc, hg⟩ := exists_inCoset_lt k hp hq
  exact ⟨proj b / 5, b, hb, hc, by ring, hg.le⟩

theorem observableLimit_inter (p q : ℕ) {k l : ℕ} (h : k % 4 ≠ l % 4) :
    observableLimit p q k ∩ observableLimit p q l = rationalSwitchLimit p q := by
  ext z
  constructor
  · rintro ⟨hz | hz, hw | hw⟩
    · exact hz
    · exact hz
    · exact hw
    · exact (Set.disjoint_left.mp (rightLimit_disjoint p q h) hz hw).elim
  · exact fun hz ↦ ⟨Or.inl hz, Or.inl hz⟩

theorem observableLimit_add_four (p q k : ℕ) :
    observableLimit p q (k + 4) = observableLimit p q k := by
  simp only [observableLimit, rightLimit, inCoset_add_four]

/-- The four phases are distinct even after forgetting the two colours. -/
theorem observableLimit_eq_iff {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (k l : ℕ) :
    observableLimit p q k = observableLimit p q l ↔ k % 4 = l % 4 := by
  constructor
  · intro he
    by_contra h
    obtain ⟨z, hz⟩ := rightLimit_nonempty hp hq k
    have hm : z ∈ observableLimit p q k := Or.inr hz
    apply Set.disjoint_left.mp (left_disjoint_rightLimit p q k) _ hz
    rw [← observableLimit_inter p q h]
    exact ⟨hm, he ▸ hm⟩
  · intro h
    have hm (i : ℕ) : observableLimit p q (i % 4) = observableLimit p q i := by
      simp only [observableLimit, rightLimit, inCoset_mod_four]
    exact (hm k).symm.trans (by rw [h, hm])

/-- Every phase embeds at dilation five into a single rational switch window. -/
theorem observableLimit_dilate {p q k : ℕ} {z : ℂ} (hz : z ∈ observableLimit p q k) :
    5 * z ∈ rationalSwitchLimit (5 * p) q := by
  rcases hz with ⟨a, ha, rfl, hg⟩ | ⟨a, ha, -, hp, hg⟩
  · refine ⟨(5 : ℕ) • a, five_weight ha, five_proj _, ?_⟩
    rw [labelGauge_nsmul, Nat.cast_mul]
    norm_num
    linarith
  · refine ⟨a, ha, hp, ?_⟩
    rw [Nat.cast_mul]
    norm_num
    linarith

private theorem discrete_of_dilate {S T : Set ℂ} (hd : UniformlyDiscrete T)
    (h : ∀ z ∈ S, 5 * z ∈ T) : UniformlyDiscrete S := by
  obtain ⟨δ, hδ, hs⟩ := hd
  refine ⟨δ / 5, by positivity, fun x hx y hy hne ↦ ?_⟩
  have ht := hs _ (h _ hx) _ (h _ hy) (mt (mul_left_cancel₀ (by norm_num : (5 : ℂ) ≠ 0)) hne)
  rw [← mul_sub, norm_mul] at ht
  norm_num at ht
  linarith

theorem observableLimit_delone_meyer {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (k : ℕ) :
    IsDelone (observableLimit p q k) ∧ IsMeyer (observableLimit p q k) := by
  have hd : RelativelyDense (observableLimit p q k) :=
    (dense_limit p q hp).mono Set.subset_union_left
  have hb := boundedLift_limit (5 * p) q hq
  refine ⟨⟨hd, discrete_of_dilate hb.discrete fun _ ↦ observableLimit_dilate⟩,
    hd, discrete_of_dilate hb.sub.discrete ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact ⟨_, observableLimit_dilate hx, _, observableLimit_dilate hy, (mul_sub _ _ _).symm⟩

/-- A whole arithmetic progression through the origin forces the step to vanish. -/
theorem observableLimit_progression {p q k : ℕ} (hq : 0 < q) {t : ℂ}
    (h : ∀ n : ℕ, n • t ∈ observableLimit p q k) : t = 0 := by
  have hb := boundedLift_limit (5 * p) q hq
  obtain ⟨a, ha, he, -⟩ := hb _ (observableLimit_dilate (show t ∈ observableLimit p q k by
    simpa using h 1))
  suffices hi : internal a = 0 by
    rw [internal_inj_zero ha hi, map_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num)
  by_contra hn
  obtain ⟨n, hn'⟩ := exists_nat_gt (2 * ((5 * p : ℕ) : ℝ) * φ / ‖internal a‖)
  obtain ⟨b, hw, hp, hi⟩ := hb _ (observableLimit_dilate (h n))
  have he' : b = n • a := eq_of_weight_proj (by rw [map_nsmul, ha, smul_zero, hw])
    (by rw [map_nsmul, he, hp, mul_smul_comm])
  rw [he', internal_nsmul, norm_mul, Complex.norm_natCast] at hi
  exact ((div_lt_iff₀ (norm_pos_iff.mpr hn)).mp hn').not_ge hi

theorem observableLimit_aperiodic (p : ℕ) {q : ℕ} (hq : 0 < q) (k : ℕ) :
    IsAperiodic (observableLimit p q k) := by
  intro t ht
  apply observableLimit_progression (p := p) (k := k) hq
  intro n
  induction n with
  | zero =>
    rw [zero_smul]
    refine Or.inl ⟨0, map_zero _, map_zero _, ?_⟩
    simp only [labelGauge, map_zero, Pi.zero_apply, Int.cast_zero, mul_zero, sub_zero, abs_zero,
      Finset.sum_const_zero]
    exact mul_nonneg (by positivity) (by linarith [Real.goldenRatio_pos])
  | succ n ih => rw [succ_nsmul]; exact (ht _).mp ih

/-- At integral scales the five adjacent-root offsets occur together only at the origin. -/
theorem observable_adjacent_translate_iff (p : ℕ) {q : ℕ} (hq : 0 < q) (k : ℕ) (z : ℂ) :
    (∀ i, z + p • proj (goldenRoot 0 i) ∈ observableLimit (q * p) q k) ↔ z = 0 := by
  constructor
  · intro h
    have he : 5 * z = 0 := by
      apply (rational_adjacent_translate_iff (5 * p) q hq _).mp
      intro i
      have hm := observableLimit_dilate (h i)
      rw [mul_left_comm 5 q p, mul_add] at hm
      simpa only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hm
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  · intro h i
    exact Or.inl ((rational_adjacent_translate_iff p q hq z).mpr h i)

theorem observableLimit_not_repetitive (p : ℕ) {q : ℕ} (hq : 0 < q) (k : ℕ) :
    ¬ IsRepetitive (observableLimit (q * p) q k) := by
  intro h
  obtain ⟨R, -, hR⟩ := h 0 (p * shortChord)
    (mul_nonneg (Nat.cast_nonneg _) shortChord_pos.le)
  obtain ⟨t, ht, hd⟩ := hR ((R + 1 : ℝ) : ℂ)
  have he : t = 0 := by
    apply (observable_adjacent_translate_iff p hq k t).mp
    intro i
    rw [add_comm]
    apply (ht _ ?_).mp
    · simpa using (observable_adjacent_translate_iff p hq k 0).mpr rfl i
    · rw [sub_zero, nsmul_eq_mul, norm_mul, Complex.norm_natCast, norm_proj_goldenRoot,
        pow_zero, mul_one]
  rw [he, sub_zero, Complex.norm_real, Real.norm_eq_abs] at hd
  linarith [le_abs_self (R + 1)]

private theorem stable_coset_gauge {p q k : ℕ} (hq : 0 < q) {a : Label}
    (ha : weight a = 0) (hc : InCoset k a) :
    ∀ᶠ u : ℂ in 𝓝 0, (q : ℝ) * internalGauge (internal a) ≤ 10 * p * (2 + (φ - 1)) ↔
      (q : ℝ) * internalGauge (internal a + u) ≤ 10 * p * (2 + (φ - 1)) := by
  have hn := hc.labelGauge_ne (p := p) ha hq
  rw [labelGauge_eq_internalGauge ha] at hn
  have ht : Tendsto (fun u : ℂ ↦ (q : ℝ) * internalGauge (internal a + u)) (𝓝 0)
      (𝓝 ((q : ℝ) * internalGauge (internal a))) := by
    have hc' : Continuous fun u : ℂ ↦ (q : ℝ) * internalGauge (internal a + u) :=
      continuous_const.mul (continuous_internalGauge.comp (continuous_const.add continuous_id))
    simpa using hc'.tendsto 0
  rcases hn.lt_or_gt with hl | hg
  · exact (ht.eventually (gt_mem_nhds hl)).mono fun _ hu ↦ iff_of_true hl.le hu.le
  · exact (ht.eventually (lt_mem_nhds hg)).mono fun _ hu ↦ iff_of_false hg.not_ge hu.not_ge

private theorem right_mem {p q k : ℕ} {a : Label} {z : ℂ} (ha : weight a = 0)
    (hc : InCoset k a) (he : proj a = 5 * z) :
    z ∈ rightLimit p q k ↔ (q : ℝ) * internalGauge (internal a) ≤ 10 * p * (2 + (φ - 1)) := by
  rw [← labelGauge_eq_internalGauge ha]
  constructor
  · rintro ⟨b, hb, -, hf, hg⟩
    rwa [eq_of_weight_proj (hb.trans ha.symm) (hf.trans he.symm)] at hg
  · exact fun hg ↦ ⟨a, ha, hc, he, hg⟩

private theorem right_bound {p q k : ℕ} (hq : 0 < q) {a : Label} {z : ℂ}
    (ha : weight a = 0) (he : proj a = 5 * z) (hm : z ∈ rightLimit p q k) :
    ‖internal a‖ ≤ 2 * ((5 * p : ℕ) : ℝ) * φ := by
  obtain ⟨b, hb, hf, hi⟩ := boundedLift_limit _ _ hq _ (observableLimit_dilate
    (show z ∈ observableLimit p q k from Or.inr hm))
  rwa [eq_of_weight_proj (hb.trans ha.symm) (hf.trans he.symm)] at hi

/-- All four right layers have common exact returns, even at integral scales. -/
private theorem stable_right (p : ℕ) {q : ℕ} (hq : 0 < q) (R : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : Label, weight b = 0 → ‖internal b‖ < δ →
      ∀ k : ℕ, ∀ z : ℂ, ‖z‖ ≤ R → (z ∈ rightLimit p q k ↔ z + proj b ∈ rightLimit p q k) := by
  let B := 2 * ((5 * p : ℕ) : ℝ) * φ
  have hs := (finite_window 0 (5 * R) (B + 1)).inter_of_left
    {a : Label | ∃ k, InCoset k a}
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp
    ((eventually_all_finite hs).mpr (fun a ha ↦
      stable_coset_gauge (p := p) hq ha.1.1 (Exists.choose_spec ha.2)))
  refine ⟨min ε 1 / 5, by positivity, fun b hb hi k z hz ↦ ?_⟩
  have ht : ‖internal ((5 : ℕ) • b)‖ < min ε 1 := by
    rw [internal_nsmul, norm_mul, Complex.norm_natCast]
    rw [Nat.cast_ofNat, mul_comm]
    exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mp hi
  have hm (a : Label) (ha : weight a = 0) (hc : InCoset k a) (hp : proj a = 5 * z) :
      z ∈ rightLimit p q k ↔ z + proj b ∈ rightLimit p q k := by
    have hw : weight (a + (5 : ℕ) • b) = 0 := by rw [map_add, ha, five_weight hb, add_zero]
    have hp' : proj (a + (5 : ℕ) • b) = 5 * (z + proj b) := by
      rw [map_add, hp, five_proj, mul_add]
    have hc' : InCoset k (a + (5 : ℕ) • b) := by
      intro j
      rw [Pi.add_apply, Int.cast_add, five_residue, add_zero, hc]
    by_cases hu : ‖internal a‖ ≤ B + 1
    · have hr : ‖proj a‖ ≤ 5 * R := by
        rw [hp, norm_mul]
        norm_num
        linarith
      rw [right_mem ha hc hp, right_mem hw hc' hp', internal_add]
      exact he (y := internal ((5 : ℕ) • b)) (by simpa using (lt_min_iff.mp ht).1)
        a ⟨⟨ha, hr, hu⟩, k, hc⟩
    refine iff_of_false (fun h ↦ hu ((right_bound hq ha hp h).trans
      (le_add_of_nonneg_right zero_le_one))) (fun h ↦ hu ?_)
    have hh := right_bound hq hw hp' h
    rw [internal_add] at hh
    exact (le_of_eq (congrArg norm (add_sub_cancel_right (internal a)
      (internal ((5 : ℕ) • b))).symm)).trans
        ((norm_sub_le _ _).trans (add_le_add hh (lt_min_iff.mp ht).2.le))
  constructor
  · intro h
    obtain ⟨a, ha, hc, hp, -⟩ := id h
    exact (hm a ha hc hp).mp h
  · intro h
    obtain ⟨a, ha, hc, hp, -⟩ := id h
    refine (hm (a - (5 : ℕ) • b) ?_ ?_ ?_).mpr h
    · rw [map_sub, ha, five_weight hb, sub_zero]
    · intro j
      rw [Pi.sub_apply, Int.cast_sub, five_residue, sub_zero, hc]
    · rw [map_sub, hp, five_proj, mul_add, add_sub_cancel_right]

/-- A single relatively dense set of translations repeats all phases simultaneously. -/
theorem observableLimit_common_returns {p q : ℕ} (hq : 0 < q) (h : ¬ q ∣ p)
    (c : ℂ) (r : ℝ) :
    RelativelyDense {t | ∀ k : ℕ, t ∈ patchReturns (observableLimit p q k) c r} := by
  obtain ⟨δ, hδ, hd⟩ := stable_right p hq (r + ‖c‖)
  obtain ⟨ε, hε, he⟩ := stable_labels hq h (r + ‖c‖)
  apply (relativelyDense_internalDisk (lt_min hδ hε)).mono
  rintro _ ⟨b, hb, rfl, hi⟩ k z hz
  have hr : ‖z‖ ≤ r + ‖c‖ := by
    calc
      ‖z‖ = ‖z - c + c‖ := by rw [sub_add_cancel]
      _ ≤ r + ‖c‖ := (norm_add_le _ _).trans (add_le_add_left hz _)
  obtain ⟨hi₁, hi₂⟩ := lt_min_iff.mp hi
  refine or_congr ?_ (hd b hb hi₁ k z hr)
  have hm (a : Label) (ha : weight a = 0) (hp : proj a = z) :
      z ∈ rationalSwitchLimit p q ↔ z + proj b ∈ rationalSwitchLimit p q := by
    have ht := he b hb hi₂ a ha (by rwa [hp])
    rwa [map_add, hp] at ht
  constructor
  · intro hs
    obtain ⟨a, ha, hp, -⟩ := boundedLift_limit p q hq _ hs
    exact (hm a ha hp).mp hs
  · intro hs
    obtain ⟨a, ha, hp, -⟩ := boundedLift_limit p q hq _ hs
    exact (hm (a - b) (by rw [map_sub, ha, hb, sub_zero])
      (by rw [map_sub, hp, add_sub_cancel_right])).mpr hs

theorem observableLimit_repetitive_iff (p q k : ℕ) (hq : 0 < q) :
    IsRepetitive (observableLimit p q k) ↔ ¬ q ∣ p := by
  constructor
  · rintro hr ⟨n, rfl⟩
    exact observableLimit_not_repetitive n hq k hr
  · intro h c r _
    exact (observableLimit_common_returns hq h c r).mono (fun _ ht ↦ ht k)

/-- Uncoloured observable phases are aperiodic Meyer sets, repetitive precisely at
nonintegral rational scales. -/
theorem observableLimit_modelSet (p q k : ℕ) (hp : 0 < p) (hq : 0 < q) :
    IsDelone (observableLimit p q k) ∧ IsMeyer (observableLimit p q k) ∧
    IsAperiodic (observableLimit p q k) ∧ (IsRepetitive (observableLimit p q k) ↔ ¬ q ∣ p) := by
  obtain ⟨hd, hm⟩ := observableLimit_delone_meyer hp hq k
  exact ⟨hd, hm, observableLimit_aperiodic p hq k, observableLimit_repetitive_iff p q k hq⟩

private theorem gauge_neg (a : Label) : labelGauge (-a) = labelGauge a := by
  unfold labelGauge
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_neg, Pi.neg_apply, Pi.neg_apply, Int.cast_neg, Int.cast_neg, mul_neg, neg_sub_neg,
    abs_sub_comm]

private theorem mem_neg_phase {p q k : ℕ} {z : ℂ} (h : z ∈ observableLimit p q k) :
    -z ∈ observableLimit p q (k + 2) := by
  rcases h with ⟨a, ha, rfl, hg⟩ | ⟨a, ha, hc, hp, hg⟩
  · exact Or.inl ⟨-a, by rw [map_neg, ha, neg_zero], map_neg _ _, by rwa [gauge_neg]⟩
  · refine Or.inr ⟨-a, by rw [map_neg, ha, neg_zero], ?_,
      by rw [map_neg, hp, mul_neg], by rwa [gauge_neg]⟩
    intro j
    rw [Pi.neg_apply, Int.cast_neg, hc, pow_add, show (3 : ZMod 5) ^ 2 = -1 by decide,
      mul_neg_one]

/-- Opposite phases are related by central inversion. -/
theorem observableLimit_add_two (p q k : ℕ) :
    observableLimit p q (k + 2) = -observableLimit p q k := by
  ext z
  change z ∈ observableLimit p q (k + 2) ↔ -z ∈ observableLimit p q k
  constructor
  · intro h
    rw [← observableLimit_add_four p q k]
    exact mem_neg_phase h
  · intro h
    simpa using mem_neg_phase h

/-- A single fixed observation disk detects the stage modulo four in every sufficiently
late finite pattern, uniformly in both positive disk radii. -/
theorem eventually_observablePattern_eq_iff {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∃ R : ℝ, 0 < R ∧ ∃ N : ℕ, ∀ k ≥ N, ∀ l ≥ N, ∀ r s : ℝ, 0 < r → 0 < s →
      (observablePattern r k (p * Nat.fib (k + 2) / q) ∩ Metric.closedBall 0 R =
        observablePattern s l (p * Nat.fib (l + 2) / q) ∩ Metric.closedBall 0 R ↔
        k % 4 = l % 4) := by
  choose z hz using fun k ↦ rightLimit_nonempty hp hq k
  let R := (∑ i ∈ Finset.range 4, ‖z i‖) + 1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_observablePattern_eq p q hq R)
  refine ⟨R, by unfold R; positivity, N, fun k hk l hl r s hr hs ↦ ?_⟩
  rw [hN k hk r hr, hN l hl s hs]
  constructor
  · intro he
    by_contra h
    have hw : z (k % 4) ∈ rightLimit p q k := by
      simpa only [rightLimit, inCoset_mod_four] using hz (k % 4)
    have hm : z (k % 4) ∈ observableLimit p q k ∩ Metric.closedBall 0 R := by
      refine ⟨Or.inr hw, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (Finset.single_le_sum (f := fun i ↦ ‖z i‖) (fun i _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr (Nat.mod_lt k (by decide : 0 < 4)))).trans
          (le_add_of_nonneg_right zero_le_one)
    rw [he] at hm
    apply Set.disjoint_left.mp (left_disjoint_rightLimit p q k) _ hw
    rw [← observableLimit_inter p q h]
    exact ⟨Or.inr hw, hm.1⟩
  · intro h
    rw [(observableLimit_eq_iff hp hq k l).mpr h]

end TDCSG.Exterior

end

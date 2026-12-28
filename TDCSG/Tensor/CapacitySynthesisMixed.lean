/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Supercritical.FirstRadius
import TDCSG.Finiteness
import TDCSG.Monotonicity
import Mathlib.Analysis.InnerProductSpace.Basic
import TDCSG.SmallRadii
import TDCSG.BoundaryContact

/-! # The first infinite orbit with a half-turn generator -/

@[expose] public section

open Complex Metric Set TDCSG.Supercritical
open scoped Real

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

variable {a b n : ℕ} {r s : ℝ} {p c : ℂ}

/-- An order zero generator is trivial. Normalizing it to order one for
the arithmetic test also covers the degenerate cases of the orbit theorem. -/
theorem large_order (hi : (orbit a b r r p).Infinite) : 2 < a ∨ 2 < b := by
  by_contra! h
  have hl : Nat.lcm (max 1 a) (max 1 b) ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
    have ha := h.1
    have hb := h.2
    interval_cases a <;> interval_cases b <;> decide
  have aux {k : ℕ} {c : ℂ} {G : Subgroup (Equiv.Perm ℂ)} (hd : diskPerm (max 1 k) c r ∈ G) :
      diskPerm k c r ∈ G := by
    cases k with
    | zero =>
      have he : diskPerm 0 c r = 1 := by ext1; rw [diskPerm_apply, diskRotation_zero]; rfl
      rw [he]
      exact G.one_mem
    | succ k => simpa using hd
  have hs : GG a b r r ≤ GG (max 1 a) (max 1 b) r r := by
    rw [GG_eq_closure, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact aux (c := leftCenter) (permA_mem_GG _ _ _ _)
    · exact aux (c := rightCenter) (permB_mem_GG _ _ _ _)
  have := finite_GG hl r r
  exact (not_finite_iff_infinite.mpr (infinite_GG_of_infinite_orbit hi))
    (Finite.of_injective (Subgroup.inclusion hs) (Subgroup.inclusion_injective hs))

private theorem half (z : ℂ) : rotation 2 c z = 2 * c - z := by
  rw [rotation, show -(2 * π * I / (2 : ℕ)) = -(π * I) by push_cast; ring,
    exp_neg, exp_pi_mul_I]
  ring

private noncomputable def lift (c z : ℂ) : ℂ := c * (2 * z - 1)

private theorem lift_dist (hc : ‖c‖ = 1) (z : ℂ) :
    dist (lift c z) c = 2 * dist z rightCenter := by
  rw [dist_eq_norm, show lift c z - c = c * (2 * (z - rightCenter)) by
    unfold lift rightCenter; ring, norm_mul, hc, one_mul, norm_mul, Complex.norm_two,
    ← dist_eq_norm]

private theorem reflect (z : ℂ) : dist (-z) rightCenter = dist z leftCenter := by
  simpa [leftCenter, rightCenter] using dist_neg_neg z (-1 : ℂ)

private theorem lift_half (z : ℂ) : rotation 2 (-c) (lift c z) = lift c (-z) := by
  rw [half]
  unfold lift
  ring

private theorem lift_right (n : ℕ) (z : ℂ) :
    rotation n c (lift c z) = lift c (rotation n rightCenter z) := by
  unfold lift rotation rightCenter
  ring

private theorem lift_left (n : ℕ) (z : ℂ) :
    rotation n c (lift c (-z)) = lift c (-(rotation n leftCenter z)) := by
  unfold lift rotation leftCenter
  ring

variable {h R L : ℝ}

private theorem in_middle (hc : ‖c‖ = 1) {z : ℂ} (hl : dist z leftCenter ≤ s)
    (hr : dist z rightCenter ≤ s) (hh : 0 ≤ h) (hs : 4 * s ^ 2 ≤ h ^ 2 + 4) :
    dist (lift c z) (-c) ≤ h := by
  rw [dist_eq_norm, show lift c z - -c = c * (2 * z) by unfold lift; ring,
    norm_mul, hc, one_mul, norm_mul, Complex.norm_two]
  rw [dist_eq_norm, leftCenter, sub_neg_eq_add] at hl
  rw [dist_eq_norm, rightCenter] at hr
  have he := parallelogram_law_with_norm ℝ z 1
  rw [norm_one] at he
  nlinarith only [hh, he, hs, pow_le_pow_left₀ (norm_nonneg _) hl 2,
    pow_le_pow_left₀ (norm_nonneg _) hr 2]

/-- With the seed in the overlap, switch signs only upon changing disks.
Every point in the right disk is represented with positive sign and every
point in the left disk with negative sign. -/
theorem halfTurn_transfer (hp : p ∈ overlap s) (hi : (orbit n n s s p).Infinite) (hc : ‖c‖ = 1)
    (ha : diskPerm 2 (-c) h ∈ GG a b L R) (hb : diskPerm n c (2 * s) ∈ GG a b L R)
    (hh : 0 ≤ h) (hs : 4 * s ^ 2 ≤ h ^ 2 + 4) : (orbit a b L R (c * (2 * p - 1))).Infinite := by
  have hf : Function.Injective (lift c) := by
    intro x y he
    have hn : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; norm_num)
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
      (sub_left_inj.mp (mul_left_cancel₀ hn he))
  let S := orbit a b L R (lift c p)
  have turn {k : ℕ} {d z : ℂ} {t : ℝ} (hg : diskPerm k d t ∈ GG a b L R)
      (hz : z ∈ S) (hd : dist z d ≤ t) : rotation k d z ∈ S := by
    have := apply_mem_orbit hg hz
    rwa [diskPerm_apply, diskRotation_of_mem (mem_closedBall.mpr hd)] at this
  let T := {z | (dist z leftCenter ≤ s ∨ dist z rightCenter ≤ s) ∧
    (dist z leftCenter ≤ s → lift c (-z) ∈ S) ∧ (dist z rightCenter ≤ s → lift c z ∈ S)}
  have right (z : ℂ) (hd : dist z rightCenter ≤ s) (hz : lift c z ∈ S) : z ∈ T := by
    refine ⟨.inr hd, fun h ↦ ?_, fun _ ↦ hz⟩
    simpa only [lift_half] using turn ha hz (in_middle hc h hd hh hs)
  have left (z : ℂ) (hd : dist z leftCenter ≤ s) (hz : lift c (-z) ∈ S) : z ∈ T := by
    refine ⟨.inl hd, fun _ ↦ hz, fun h ↦ ?_⟩
    have he : dist (-z) leftCenter = dist z rightCenter := by
      simpa using (reflect (-z)).symm
    simpa only [lift_half, neg_neg] using turn ha hz
      (in_middle hc (he.trans_le h) ((reflect z).trans_le hd) hh hs)
  intro hfin
  have hT : T.Finite := by
    refine ((hfin.preimage hf.injOn).union
      (hfin.preimage (hf.comp neg_injective).injOn)).subset ?_
    rintro z ⟨h | h, hl, hd⟩
    · exact .inr (hl h)
    · exact .inl (hd h)
  apply hi
  refine hT.subset (orbit_subset (right p hp.2 (mem_orbit_self _ _ _ _ _)) ?_ ?_)
  · apply diskPerm_mem_preserving_of_finite hT
    intro z hz hd
    apply left _ ((dist_rotation ..).trans_le hd)
    rw [← lift_left]
    apply turn hb (hz.2.1 hd)
    rw [lift_dist hc, reflect]
    exact mul_le_mul_of_nonneg_left hd (by norm_num)
  · apply diskPerm_mem_preserving_of_finite hT
    intro z hz hd
    apply right _ ((dist_rotation ..).trans_le hd)
    rw [← lift_right]
    apply turn hb (hz.2.2 hd)
    rw [lift_dist hc]
    exact mul_le_mul_of_nonneg_left hd (by norm_num)

/-- Project a mixed orbit onto one equal-order orbit with a sign bit.
No overlap condition is needed in this direction. -/
private theorem project (h : ℝ) (hc : ‖c‖ = 1) (hf : (orbit n n s s p).Finite) :
    ∃ S : Set ℂ, S.encard ≤ 2 * (orbit n n s s p).encard ∧ lift c p ∈ S ∧
      diskPerm 2 (-c) h ∈ preserving S ∧ diskPerm n c (2 * s) ∈ preserving S := by
  let O := orbit n n s s p
  let S := lift c '' O ∪ (fun z ↦ lift c (-z)) '' O
  have hs : S.Finite := (hf.image _).union (hf.image _)
  refine ⟨S, ?_, .inl ⟨_, mem_orbit_self .., rfl⟩, ?_, ?_⟩
  · rw [two_mul]
    exact (encard_union_le ..).trans (add_le_add (encard_image_le _ _) (encard_image_le _ _))
  · apply diskPerm_mem_preserving_of_finite hs
    rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) _
    · exact .inr ⟨z, hz, (lift_half z).symm⟩
    · exact .inl ⟨z, hz, by rw [lift_half, neg_neg]⟩
  · apply diskPerm_mem_preserving_of_finite hs
    rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) hd
    · rw [mem_closedBall, lift_dist hc, mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)] at hd
      have h := apply_mem_orbit (permB_mem_GG n n s s) hz
      rw [permB_apply, genB, diskRotation_of_mem (mem_closedBall.mpr hd)] at h
      exact .inl ⟨_, h, (lift_right n z).symm⟩
    · rw [mem_closedBall, lift_dist hc, reflect,
        mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)] at hd
      have h := apply_mem_orbit (permA_mem_GG n n s s) hz
      rw [permA_apply, genA, diskRotation_of_mem (mem_closedBall.mpr hd)] at h
      exact .inr ⟨_, h, (lift_left n z).symm⟩

/-- For either order of the disks the right test on the unfolded orbit has
half the radius of the non-half-turn disk. Projection ignores the other radius. -/
private theorem projects (hi : (orbit a b L R (lift c p)).Infinite) (hc : ‖c‖ = 1)
    (h : ℝ) (he : ∀ S : Set ℂ, diskPerm 2 (-c) h ∈ preserving S →
      diskPerm n c (2 * s) ∈ preserving S → GG a b L R ≤ preserving S) :
    (orbit n n s s p).Infinite := by
  intro hf
  obtain ⟨S, hs, hp, ha, hb⟩ := project h hc hf
  apply hi
  have hfin : S.Finite := finite_of_encard_le_coe (k := 2 * (orbit n n s s p).ncard) (by
    push_cast
    rwa [hf.cast_ncard_eq])
  apply hfin.subset
  rintro _ ⟨g, hg, rfl⟩
  exact (he S ha hb hg _ hp).1

theorem left_halfTurn_iff (hp : p ∈ overlap s) (hh : 0 ≤ h)
    (hs : 4 * s ^ 2 ≤ h ^ 2 + 4) :
    (orbit 2 n h (2 * s) (2 * p - 1)).Infinite ↔ (orbit n n s s p).Infinite := by
  rw [show 2 * p - 1 = lift 1 p by simp [lift]]
  exact ⟨fun hi ↦ projects hi (by simp) h (fun _ ↦ GG_le_preserving),
    fun hi ↦ halfTurn_transfer hp hi (by simp) (permA_mem_GG 2 n h _)
      (permB_mem_GG 2 n h _) hh hs⟩

theorem right_halfTurn_iff (hp : p ∈ overlap s) (hh : 0 ≤ h)
    (hs : 4 * s ^ 2 ≤ h ^ 2 + 4) :
    (orbit n 2 (2 * s) h (1 - 2 * p)).Infinite ↔ (orbit n n s s p).Infinite := by
  rw [show 1 - 2 * p = lift (-1) p by simp [lift]]
  exact ⟨fun hi ↦ projects hi (by simp) h (by
    rw [neg_neg]
    exact fun _ ha hb ↦ GG_le_preserving hb ha),
    fun hi ↦ halfTurn_transfer hp hi (by simp) (by rw [neg_neg]; exact permB_mem_GG n 2 _ h)
      (permA_mem_GG n 2 _ h) hh hs⟩

private theorem group_project (hi : Infinite (GG a b L R)) (hc : ‖c‖ = 1)
    (h : ℝ) (he : ∀ S : Set ℂ, diskPerm 2 (-c) h ∈ preserving S →
      diskPerm n c (2 * s) ∈ preserving S → GG a b L R ≤ preserving S) :
    Infinite (GG n n s s) := by
  apply not_finite_iff_infinite.mp
  intro hf
  apply not_finite_iff_infinite.mpr hi
  apply finite_of_encard_orbit_le (2 * Nat.card (GG n n s s))
  intro z
  let q := (z / c + 1) / 2
  have hq : lift c q = z := by
    have hn : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; norm_num)
    unfold lift q
    field_simp
    ring
  have hb := encard_orbit_le_card n n s s q
  obtain ⟨S, hs, hp, ha, hd⟩ := project h hc (finite_of_encard_le_coe hb)
  rw [hq] at hp
  have hsub : orbit a b L R z ⊆ S := by
    rintro _ ⟨g, hg, rfl⟩
    exact (he S ha hd hg _ hp).1
  push_cast
  exact (encard_mono hsub).trans (hs.trans (mul_le_mul_right hb _))

/-- Projection works even if the half-turn disk is arbitrarily large. -/
theorem halfTurn_lower {n : ℕ} {s h : ℝ}
    (hi : Infinite (GG 2 n h (2 * s)) ∨ Infinite (GG n 2 (2 * s) h)) :
    Infinite (GG n n s s) := by
  rcases hi with hi | hi
  · exact group_project hi (c := 1) (by simp) h (fun _ ↦ GG_le_preserving)
  · exact group_project hi (c := -1) (by simp) h (by
      rw [neg_neg]
      exact fun _ ha hb ↦ GG_le_preserving hb ha)

/-- The whole interval of half-turn radii covering the unfolded overlap
gives the same criterion in either orientation. -/
theorem halfTurn_groups {s h : ℝ} (n : ℕ) (hh : 0 ≤ h) (hs : 4 * s ^ 2 ≤ h ^ 2 + 4) :
    (Infinite (GG 2 n h (2 * s)) ↔ Infinite (GG n n s s)) ∧
    (Infinite (GG n 2 (2 * s) h) ↔ Infinite (GG n n s s)) := by
  have liftBoth (hi : Infinite (GG n n s s)) :
      Infinite (GG 2 n h (2 * s)) ∧ Infinite (GG n 2 (2 * s) h) := by
    obtain ⟨p, hp, ht⟩ := hasInfinite_overlap_iff_closedUnion.mpr
      (hasInfinite_closedUnion_iff.mpr hi)
    exact ⟨infinite_GG_of_infinite_orbit ((left_halfTurn_iff hp hh hs).mpr ht),
      infinite_GG_of_infinite_orbit ((right_halfTurn_iff hp hh hs).mpr ht)⟩
  exact ⟨⟨fun hi ↦ halfTurn_lower (.inl hi), fun hi ↦ (liftBoth hi).1⟩,
    ⟨fun hi ↦ halfTurn_lower (.inr hi), fun hi ↦ (liftBoth hi).2⟩⟩

/-- The factor of two is exact for both half-turn placements. -/
theorem first_halfTurn {n : ℕ} (hd : Admissible n n) :
    firstRadius 2 n = 2 * firstRadius n n ∧ firstRadius n 2 = 2 * firstRadius n n := by
  have aux {a b : ℕ}
      (he : ∀ s : ℝ, 0 < s → (Infinite (GG a b (2 * s) (2 * s)) ↔ Infinite (GG n n s s))) :
      firstRadius a b = 2 * firstRadius n n := by
    apply le_antisymm
    · have hp := zero_lt_one.trans (one_lt_firstRadius hd)
      exact csInf_le bddBelow_positiveRadii ⟨by positivity, hasInfinite_closedUnion_iff.mpr
        ((he _ hp).mpr (hasInfinite_closedUnion_iff.mp (hasInfinite_firstRadius hd)))⟩
    · have hp := zero_lt_one.trans (one_lt_firstRadius hd)
      refine le_csInf ⟨2 * firstRadius n n, by positivity, hasInfinite_closedUnion_iff.mpr
        ((he _ hp).mpr (hasInfinite_closedUnion_iff.mp (hasInfinite_firstRadius hd)))⟩ ?_
      rintro r ⟨hr, hi⟩
      have hh := he (r / 2) (by positivity)
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hh
      have := (hasInfinite_iff_firstRadius_le hd).mp (hasInfinite_closedUnion_iff.mpr
        (hh.mp (hasInfinite_closedUnion_iff.mp hi)))
      linarith
  exact ⟨aux fun s hs ↦ (halfTurn_groups n (h := 2 * s) (s := s) (by positivity) (by nlinarith)).1,
    aux fun s hs ↦ (halfTurn_groups n (h := 2 * s) (s := s) (by positivity) (by nlinarith)).2⟩

private theorem nonempty (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hl : a.lcm b ∉ ({1, 2, 3, 4, 6} : Finset ℕ)) : ∃ s p, (orbit a b s s p).Infinite := by
  have aux {n : ℕ} (hn : 2 ≤ n)
      (ht : ¬ (n ∣ 4 ∨ n ∣ 6)) : ∃ s, 0 < s ∧ Infinite (GG n n s s) := by
    have hn' : 3 ≤ n := by
      by_contra! h
      obtain rfl : n = 2 := by omega
      exact ht (by decide)
    have hd : Admissible n n := ⟨hn', hn', by simpa only [lcm_mem_iff, and_self] using ht⟩
    exact ⟨_, zero_lt_one.trans (one_lt_firstRadius hd),
      hasInfinite_closedUnion_iff.mp (hasInfinite_firstRadius hd)⟩
  rcases ha.eq_or_lt with rfl | ha
  · obtain ⟨s, hs, hp⟩ := aux hb (by
      simpa only [lcm_mem_iff, show 2 ∣ 4 by decide, show 2 ∣ 6 by decide, true_and] using hl)
    exact ⟨_, Supercritical.infinite_GG_iff_exists_infinite_orbit.mp
      ((halfTurn_groups b (h := 2 * s) (s := s) (by positivity) (by nlinarith)).1.mpr hp)⟩
  rcases hb.eq_or_lt with rfl | hb
  · obtain ⟨s, hs, hp⟩ := aux ha.le (by
      simpa only [lcm_mem_iff, show 2 ∣ 4 by decide, show 2 ∣ 6 by decide, and_true] using hl)
    exact ⟨_, Supercritical.infinite_GG_iff_exists_infinite_orbit.mp
      ((halfTurn_groups a (h := 2 * s) (s := s) (by positivity) (by nlinarith)).2.mpr hp)⟩
  obtain ⟨p, _, hp⟩ := hasInfinite_firstRadius (m := a) (n := b) ⟨ha, hb, hl⟩
  exact ⟨_, _, hp⟩

/-- Include the half-turn pairs at the first threshold. -/
theorem infinite_group_iff (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Infinite (GG a b r r) ↔
      a.lcm b ∉ ({1, 2, 3, 4, 6} : Finset ℕ) ∧ firstRadius a b ≤ r := by
  constructor
  · intro h
    obtain ⟨p, hp, hi⟩ := hasInfinite_closedUnion_iff.mpr h
    exact ⟨fun hl ↦ not_finite_iff_infinite.mpr h (finite_GG hl r r),
      csInf_le bddBelow_positiveRadii ⟨pos_of_infinite hi, p, hp, hi⟩⟩
  rintro ⟨hl, hr⟩
  obtain ⟨s, p, hp⟩ := nonempty ha hb hl
  have hne : (positiveRadii (HasInfinite a b) closedUnion).Nonempty :=
    ⟨s, pos_of_infinite hp, hasInfinite_closedUnion_iff.mpr (infinite_GG_of_infinite_orbit hp)⟩
  have hcl := closure_mono (show positiveRadii (HasInfinite a b) closedUnion ⊆
    {s | HasInfinite a b s (closedUnion s)} from fun _ hs ↦ hs.2)
    (csInf_mem_closure hne bddBelow_positiveRadii)
  rw [(isClosed_hasInfinite_closedUnion a b).closure_eq] at hcl
  obtain ⟨q, _, hq⟩ := hcl
  exact infinite_GG_of_infinite_orbit (hq.mono (orbit_mono a b hr hr q))

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

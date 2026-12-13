/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SplitEndpointBalance
import TDCSG.CriticalRadius.AlgebraicContacts
import TDCSG.CriticalRadius.HeightPair
import TDCSG.CriticalRadius.SliceWidthField

/-!
# Algebraic chords of split contacts

An algebraic chord in the height class determines a normalized relation on its two
heights, with weight one half at each height. Endpoint balance then realizes the chord
on the given ray, up to a simultaneous reflection of its longitudinal coordinates. With
three or more heights, even an algebraic affine map between distinct split offsets is
impossible.
-/

public section

namespace TDCSG.CriticalRadius

open Complex IntermediateField Set
open scoped Real

private theorem normalized_width_pair {r Y y z : ℝ}
    (hy : IsAlgebraic ℚ (y - Y)) (hzy : IsAlgebraic ℚ (z - y)) (hne : y ≠ z)
    (hy' : y ^ 2 < r ^ 2) (hz' : z ^ 2 < r ^ 2)
    (ha : IsAlgebraic ℚ (√(r ^ 2 - y ^ 2) + √(r ^ 2 - z ^ 2))) :
    IsNormalizedWidthSupport r Y {y, z} (fun _ ↦ 1 / 2) := by
  refine ⟨?_, ?_, fun _ _ ↦ by norm_num, ?_, ?_⟩
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨hy, by simpa only [sub_add_sub_cancel] using hzy.add hy⟩
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨hy', hz'⟩
  · rw [Finset.sum_pair hne]
    norm_num
  · rw [Finset.sum_pair hne, ← mul_add]
    exact (isAlgebraic_ratCast ℚ (1 / 2 : ℚ)).mul ha

variable {n : ℕ} (hn : n ≠ 0) {p V : ℂ} {a c : ℕ → ℂ}
  (h : IsSwitchRay n (criticalRadius n) p a c) (hV : ‖V‖ = 1)
  (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
  {Y : ℝ} {S : Finset ℝ} {q : ℝ → ℚ} (hs : IsNormalizedWidthSupport (criticalRadius n) Y S q)
  (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) (j : ℕ)
  (hY : IsAlgebraic ℚ (((a j - p) / V).im - Y))

include hn h hV hf htr

private theorem normalized_pair_of_algebraic_chord {u y v z : ℝ}
    (hy : IsAlgebraic ℚ (y - ((a j - p) / V).im)) (hzy : IsAlgebraic ℚ (z - y))
    (hd : IsAlgebraic ℚ ((v - u) ^ 2 + (z - y) ^ 2))
    (huy : u ^ 2 + y ^ 2 = criticalRadius n ^ 2) (hvz : v ^ 2 + z ^ 2 = criticalRadius n ^ 2)
    (hne : (u, y) ≠ (v, z)) :
    IsNormalizedWidthSupport (criticalRadius n) (((a j - p) / V).im) {y, z} (fun _ ↦ 1 / 2) ∧
      y ≠ z ∧ u * v < 0 := by
  obtain ⟨hyz, huv, -⟩ := opposite_signs_of_algebraic_chord_of_parallel_slices
    hn hV h.infinite_range_pulledBack h.center h.active h.step hf htr j hy hzy hd huy hvz hne
  have hne' : y ≠ z := fun he ↦ hyz.not_ge (he ▸ mul_self_nonneg z)
  have hdiff : IsAlgebraic ℚ (v - u) :=
    .of_pow (n := 2) (by decide) (by simpa only [add_sub_cancel_right] using hd.sub (hzy.pow 2))
  refine ⟨normalized_width_pair hy hzy hne' ?_ ?_ ?_, hne', huv⟩
  · exact huy ▸ lt_add_of_pos_left _ (sq_pos_of_ne_zero (left_ne_zero_of_mul huv.ne))
  · exact hvz ▸ lt_add_of_pos_left _ (sq_pos_of_ne_zero (right_ne_zero_of_mul huv.ne))
  · rw [← huy, add_sub_cancel_right, Real.sqrt_sq_eq_abs, huy, ← hvz, add_sub_cancel_right,
      Real.sqrt_sq_eq_abs]
    rcases mul_neg_iff.mp huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [abs_of_pos hu, abs_of_neg hv, ← sub_eq_add_neg, ← neg_sub]
      exact hdiff.neg
    · rw [abs_of_neg hu, abs_of_pos hv, add_comm, ← sub_eq_add_neg]
      exact hdiff

omit htr in
private theorem split_coordinates {x : ℂ} (hx : x ∈ raySplitContacts n (criticalRadius n) p a c)
    (hVa : IsAlgebraic ℚ V) (j : ℕ) :
    IsAlgebraic ℚ ((-x / V).im - ((a j - p) / V).im) ∧
      (-x / V).re ^ 2 + (-x / V).im ^ 2 = criticalRadius n ^ 2 := by
  obtain ⟨i, hi⟩ := sliceHeight_mem_range_of_mem_raySplitContacts hf hx
  refine ⟨?_, ?_⟩
  · rw [← hi]
    exact isAlgebraic_sub_slice_heights hn hVa h.center h.step i j
  · have he : ‖-x / V‖ ^ 2 = criticalRadius n ^ 2 := by rw [norm_div, norm_neg, hV, div_one, hx.1]
    rwa [Complex.sq_norm, normSq_apply, ← pow_two, ← pow_two] at he

include hs hY

/-- Two distinct split offsets at algebraic distance determine the entire normalized
support and both weights. -/
theorem IsNormalizedWidthSupport.eq_pair_of_isAlgebraic_dist_split
    {x w : ℂ} (hx : x ∈ raySplitContacts n (criticalRadius n) p a c)
    (hw : w ∈ raySplitContacts n (criticalRadius n) p a c) (hne : x ≠ w)
    (hd : IsAlgebraic ℚ (dist x w)) :
    S = {(-x / V).im, (-w / V).im} ∧ ∀ z ∈ S, q z = 1 / 2 := by
  have hVa := isAlgebraic_direction_of_parallel_slices hn hV h.infinite_range_pulledBack
    h.center h.step hf
  obtain ⟨hy, huy⟩ := split_coordinates hn h hV hf hx hVa j
  obtain ⟨hz, hvz⟩ := split_coordinates hn h hV hf hw hVa j
  have hzy : IsAlgebraic ℚ ((-w / V).im - (-x / V).im) := by
    simpa only [sub_sub_sub_cancel_right] using hz.sub hy
  have hdist : IsAlgebraic ℚ (((-w / V).re - (-x / V).re) ^ 2 +
      ((-w / V).im - (-x / V).im) ^ 2) := by
    have he : dist x w = ‖-w / V - -x / V‖ := by
      rw [← sub_div, norm_div, hV, div_one, neg_sub_neg, dist_eq_norm]
    rw [he] at hd
    simpa only [Complex.sq_norm, normSq_apply, sub_re, sub_im, ← pow_two] using hd.pow 2
  have hV₀ := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
  have hne' : ((-x / V).re, (-x / V).im) ≠ ((-w / V).re, (-w / V).im) :=
    fun he ↦ hne (neg_injective ((div_left_inj₀ hV₀).mp
      (Complex.ext (congrArg Prod.fst he) (congrArg Prod.snd he))))
  obtain ⟨ht, -, -⟩ :=
    normalized_pair_of_algebraic_chord hn h hV hf htr j hy hzy hdist huy hvz hne'
  have ht' : IsNormalizedWidthSupport (criticalRadius n) Y {(-x / V).im, (-w / V).im}
      (fun _ ↦ 1 / 2) := by
    refine { ht with height := fun z hz ↦ ?_ }
    simpa only [sub_add_sub_cancel] using (ht.height z hz).add hY
  have hR : 0 < criticalRadius n :=
    lt_of_le_of_ne (dist_nonneg.trans (h.active j)) (fun h ↦ htr (h ▸ isAlgebraic_zero))
  exact hs.unique ht' hR htr

/-- If the normalized support has three or more heights then all distinct split
offsets of the ray are at transcendental distance. -/
theorem IsNormalizedWidthSupport.transcendental_dist_split_of_three_le_card
    (hcard : 3 ≤ S.card) {x w : ℂ} (hx : x ∈ raySplitContacts n (criticalRadius n) p a c)
    (hw : w ∈ raySplitContacts n (criticalRadius n) p a c) (hne : x ≠ w) :
    Transcendental ℚ (dist x w) := by
  intro hd
  obtain ⟨he, -⟩ := IsNormalizedWidthSupport.eq_pair_of_isAlgebraic_dist_split
    hn h hV hf hs htr j hY hx hw hne hd
  rw [he] at hcard
  have hle := Finset.card_insert_le (-x / V).im {(-w / V).im}
  rw [Finset.card_singleton] at hle
  omega

omit hs hY

omit hn h hV hf htr in
private theorem opposite_endpoints_of_pair {y z : ℝ} {P : ℝ → Bool → Prop}
    (hne : y ≠ z) (hbal : HasBalancedEndpointWeights {y, z} (fun _ ↦ 1 / 2) P) :
    (P y true ∧ P z false) ∨ (P y false ∧ P z true) := by
  obtain ⟨l, u, hl, hu, hw⟩ := hbal
  rw [Finset.sum_pair hne] at hl hu
  obtain ⟨-, -, hsy, hly, huy⟩ := hw y (by simp)
  obtain ⟨-, -, -, hlz, huz⟩ := hw z (by simp)
  rcases lt_or_ge 0 (u y) with hp | hp
  · exact Or.inl ⟨huy hp, hlz (by linarith only [hsy, hl, hp])⟩
  · exact Or.inr ⟨hly (by linarith only [hsy, hp]), huz (by linarith only [hu, hp])⟩

/-- Any algebraic chord in the height class occurs between split contacts of the given
ray, up to simultaneous reflection of the two longitudinal coordinates. -/
theorem IsSwitchRay.exists_split_pair_of_algebraic_chord {u y v z : ℝ}
    (hy : IsAlgebraic ℚ (y - ((a j - p) / V).im)) (hzy : IsAlgebraic ℚ (z - y))
    (hd : IsAlgebraic ℚ ((v - u) ^ 2 + (z - y) ^ 2))
    (huy : u ^ 2 + y ^ 2 = criticalRadius n ^ 2) (hvz : v ^ 2 + z ^ 2 = criticalRadius n ^ 2)
    (hne : (u, y) ≠ (v, z)) :
    ∃ σ : ℝ, |σ| = 1 ∧ -V * linePoint (σ * u) y ∈ raySplitContacts n (criticalRadius n) p a c ∧
      -V * linePoint (σ * v) z ∈ raySplitContacts n (criticalRadius n) p a c := by
  obtain ⟨ht, hne', huv⟩ :=
    normalized_pair_of_algebraic_chord hn h hV hf htr j hy hzy hd huy hvz hne
  have hbal := IsNormalizedWidthSupport.balanced_split_endpoints hn h hV hf ht htr j
    (by rw [sub_self]; exact isAlgebraic_zero)
  have hw : √(criticalRadius n ^ 2 - y ^ 2) = |u| := by
    rw [← huy, add_sub_cancel_right, Real.sqrt_sq_eq_abs]
  have hw' : √(criticalRadius n ^ 2 - z ^ 2) = |v| := by
    rw [← hvz, add_sub_cancel_right, Real.sqrt_sq_eq_abs]
  obtain ⟨σ, hσ, h₁, h₂⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * u = |u| ∧ σ * v = -|v| := by
    rcases mul_neg_iff.mp huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨1, abs_one, by simp [abs_of_pos hu], by simp [abs_of_neg hv]⟩
    · exact ⟨-1, by simp, by simp [abs_of_neg hu], by simp [abs_of_pos hv]⟩
  rcases opposite_endpoints_of_pair hne' hbal with h | h
  · refine ⟨σ, hσ, ?_⟩
    simpa only [sliceEndpointOffset, Bool.false_eq_true, ↓reduceIte, hw, hw', h₁, h₂] using h
  · refine ⟨-σ, (abs_neg _).trans hσ, ?_⟩
    simpa only [sliceEndpointOffset, Bool.false_eq_true, ↓reduceIte, hw, hw', neg_mul,
      h₁, h₂, neg_neg] using h

include hs hY

local notation "K" => (algebraicClosure ℚ ℝ)

/-- With three or more heights in the normalized support, the squared radius is not
a rational function of the chosen height over the real algebraic numbers. -/
theorem IsNormalizedWidthSupport.sq_notMem_adjoin_slice_height_of_three_le_card
    (hcard : 3 ≤ S.card) : criticalRadius n ^ 2 ∉ K⟮((a j - p) / V).im⟯ := by
  intro hm
  obtain ⟨y, hy, z, hz, hypos, hzneg, hylt, hzlt, halg⟩ :=
    (sq_mem_adjoin_slice_height_iff_exists_boundary_pair hn hV h.infinite_range_pulledBack
      h.center h.active h.step hf htr j).mp hm
  obtain ⟨i, rfl⟩ := (boundarySliceHeights_subset_recurrentSliceHeights hy).exists
  obtain ⟨k, rfl⟩ := (boundarySliceHeights_subset_recurrentSliceHeights hz).exists
  have hVa := isAlgebraic_direction_of_parallel_slices hn hV h.infinite_range_pulledBack
    h.center h.step hf
  have hdiff := isAlgebraic_sub_slice_heights hn (p := p) hVa h.center h.step
  have hy' : IsAlgebraic ℚ (((a i - p) / V).im - Y) := by
    simpa only [sub_add_sub_cancel] using (hdiff i j).add hY
  have hne := (hzneg.trans hypos).ne'
  have ht := normalized_width_pair hy' (hdiff k i) hne hylt hzlt halg
  have hR : 0 < criticalRadius n :=
    lt_of_le_of_ne (dist_nonneg.trans (h.active j)) (fun h ↦ htr (h ▸ isAlgebraic_zero))
  rw [(hs.unique ht hR htr).1, Finset.card_pair hne] at hcard
  omega

/-- With at least three heights in the normalized support, no complex affine map with
algebraic coefficients takes one split offset of this ray to a distinct split offset. -/
theorem IsNormalizedWidthSupport.transcendental_sub_mul_split_of_three_le_card
    (hcard : 3 ≤ S.card) {x w : ℂ} (hx : x ∈ raySplitContacts n (criticalRadius n) p a c)
    (hw : w ∈ raySplitContacts n (criticalRadius n) p a c) (hne : x ≠ w)
    {α : ℂ} (hα : IsAlgebraic ℚ α) : Transcendental ℚ (w - α * x) := by
  intro hδ
  have hVa := isAlgebraic_direction_of_parallel_slices hn hV h.infinite_range_pulledBack
    h.center h.step hf
  obtain ⟨hy, huy⟩ := split_coordinates hn h hV hf hx hVa j
  obtain ⟨hz, -⟩ := split_coordinates hn h hV hf hw hVa j
  let u := -x / V
  let v := -w / V
  have hβ : IsAlgebraic ℚ (v.im - (α.re * u.im + α.im * u.re)) := by
    have he : v - α * u = -(w - α * x) * V⁻¹ := by
      simp only [u, v, div_eq_mul_inv]
      ring
    simpa only [← mul_im, ← sub_im, he] using isAlgebraic_im (hδ.neg.mul hVa.inv)
  by_cases hi : α.im = 0
  · -- A real multiplier must be one, since the common height is transcendental.
    have hre : α.re = 1 := by
      by_contra hne'
      have hzy : IsAlgebraic ℚ (v.im - u.im) := by
        simpa only [sub_sub_sub_cancel_right] using hz.sub hy
      have hprod : IsAlgebraic ℚ ((1 - α.re) * u.im) := by
        convert hβ.sub hzy using 1
        rw [hi]
        ring
      have hzero : 1 - α.re ≠ 0 := sub_ne_zero.mpr (Ne.symm hne')
      apply transcendental_of_isAlgebraic_sub_slice_height hn hV h.infinite_range_pulledBack
        h.center h.active h.step hf j hy htr
      simpa only [← mul_assoc, inv_mul_cancel₀ hzero, one_mul] using
        (isAlgebraic_one.sub (isAlgebraic_re hα)).inv.mul hprod
    have he : α = 1 := Complex.ext hre hi
    rw [he, one_mul] at hδ
    apply IsNormalizedWidthSupport.transcendental_dist_split_of_three_le_card
      hn h hV hf hs htr j hY hcard hx hw hne
    simpa only [dist_comm x w, dist_eq_norm, sub_zero] using isAlgebraic_dist hδ isAlgebraic_zero
  -- Otherwise the imaginary coordinate equation recovers the longitudinal coordinate
  -- in the field generated by one height.
  let t := ((a j - p) / V).im
  let F := K⟮t⟯
  have ha {d : ℝ} (hd : IsAlgebraic ℚ d) : d ∈ F :=
    F.algebraMap_mem ⟨_, mem_algebraicClosure_iff.mpr hd⟩
  have hm {d : ℝ} (hd : IsAlgebraic ℚ (d - t)) : d ∈ F := by
    simpa only [sub_add_cancel] using F.add_mem (ha hd) (mem_adjoin_simple_self K t)
  have hm' : α.im * u.re ∈ F := by
    convert F.sub_mem (F.sub_mem (hm hz) (F.mul_mem (ha (isAlgebraic_re hα)) (hm hy)))
      (ha hβ) using 1
    change α.im * u.re = v.im - α.re * u.im - (v.im - (α.re * u.im + α.im * u.re))
    ring
  have hu : u.re ∈ F := by
    simpa only [mul_div_cancel_left₀ _ hi] using F.div_mem hm' (ha (isAlgebraic_im hα))
  apply IsNormalizedWidthSupport.sq_notMem_adjoin_slice_height_of_three_le_card
    hn h hV hf hs htr j hY hcard
  rw [← huy]
  exact F.add_mem (F.pow_mem hu 2) (F.pow_mem (hm hy) 2)

/-- For a support of at least three heights, distinct split offsets give disjoint
physical orbits, regardless of the choices of disk centres. -/
theorem IsNormalizedWidthSupport.disjoint_orbits_split_of_three_le_card
    (hcard : 3 ≤ S.card) {x w : ℂ} (hx : x ∈ raySplitContacts n (criticalRadius n) p a c)
    (hw : w ∈ raySplitContacts n (criticalRadius n) p a c) (hne : x ≠ w)
    {d e : ℂ} (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ))
    (he : e ∈ ({leftCenter, rightCenter} : Set ℂ)) :
    Disjoint (orbit n n (criticalRadius n) (criticalRadius n) (d + x))
      (orbit n n (criticalRadius n) (criticalRadius n) (e + w)) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  have hm : e + w ∈ orbit n n (criticalRadius n) (criticalRadius n) (d + x) := by
    rw [← orbit_eq_of_mem hz, orbit_eq_of_mem hz']
    exact mem_orbit_self _ _ _ _ _
  rw [← image_reachableFrames_eq_orbit hn] at hm
  obtain ⟨f, hframe, heq⟩ := hm
  have hα := isAlgebraic_of_pow_eq_one hn (ReachableFrame.pow_fst_eq_one hframe hn)
  apply IsNormalizedWidthSupport.transcendental_sub_mul_split_of_three_le_card
    hn h hV hf hs htr j hY hcard hx hw hne hα
  have hd' := hα.mul (isAlgebraic_of_mem_centers hd)
  convert (hd'.add (ReachableFrame.isAlgebraic_snd hframe hn)).sub (isAlgebraic_of_mem_centers he)
    using 1
  linear_combination -heq

end TDCSG.CriticalRadius

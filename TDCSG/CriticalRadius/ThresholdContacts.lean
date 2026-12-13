/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.StrictThreshold
public import TDCSG.Family.FiniteTests
import TDCSG.Family.FrameSet
import TDCSG.Family.WordIsolation

/-!
# Contacts at a frame threshold

The disk tests pulled back along reachable affine frames have cyclotomic integer centers.
When a seed attains a frame threshold, its disk is a minimum enclosing disk of these centers.
Consequently the seed and the squared threshold lie in the rotation field. The positive
conjugate disk tests at the seed already determine it uniquely.

More generally, finitely many positive tests bound the squared distance to another seed
by four times the gap between the squared radius and the squared threshold. Thus finitely
many positive tests determine every critical infinite-orbit seed to arbitrary precision.
-/

@[expose] public section

open Complex Equiv Filter Metric Set
open TDCSG.Family
open scoped Real Topology

namespace TDCSG.CriticalRadius

variable {n k : ℕ} {p q a : ℂ} {r s : ℝ}

/-- Centers of the active disk tests pulled back along reachable affine frames. -/
def frameTestCenters (n : ℕ) (r : ℝ) (p : ℂ) : Set ℂ :=
  {a | ∃ u b c : ℂ, ReachableFrame n r p (u, b) ∧
    c ∈ ({leftCenter, rightCenter} : Set ℂ) ∧ u * p + b ∈ closedBall c r ∧
    a = (c - b) / u}

/-- A test from a reachable frame is an active test for the orbit. -/
theorem frameTestCenters_subset_activeCenters (hn : n ≠ 0) :
    frameTestCenters n r p ⊆ activeCenters n r p := by
  rintro _ ⟨u, b, c, hf, hc, hmem, rfl⟩
  exact ⟨u, b, c, hf.pow_fst_eq_one hn, hf.isAlgebraic_snd hn, hc, hf.eval_mem_orbit, hmem, rfl⟩

/-- Every center pulled back along a reachable frame lies in the rotation field. -/
theorem mem_cyclotomicField_of_mem_frameTestCenters (ha : a ∈ frameTestCenters n r p) :
    a ∈ cyclotomicField n := by
  obtain ⟨u, b, c, hf, hc, _, rfl⟩ := ha
  have hc' : c ∈ cyclotomicField n := by
    rcases hc with rfl | rfl
    · exact neg_mem (one_mem _)
    · exact one_mem _
  exact (cyclotomicField n).div_mem (sub_mem hc' hf.mem_cyclotomicField_snd)
    hf.mem_cyclotomicField_fst

/-- Every center pulled back along a reachable frame is an algebraic integer. -/
theorem isIntegral_of_mem_frameTestCenters (hn : n ≠ 0) (ha : a ∈ frameTestCenters n r p) :
    IsIntegral ℤ a := by
  obtain ⟨u, b, c, hf, hc, _, rfl⟩ := ha
  have hc' : IsIntegral ℤ c := by
    rcases hc with rfl | rfl
    · exact (isIntegral_one (R := ℤ) (B := ℂ)).neg
    · exact isIntegral_one
  have hu : u ^ n = 1 := hf.pow_fst_eq_one hn
  have hinv : u⁻¹ ^ n = 1 := by rw [inv_pow, hu, inv_one]
  rw [div_eq_mul_inv]
  exact (hc'.sub (hf.isIntegral_snd hn)).mul
    (IsIntegral.of_pow (Nat.pos_of_ne_zero hn) (hinv ▸ isIntegral_one))

/-- At a subcritical radius there are only finitely many pulled-back test centers. -/
theorem finite_frameTestCenters (hn : n ≠ 0) (hr : r < criticalRadius n) :
    (frameTestCenters n r p).Finite := by
  have hf := finite_all_reachableFrames hn (finite_GG_of_lt_criticalRadius hr)
  have hc := (finite_singleton rightCenter).insert leftCenter
  refine ((hf.prod hc).image fun t ↦ (t.2 - t.1.2) / t.1.1).subset ?_
  rintro _ ⟨u, b, c, h, hc, _, rfl⟩
  exact ⟨((u, b), c), ⟨mem_iUnion.2 ⟨p, h⟩, hc⟩, rfl⟩

/-- Enclosing the pulled-back test centers preserves all reachable frames. -/
theorem reachableFrames_subset_of_frameTestCenters_subset_closedBall (hn : n ≠ 0)
    (h : frameTestCenters n r p ⊆ closedBall q s) :
    reachableFrames n r p ⊆ reachableFrames n s q := by
  intro f hf
  change ReachableFrame n r p f at hf
  change ReachableFrame n s q f
  induction hf with
  | one => exact .one
  | @step u b c hf hc hmem ih =>
    refine .step ih hc (mem_closedBall.2 ?_)
    rw [dist_affine_eq_dist_pullback (norm_eq_one_of_pow_eq_one (hf.pow_fst_eq_one hn) hn),
      dist_comm]
    exact mem_closedBall.1 (h ⟨u, b, c, hf, hc, hmem, rfl⟩)

/-- At a seed attaining the threshold, no smaller disk encloses the pulled-back test centers. -/
theorem isLeast_enclosing_radius_frameTestCenters (hn : n ≠ 0)
    (hp : (k + 1 : ℕ) < (reachableFrames n (frameThreshold n k) p).encard) :
    IsLeast {s : ℝ | ∃ q : ℂ, frameTestCenters n (frameThreshold n k) p ⊆ closedBall q s}
      (frameThreshold n k) := by
  refine ⟨⟨p, (frameTestCenters_subset_activeCenters hn).trans
    (activeCenters_subset_closedBall hn)⟩, ?_⟩
  rintro s ⟨q, hq⟩
  exact frameThreshold_le_of_mem ⟨q, hp.trans_le (encard_le_encard
    (reachableFrames_subset_of_frameTestCenters_subset_closedBall hn hq))⟩

/-- The center of a minimum enclosing disk of a compact subset of the rotation field lies
in that field, and the disk has a contact. -/
theorem exists_contact_and_mem_cyclotomicField_of_isLeast_enclosing_radius
    {S : Set ℂ} (hS : IsCompact S) (hsub : S ⊆ closedBall p r) (hfield : S ⊆ cyclotomicField n)
    (hleast : IsLeast {s : ℝ | ∃ q : ℂ, S ⊆ closedBall q s} r) :
    ∃ a ∈ S ∩ sphere p r, p ∈ cyclotomicField n := by
  rcases le_or_gt r 0 with hr | hr
  · have hne : S.Nonempty := by
      by_contra h
      have hle : r ≤ r - 1 := hleast.2 ⟨p, by
        rw [not_nonempty_iff_eq_empty.mp h]
        exact empty_subset _⟩
      exact (sub_lt_self _ zero_lt_one).not_ge hle
    obtain ⟨a, ha⟩ := hne
    have hdist := mem_closedBall.1 (hsub ha)
    have heq : a = p := dist_eq_zero.1 (le_antisymm (hdist.trans hr) dist_nonneg)
    exact ⟨a, ⟨ha, mem_sphere.2 (le_antisymm hdist (hr.trans dist_nonneg))⟩, heq ▸ hfield ha⟩
  rcases exists_antipodal_pair_or_three_contacts_of_isLeast_enclosing_radius
    hS hr hsub hleast with
    ⟨a, ha, b, hb, hanti⟩ | ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
  · have heq : p = (a + b) / 2 := by rw [hanti]; ring
    exact ⟨a, ha, heq ▸ (cyclotomicField n).div_mem (add_mem (hfield ha.1) (hfield hb.1))
      (natCast_mem _ 2)⟩
  · exact ⟨a, ha, center_mem_of_three_points (fun _ hx ↦ conj_mem_cyclotomicField hx)
      (hfield ha.1) (hfield hb.1) (hfield hc.1) hab hac hbc ha.2 hb.2 hc.2⟩

private theorem exists_contact_and_mem_cyclotomicField_of_attains_frameThreshold
    (hn : (infiniteRadii n).Nonempty)
    (hp : (k + 1 : ℕ) < (reachableFrames n (frameThreshold n k) p).encard) :
    ∃ a ∈ frameTestCenters n (frameThreshold n k) p ∩ sphere p (frameThreshold n k),
      p ∈ cyclotomicField n := by
  let r := frameThreshold n k
  have hn' := order_ne_zero_of_nonempty hn
  have hfin := finite_frameTestCenters (p := p) hn' (frameThreshold_lt_criticalRadius hn k)
  have hsub : frameTestCenters n r p ⊆ closedBall p r :=
    (frameTestCenters_subset_activeCenters hn').trans (activeCenters_subset_closedBall hn')
  exact exists_contact_and_mem_cyclotomicField_of_isLeast_enclosing_radius hfin.isCompact hsub
    (fun _ ↦ mem_cyclotomicField_of_mem_frameTestCenters)
    (isLeast_enclosing_radius_frameTestCenters hn' hp)

/-- Every seed attaining a frame threshold belongs to the rotation field. -/
theorem mem_cyclotomicField_of_attains_frameThreshold (hn : (infiniteRadii n).Nonempty)
    (hp : (k + 1 : ℕ) < (reachableFrames n (frameThreshold n k) p).encard) :
    p ∈ cyclotomicField n := by
  obtain ⟨_, _, hmem⟩ := exists_contact_and_mem_cyclotomicField_of_attains_frameThreshold hn hp
  exact hmem

/-- All squared frame thresholds of a given order belong to the same rotation field. -/
theorem frameThreshold_sq_mem_cyclotomicField (hn : (infiniteRadii n).Nonempty) (k : ℕ) :
    (frameThreshold n k : ℂ) ^ 2 ∈ cyclotomicField n := by
  obtain ⟨p, hp⟩ := frameThreshold_mem_frameThresholdRadii hn k
  obtain ⟨a, ha, hmem⟩ := exists_contact_and_mem_cyclotomicField_of_attains_frameThreshold hn hp
  have hdiff : a - p ∈ cyclotomicField n :=
    sub_mem (mem_cyclotomicField_of_mem_frameTestCenters ha.1) hmem
  rw [← mem_sphere.1 ha.2, dist_eq_norm, ← mul_conj']
  exact mul_mem hdiff (conj_mem_cyclotomicField hdiff)

/-- A contact of the enclosing disk gives an actual boundary hit in the seed's orbit. -/
theorem nonempty_orbit_inter_diskBoundary_of_attains_frameThreshold
    (hn : (infiniteRadii n).Nonempty)
    (hp : (k + 1 : ℕ) < (reachableFrames n (frameThreshold n k) p).encard) :
    (orbit n n (frameThreshold n k) (frameThreshold n k) p ∩
      diskBoundary (frameThreshold n k)).Nonempty := by
  obtain ⟨a, ⟨ha, hs⟩, _⟩ :=
    exists_contact_and_mem_cyclotomicField_of_attains_frameThreshold hn hp
  obtain ⟨u, b, c, hf, hc, _, rfl⟩ := ha
  have hn' := order_ne_zero_of_nonempty hn
  refine ⟨u * p + b, hf.eval_mem_orbit, mem_diskBoundary_iff.2 ⟨c, hc, mem_sphere.2 ?_⟩⟩
  rw [dist_affine_eq_dist_pullback (norm_eq_one_of_pow_eq_one (hf.pow_fst_eq_one hn') hn'),
    dist_comm]
  exact mem_sphere.1 hs

private theorem exists_active_center_of_reachableFrames
    (hp : (k + 1 : ℕ) < (reachableFrames n r p).encard) :
    ∃ c ∈ ({leftCenter, rightCenter} : Set ℂ), p ∈ closedBall c r := by
  by_contra! h
  have hsub : reachableFrames n r p ⊆ {(1, 0)} := by
    intro f hf
    change ReachableFrame n r p f at hf
    change f = (1, 0)
    induction hf with
    | one => rfl
    | @step u b c _ hc hmem ih =>
      have hu : u = 1 := congrArg Prod.fst ih
      have hb : b = 0 := congrArg Prod.snd ih
      exact (h c hc (by simpa only [hu, hb, one_mul, add_zero] using hmem)).elim
  exact hp.not_ge ((encard_le_encard hsub).trans (by simp))

/-- Every attained frame threshold is nonnegative. -/
theorem frameThreshold_nonneg (hn : (infiniteRadii n).Nonempty) (k : ℕ) :
    0 ≤ frameThreshold n k := by
  obtain ⟨p, hp⟩ := frameThreshold_mem_frameThresholdRadii hn k
  obtain ⟨_, _, hmem⟩ := exists_active_center_of_reachableFrames hp
  exact dist_nonneg.trans (mem_closedBall.1 hmem)

private theorem ReachableFrame.exists_diskTests_midpoint {f : ℂ × ℂ}
    (hf : ReachableFrame n r p f) :
    ∃ T : Finset (GG n n r r × ({leftCenter, rightCenter} : Set ℂ)),
      (T : Set _) ⊆ diskTestSignature n r p ∧
      ∀ q : ℂ, (T : Set _) ⊆ diskTestSignature n r q →
        ReachableFrame n √(r ^ 2 - dist p q ^ 2 / 4) ((p + q) / 2) f := by
  obtain ⟨w, hw, _, hreach⟩ := exists_word_of_reachableFrame hf
  obtain ⟨T, hT⟩ := exists_wordTests n r w 1
  refine ⟨T, fun t ht ↦ (hT p).1 hw t ht, fun q hq ↦ ?_⟩
  have hwq : WordValid n r w q q := (hT q).2 fun _ ht ↦ hq ht
  exact hreach _ _ (wordValid_midpoint hw hwq)

/-- Finitely many positive disk tests localize a seed using the gap between the squared
radius and a squared frame threshold. The initial disk test ensures a nonnegative
radicand in the midpoint estimate, even at a zero threshold. -/
theorem exists_diskTests_dist_sq_le_of_reachableFrames (hn : (infiniteRadii n).Nonempty)
    (hp : (k + 1 : ℕ) < (reachableFrames n r p).encard) :
    ∃ T : Finset (GG n n r r × ({leftCenter, rightCenter} : Set ℂ)),
      (T : Set _) ⊆ diskTestSignature n r p ∧
      ∀ q : ℂ, (T : Set _) ⊆ diskTestSignature n r q →
        dist p q ^ 2 ≤ 4 * (r ^ 2 - frameThreshold n k ^ 2) := by
  classical
  have hle : ((k + 2 : ℕ) : ℕ∞) ≤ (reachableFrames n r p).encard := by
    cases hcard : (reachableFrames n r p).encard with
    | top => exact le_top
    | coe m =>
      rw [hcard] at hp
      exact ENat.natCast_le_natCast.2 (Nat.succ_le_of_lt (ENat.natCast_lt_natCast.1 hp))
  obtain ⟨f, hf, hinj⟩ := (le_encard_iff_exists_fin_injective _ _).1 hle
  choose T hT hmid using fun i ↦ ReachableFrame.exists_diskTests_midpoint (hf i)
  obtain ⟨c, hc, hpc⟩ := exists_active_center_of_reachableFrames hp
  let t : GG n n r r × ({leftCenter, rightCenter} : Set ℂ) := (1, ⟨c, hc⟩)
  refine ⟨insert t (Finset.univ.biUnion T), ?_, fun q hq ↦ ?_⟩
  · intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact hpc
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hu
    exact hT i hi
  have hqc : q ∈ closedBall c r := hq (show t ∈ _ from Finset.mem_insert_self _ _)
  have hd : dist p q ≤ r + r :=
    (dist_triangle_right p q c).trans (add_le_add (mem_closedBall.1 hpc) (mem_closedBall.1 hqc))
  have hrad : 0 ≤ r ^ 2 - dist p q ^ 2 / 4 := by
    linarith [pow_le_pow_left₀ dist_nonneg hd 2]
  have hbound : frameThreshold n k ≤ √(r ^ 2 - dist p q ^ 2 / 4) := by
    have hlt := ENat.natCast_lt_natCast.2 (Nat.lt_succ_self (k + 1))
    refine frameThreshold_le_of_mem ⟨(p + q) / 2, hlt.trans_le ?_⟩
    refine (le_encard_iff_exists_fin_injective _ _).2 ⟨f, fun i ↦ hmid i q ?_, hinj⟩
    intro u hu
    exact hq (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hu⟩))
  have hsq := pow_le_pow_left₀ (frameThreshold_nonneg hn k) hbound 2
  rw [Real.sq_sqrt hrad] at hsq
  linarith

/-- Any point passing all the positive disk tests of an attaining seed equals that seed. -/
theorem eq_of_diskTestSignature_subset_of_attains_frameThreshold
    (hn : (infiniteRadii n).Nonempty)
    (hp : (k + 1 : ℕ) < (reachableFrames n (frameThreshold n k) p).encard)
    (h : diskTestSignature n (frameThreshold n k) p ⊆
      diskTestSignature n (frameThreshold n k) q) :
    q = p := by
  obtain ⟨_, hT, hbound⟩ := exists_diskTests_dist_sq_le_of_reachableFrames hn hp
  have hd := hbound q (hT.trans h)
  simpa [dist_eq_zero, eq_comm] using hd

/-- Finitely many actual conjugate disk tests determine each attaining seed uniquely. -/
theorem finitelyIsolated_of_attains_frameThreshold (hn : (infiniteRadii n).Nonempty)
    (hp : (k + 1 : ℕ) < (reachableFrames n (frameThreshold n k) p).encard) :
    FinitelyIsolated n (frameThreshold n k) p := by
  obtain ⟨T, hT, hbound⟩ := exists_diskTests_dist_sq_le_of_reachableFrames hn hp
  refine ⟨T, fun q hq ↦ ?_⟩
  have hd := hbound q (fun t ht ↦ (hq t ht).1 (hT ht))
  simpa [dist_eq_zero, eq_comm] using hd

/-- At any fixed frame threshold only finitely many seeds attain the required frame count. -/
theorem finite_attaining_seeds_frameThreshold (hn : (infiniteRadii n).Nonempty) (k : ℕ) :
    {p : ℂ | (k + 1 : ℕ) < (reachableFrames n (frameThreshold n k) p).encard}.Finite := by
  let _ := finite_GG_of_lt_criticalRadius (frameThreshold_lt_criticalRadius hn k)
  let _ : Finite ({leftCenter, rightCenter} : Set ℂ) :=
    ((finite_singleton rightCenter).insert leftCenter).to_subtype
  refine Set.Finite.of_injOn (mapsTo_univ (diskTestSignature n (frameThreshold n k)) _) ?_
    (Set.toFinite _)
  exact fun p hp q _ he ↦ (eq_of_diskTestSignature_subset_of_attains_frameThreshold hn hp
    he.subset).symm

/-- At criticality, finitely many positive tests localize an infinite-orbit seed to
any prescribed ball about it. The finite set of tests can depend on the ball. -/
theorem exists_diskTests_subset_ball_of_infinite_orbit_criticalRadius
    (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (GG n n (criticalRadius n) (criticalRadius n) ×
        ({leftCenter, rightCenter} : Set ℂ)),
      (T : Set _) ⊆ diskTestSignature n (criticalRadius n) p ∧
      ∀ q : ℂ, (T : Set _) ⊆ diskTestSignature n (criticalRadius n) q →
        q ∈ ball p ε := by
  have hn : (infiniteRadii n).Nonempty := ⟨criticalRadius n, infinite_GG_of_infinite_orbit hp⟩
  have hlim : Tendsto (frameThreshold n) atTop (𝓝 (criticalRadius n)) := by
    rw [criticalRadius_eq_iSup_frameThreshold hn]
    refine tendsto_atTop_ciSup (monotone_frameThreshold hn) ⟨criticalRadius n, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (frameThreshold_lt_criticalRadius hn k).le
  have hlt : criticalRadius n ^ 2 - ε ^ 2 / 4 < criticalRadius n ^ 2 :=
    sub_lt_self _ (by positivity)
  obtain ⟨k, hk⟩ := ((hlim.pow 2).eventually_const_lt hlt).exists
  have hframes : (reachableFrames n (criticalRadius n) p).Infinite := by
    intro hfin
    apply hp
    rw [← image_reachableFrames_eq_orbit (order_ne_zero_of_nonempty hn)]
    exact hfin.image _
  have hcount : (k + 1 : ℕ) < (reachableFrames n (criticalRadius n) p).encard := by
    rw [encard_eq_top_iff.2 hframes]
    exact ENat.natCast_lt_top _
  obtain ⟨T, hT, hbound⟩ := exists_diskTests_dist_sq_le_of_reachableFrames hn hcount
  refine ⟨T, hT, fun q hq ↦ mem_ball.2 ?_⟩
  rw [dist_comm]
  apply (sq_lt_sq₀ dist_nonneg hε.le).1
  linarith [hbound q hq]

/-- Passing every positive test of a critical infinite-orbit seed forces equality. -/
theorem eq_of_diskTestSignature_subset_of_infinite_orbit_criticalRadius
    (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite)
    (h : diskTestSignature n (criticalRadius n) p ⊆ diskTestSignature n (criticalRadius n) q) :
    p = q := by
  by_contra hne
  obtain ⟨_, hT, hball⟩ :=
    exists_diskTests_subset_ball_of_infinite_orbit_criticalRadius hp (dist_pos.2 (Ne.symm hne))
  exact lt_irrefl _ (mem_ball.1 (hball q (hT.trans h)))

end TDCSG.CriticalRadius

end

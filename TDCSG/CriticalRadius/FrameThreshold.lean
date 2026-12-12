/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.AlgebraicContacts

/-!
# Finite thresholds of affine frames

A reachable affine frame records the effect of a sequence of active disk rotations on a seed.
Different frames can give the same orbit point, with at most one per rotation factor.
The threshold for reaching more than `k + 1` distinct frames at some seed is algebraic. These
thresholds increase to the critical radius whenever the set of infinite-group radii is nonempty.
-/

@[expose] public section

open Complex Metric Polynomial Set

namespace TDCSG.CriticalRadius

/-- The affine maps `z ↦ u * z + b` obtained by active forward disk rotations starting
at the seed `p`. A step is active when the image of `p` lies in the closed disk. -/
inductive ReachableFrame (n : ℕ) (r : ℝ) (p : ℂ) : ℂ × ℂ → Prop
  | one : ReachableFrame n r p (1, 0)
  | step {u b c : ℂ} (h : ReachableFrame n r p (u, b))
      (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (hmem : u * p + b ∈ closedBall c r) :
      ReachableFrame n r p (Letter.factor n .a * u, c + Letter.factor n .a * (b - c))

/-- The set of affine frames reachable from the seed. -/
def reachableFrames (n : ℕ) (r : ℝ) (p : ℂ) : Set (ℂ × ℂ) := {f | ReachableFrame n r p f}

/-- Radii allowing more than `k + 1` reachable affine frames from some seed. -/
def frameThresholdRadii (n k : ℕ) : Set ℝ := {r | ∃ p : ℂ, (k + 1 : ℕ) <
  (reachableFrames n r p).encard}

/-- The infimum of the radii allowing more than `k + 1` reachable affine frames. -/
noncomputable def frameThreshold (n k : ℕ) : ℝ := sInf (frameThresholdRadii n k)

/-- Enlarging the disks preserves reachability of a frame. -/
theorem ReachableFrame.mono {n : ℕ} {r s : ℝ} {p : ℂ} {f : ℂ × ℂ}
    (hf : ReachableFrame n r p f) (hrs : r ≤ s) : ReachableFrame n s p f := by
  induction hf with
  | one => exact .one
  | step _ hc hmem ih => exact .step ih hc (closedBall_subset_closedBall hrs hmem)

/-- Following one reachable frame by another gives a reachable frame from the original seed. -/
theorem ReachableFrame.comp {n : ℕ} {r : ℝ} {p : ℂ} {f g : ℂ × ℂ}
    (hf : ReachableFrame n r p f) (hg : ReachableFrame n r (f.1 * p + f.2) g) :
    ReachableFrame n r p (g.1 * f.1, g.1 * f.2 + g.2) := by
  induction hg with
  | one => simpa only [one_mul, add_zero] using hf
  | @step u b c _ hc hmem ih =>
    have he : (u * f.1) * p + (u * f.2 + b) = u * (f.1 * p + f.2) + b := by ring
    have hstep := ReachableFrame.step ih hc (he.symm ▸ hmem)
    convert hstep using 1
    apply Prod.ext
    · exact mul_assoc _ _ _
    · dsimp only
      ring

/-- The linear coefficient of each reachable frame is a root of unity. -/
theorem ReachableFrame.pow_fst_eq_one {n : ℕ} {r : ℝ} {p : ℂ} {f : ℂ × ℂ}
    (hf : ReachableFrame n r p f) (hn : n ≠ 0) : f.1 ^ n = 1 := by
  have hu : (Letter.factor n .a) ^ n = 1 := exp_rotationAngle_pow_self hn
  induction hf with
  | one => exact one_pow _
  | step _ _ _ ih => simp only [mul_pow, hu, ih, one_mul]

/-- The translation coefficient of each reachable frame is algebraic over the rationals. -/
theorem ReachableFrame.isAlgebraic_snd {n : ℕ} {r : ℝ} {p : ℂ} {f : ℂ × ℂ}
    (hf : ReachableFrame n r p f) (hn : n ≠ 0) : IsAlgebraic ℚ f.2 := by
  have hu : IsAlgebraic ℚ (Letter.factor n .a) :=
    isAlgebraic_of_pow_eq_one hn (exp_rotationAngle_pow_self hn)
  induction hf with
  | one => exact isAlgebraic_zero
  | step _ hc _ ih =>
    have halg := isAlgebraic_of_mem_centers hc
    exact halg.add (hu.mul (ih.sub halg))

private theorem apply_affine_step {n : ℕ} {r : ℝ} {u b p c : ℂ}
    (h : u * p + b ∈ closedBall c r) :
    (Letter.factor n .a * u) * p + (c + Letter.factor n .a * (b - c)) =
      diskPerm n c r (u * p + b) := by
  rw [diskPerm_apply, diskRotation_of_mem h]
  simp only [rotation, Letter.factor]
  ring

/-- Evaluating a reachable frame at its seed gives a point in the orbit. -/
theorem ReachableFrame.eval_mem_orbit {n : ℕ} {r : ℝ} {p : ℂ} {f : ℂ × ℂ}
    (hf : ReachableFrame n r p f) : f.1 * p + f.2 ∈ orbit n n r r p := by
  induction hf with
  | one => simpa using mem_orbit_self n n r r p
  | @step u b c _ hc hmem ih =>
    change (_ * u) * p + (c + _ * (b - c)) ∈ orbit n n r r p
    rw [apply_affine_step hmem]
    rcases hc with rfl | rfl
    · exact apply_mem_orbit (permA_mem_GG n n r r) ih
    · exact apply_mem_orbit (permB_mem_GG n n r r) ih

/-- Evaluating all reachable frames at their seed gives its entire orbit. -/
theorem image_reachableFrames_eq_orbit {n : ℕ} {r : ℝ} {p : ℂ} (hn : n ≠ 0) :
    (fun f : ℂ × ℂ ↦ f.1 * p + f.2) '' reachableFrames n r p = orbit n n r r p := by
  let eval : ℂ × ℂ → ℂ := fun f ↦ f.1 * p + f.2
  let S := eval '' reachableFrames n r p
  apply Subset.antisymm
  · rintro _ ⟨f, hf, rfl⟩
    exact ReachableFrame.eval_mem_orbit hf
  have hmaps {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
      MapsTo (diskPerm n c r) S S := by
    rintro _ ⟨⟨u, b⟩, h, rfl⟩
    by_cases hmem : u * p + b ∈ closedBall c r
    · refine ⟨(Letter.factor n .a * u, c + Letter.factor n .a * (b - c)),
        ReachableFrame.step h hc hmem, apply_affine_step hmem⟩
    · change diskPerm n c r (u * p + b) ∈ S
      rw [diskPerm_apply, diskRotation_of_notMem hmem]
      exact ⟨(u, b), h, rfl⟩
  apply orbit_subset (S := S)
  · exact ⟨(1, 0), ReachableFrame.one, by simp [eval]⟩
  · exact mem_preserving_of_mapsTo hn (iterate_genA_self hn r) (hmaps (by simp))
  · exact mem_preserving_of_mapsTo hn (iterate_genB_self hn r) (hmaps (by simp))

private theorem encard_reachableFrames_le {n : ℕ} {r : ℝ} {p : ℂ} (hn : n ≠ 0) :
    (reachableFrames n r p).encard ≤
      ((nthRootsFinset n (1 : ℂ) : Set ℂ) ×ˢ orbit n n r r p).encard := by
  let f : ℂ × ℂ → ℂ × ℂ := fun x ↦ (x.1, x.1 * p + x.2)
  refine encard_le_encard_of_injOn (f := f) (fun x hx ↦ ?_) ?_
  · have hx' : ReachableFrame n r p x := hx
    exact ⟨(mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).2 (hx'.pow_fst_eq_one hn),
      hx'.eval_mem_orbit⟩
  · rintro ⟨u, b⟩ _ ⟨u', b'⟩ _ h
    have hu : u = u' := congrArg Prod.fst h
    have hb : u * p + b = u' * p + b' := congrArg Prod.snd h
    subst u'
    rw [add_right_inj] at hb
    exact Prod.ext rfl hb

/-- When the group is finite, the frame counts are bounded uniformly over all seeds. -/
theorem encard_reachableFrames_le_card {n : ℕ} {r : ℝ} (hn : n ≠ 0)
    [Finite (GG n n r r)] (p : ℂ) :
    (reachableFrames n r p).encard ≤ (nthRootsFinset n (1 : ℂ)).card * Nat.card (GG n n r r) := by
  apply (encard_reachableFrames_le hn).trans
  rw [encard_prod, encard_coe_eq_coe_finsetCard]
  gcongr
  exact encard_orbit_le_card n n r r p

private theorem reachableFrames_subset_singleton_of_notMem_diskUnion {n : ℕ} {r : ℝ} {p : ℂ}
    (hp : p ∉ diskUnion r r) : reachableFrames n r p ⊆ {(1, 0)} := by
  intro f hf
  change ReachableFrame n r p f at hf
  induction hf with
  | one => rfl
  | @step u b c _ hc hmem ih =>
    have h := mem_singleton_iff.1 ih
    have hu : u = 1 := congrArg Prod.fst h
    have hb : b = 0 := congrArg Prod.snd h
    have hp' : p ∈ closedBall c r := by simpa only [hu, hb, one_mul, add_zero] using hmem
    rcases hc with rfl | rfl
    · exact (hp (.inl hp')).elim
    · exact (hp (.inr hp')).elim

private theorem exists_pos_reachableFrames_subset {n : ℕ} {r : ℝ} {p : ℂ} (hn : n ≠ 0)
    (hp : (reachableFrames n r p).Finite) :
    ∃ ε > 0, ∀ q ∈ ball p ε, ∀ s ≤ r + ε, reachableFrames n s q ⊆ reachableFrames n r p := by
  let eval : ℂ × ℂ → ℂ := fun f ↦ f.1 * p + f.2
  obtain ⟨δ, hδ, hgap⟩ := exists_radius_add_le_dist_of_finite (r := r) (hp.image eval)
  refine ⟨δ / 2, by positivity, fun q hq s hs f hf ↦ ?_⟩
  change ReachableFrame n s q f at hf
  change ReachableFrame n r p f
  induction hf with
  | one => exact .one
  | @step u b c _ hc hmem ih =>
    refine .step ih hc (mem_closedBall.2 ?_)
    by_contra h
    have hy : u * p + b ∈ eval '' reachableFrames n r p := ⟨(u, b), ih, rfl⟩
    have hle := hgap _ hy c hc (not_le.1 h)
    have hdist : dist (u * p + b) (u * q + b) = dist q p := by
      rw [dist_eq_norm, show u * p + b - (u * q + b) = u * (p - q) by ring, norm_mul,
        norm_eq_one_of_pow_eq_one (ih.pow_fst_eq_one hn) hn, one_mul, ← dist_eq_norm, dist_comm p q]
    have htri := dist_triangle (u * p + b) (u * q + b) c
    rw [hdist] at htri
    linarith [mem_ball.1 hq, mem_closedBall.1 hmem]

private theorem exists_lt_notMem_frameThresholdRadii {n k : ℕ} {r : ℝ} (hn : n ≠ 0)
    (h : r ∉ frameThresholdRadii n k) : ∃ s > r, s ∉ frameThresholdRadii n k := by
  classical
  have hcounts (p : ℂ) : (reachableFrames n r p).encard ≤ (k + 1 : ℕ) :=
    le_of_not_gt (fun hcount ↦ h ⟨p, hcount⟩)
  choose ε hε hεsub using fun p ↦ exists_pos_reachableFrames_subset hn
    (finite_of_encard_le_coe (hcounts p))
  let K := closedBall (0 : ℂ) (|r| + 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun p ↦ ball p (ε p)) (fun _ ↦ isOpen_ball)
    fun p _ ↦ mem_iUnion.2 ⟨p, mem_ball_self (hε p)⟩
  have htne : t.Nonempty := by
    have h0 : (0 : ℂ) ∈ K := mem_closedBall_self (by positivity)
    obtain ⟨p, hp, _⟩ := mem_iUnion₂.1 (ht h0)
    exact ⟨p, hp⟩
  let δ := min 1 (t.inf' htne ε)
  have hδ : 0 < δ := lt_min one_pos ((Finset.lt_inf'_iff htne).2 fun p _ ↦ hε p)
  refine ⟨r + δ, lt_add_of_pos_right r hδ, ?_⟩
  rintro ⟨q, hqcount⟩
  apply hqcount.not_ge
  by_cases hq : q ∈ K
  · obtain ⟨p, hp, hpq⟩ := mem_iUnion₂.1 (ht hq)
    have hδε : δ ≤ ε p := (min_le_right _ _).trans (Finset.inf'_le ε hp)
    exact (encard_le_encard (hεsub p q hpq _ (add_le_add_right hδε r))).trans (hcounts p)
  · have hq' : q ∉ diskUnion (r + δ) (r + δ) := by
      intro hq'
      apply hq
      rw [show K = closedBall (0 : ℂ) (|r| + 2) from rfl, mem_closedBall, dist_zero_right]
      have hle := norm_le_of_mem_diskUnion hq'
      rw [max_self] at hle
      linarith [le_abs_self r, min_le_left 1 (t.inf' htne ε)]
    have hcard : (reachableFrames n (r + δ) q).encard ≤ (1 : ℕ∞) := by
      simpa using encard_le_encard (reachableFrames_subset_singleton_of_notMem_diskUnion
        (n := n) hq')
    exact hcard.trans (by push_cast; simp)

private theorem nonneg_of_mem_frameThresholdRadii {n k : ℕ} {r : ℝ}
    (h : r ∈ frameThresholdRadii n k) : 0 ≤ r := by
  obtain ⟨p, hp⟩ := h
  by_contra hr
  have hp' : p ∉ diskUnion r r := by
    rintro (h | h)
    · exact hr (dist_nonneg.trans (mem_closedBall.1 h))
    · exact hr (dist_nonneg.trans (mem_closedBall.1 h))
  have hcard : (reachableFrames n r p).encard ≤ (1 : ℕ∞) := by
    simpa using encard_le_encard (reachableFrames_subset_singleton_of_notMem_diskUnion (n := n) hp')
  exact hp.not_ge (hcard.trans (by push_cast; simp))

private theorem bddBelow_frameThresholdRadii (n k : ℕ) : BddBelow (frameThresholdRadii n k) :=
  ⟨0, fun _ ↦ nonneg_of_mem_frameThresholdRadii⟩

private theorem mem_frameThresholdRadii_of_le {n k : ℕ} {r s : ℝ}
    (hrs : r ≤ s) (hr : r ∈ frameThresholdRadii n k) : s ∈ frameThresholdRadii n k := by
  obtain ⟨p, hp⟩ := hr
  exact ⟨p, hp.trans_le (encard_le_encard fun _ h ↦ ReachableFrame.mono h hrs)⟩

/-- An order admitting an infinite group is nonzero. -/
theorem order_ne_zero_of_nonempty {n : ℕ} (hn : (infiniteRadii n).Nonempty) : n ≠ 0 := by
  rintro rfl
  obtain ⟨r, hr⟩ := hn
  have h := mem_infiniteRadii.1 hr
  rw [GG_eq_bot_of_eq_one (diskPerm_zero _ _) (diskPerm_zero _ _)] at h
  exact not_finite_iff_infinite.2 h inferInstance

/-- At the group-level critical radius the affine frame counts exceed every finite bound. -/
theorem criticalRadius_mem_frameThresholdRadii {n : ℕ} (hn : (infiniteRadii n).Nonempty)
    (k : ℕ) : criticalRadius n ∈ frameThresholdRadii n k := by
  obtain ⟨p, hp⟩ := exists_infinite_orbit_criticalRadius hn
  have hframes : (reachableFrames n (criticalRadius n) p).Infinite := by
    intro hfin
    apply hp
    rw [← image_reachableFrames_eq_orbit (order_ne_zero_of_nonempty hn)]
    exact hfin.image _
  exact ⟨p, by rw [encard_eq_top_iff.2 hframes]; exact ENat.natCast_lt_top _⟩

/-- Whenever the group is infinite at some radius, each frame threshold is attained. -/
theorem frameThreshold_mem_frameThresholdRadii {n : ℕ} (hn : (infiniteRadii n).Nonempty)
    (k : ℕ) : frameThreshold n k ∈ frameThresholdRadii n k := by
  by_contra h
  obtain ⟨s, hs, hnot⟩ := exists_lt_notMem_frameThresholdRadii (order_ne_zero_of_nonempty hn) h
  obtain ⟨t, ht, hts⟩ := exists_lt_of_csInf_lt ⟨_, criticalRadius_mem_frameThresholdRadii hn k⟩ hs
  exact hnot (mem_frameThresholdRadii_of_le hts.le ht)

/-- A reachable frame has a finite set of algebraic pulled-back centers. Any disk enclosing
these centers also permits the frame from its center. -/
theorem ReachableFrame.exists_finite_support {n : ℕ} {r : ℝ} {p : ℂ} {f : ℂ × ℂ}
    (hf : ReachableFrame n r p f) (hn : n ≠ 0) :
    ∃ A : Finset ℂ, (∀ a ∈ A, IsAlgebraic ℚ a) ∧ (A : Set ℂ) ⊆ closedBall p r ∧
      ∀ (q : ℂ) (s : ℝ), (A : Set ℂ) ⊆ closedBall q s → ReachableFrame n s q f := by
  classical
  induction hf with
  | one => exact ⟨∅, by simp, by simp, fun _ _ _ ↦ .one⟩
  | @step u b c hf hc hmem ih =>
    obtain ⟨A, halg, hclosed, hreach⟩ := ih
    let a := (c - b) / u
    have hu := hf.pow_fst_eq_one hn
    have hnorm : ‖u‖ = 1 := norm_eq_one_of_pow_eq_one hu hn
    have hab : IsAlgebraic ℚ a := by
      change IsAlgebraic ℚ ((c - b) / u)
      rw [div_eq_mul_inv]
      exact ((isAlgebraic_of_mem_centers hc).sub (hf.isAlgebraic_snd hn)).mul
        (isAlgebraic_of_pow_eq_one hn hu).inv
    have hac : a ∈ closedBall p r := by
      rw [mem_closedBall, dist_comm, ← dist_affine_eq_dist_pullback hnorm]
      exact mem_closedBall.1 hmem
    refine ⟨insert a A, ?_, ?_, fun q s hsub ↦ ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hab
      · exact halg x hx
    · simpa only [Finset.coe_insert, insert_subset_iff] using And.intro hac hclosed
    · have hq : u * q + b ∈ closedBall c s := by
        rw [mem_closedBall, dist_affine_eq_dist_pullback hnorm, dist_comm]
        exact mem_closedBall.1 (hsub (Finset.mem_insert_self a A))
      exact .step (hreach q s (fun _ hx ↦ hsub (Finset.mem_insert_of_mem hx))) hc hq

/-- Each frame threshold is the minimum radius of a disk enclosing a finite set of algebraic
points. -/
theorem exists_finite_enclosing_witness_frameThreshold {n : ℕ}
    (hn : (infiniteRadii n).Nonempty) (k : ℕ) :
    ∃ (p : ℂ) (A : Finset ℂ), (∀ a ∈ A, IsAlgebraic ℚ a) ∧
      (A : Set ℂ) ⊆ closedBall p (frameThreshold n k) ∧
      IsLeast {s : ℝ | ∃ q : ℂ, (A : Set ℂ) ⊆ closedBall q s} (frameThreshold n k) := by
  classical
  let r := frameThreshold n k
  obtain ⟨p, hp⟩ := frameThreshold_mem_frameThresholdRadii hn k
  have hle : ((k + 2 : ℕ) : ℕ∞) ≤ (reachableFrames n r p).encard := by
    change ((k + 1 : ℕ) : ℕ∞) < (reachableFrames n r p).encard at hp
    cases hcard : (reachableFrames n r p).encard with
    | top => exact le_top
    | coe m =>
      rw [hcard] at hp
      exact ENat.natCast_le_natCast.2 (Nat.succ_le_of_lt (ENat.natCast_lt_natCast.1 hp))
  obtain ⟨f, hf, hinj⟩ := (le_encard_iff_exists_fin_injective _ _).1 hle
  choose A halg hclosed hreach using fun i ↦
    ReachableFrame.exists_finite_support (hf i) (order_ne_zero_of_nonempty hn)
  let W : Finset ℂ := Finset.univ.biUnion A
  have hWalg (a : ℂ) (ha : a ∈ W) : IsAlgebraic ℚ a := by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 ha
    exact halg i a hi
  have hWclosed : (W : Set ℂ) ⊆ closedBall p r := by
    intro a ha
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 ha
    exact hclosed i hi
  refine ⟨p, W, hWalg, hWclosed, ⟨⟨p, hWclosed⟩, fun s ⟨q, hq⟩ ↦ ?_⟩⟩
  apply csInf_le (bddBelow_frameThresholdRadii n k)
  have hlt : ((k + 1 : ℕ) : ℕ∞) < ((k + 2 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self _
  refine ⟨q, hlt.trans_le ?_⟩
  refine (le_encard_iff_exists_fin_injective _ _).2 ⟨f, fun i ↦ hreach i q s ?_, hinj⟩
  intro a ha
  exact hq (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, ha⟩)

/-- Every attained frame threshold is algebraic. -/
theorem isAlgebraic_frameThreshold {n : ℕ} (hn : (infiniteRadii n).Nonempty) (k : ℕ) :
    IsAlgebraic ℚ (frameThreshold n k) := by
  obtain ⟨p, A, halg, hclosed, hleast⟩ := exists_finite_enclosing_witness_frameThreshold hn k
  exact isAlgebraic_of_isLeast_enclosing_radius (Finset.finite_toSet A).isCompact hclosed hleast
    (fun a ha ↦ halg a ha.1)

/-- For orders admitting an infinite group, thresholds are nondecreasing in the required number
of affine frames. -/
theorem monotone_frameThreshold {n : ℕ} (hn : (infiniteRadii n).Nonempty) :
    Monotone (frameThreshold n) := by
  intro k l hkl
  obtain ⟨p, hp⟩ := frameThreshold_mem_frameThresholdRadii hn l
  exact csInf_le (bddBelow_frameThresholdRadii n k) ⟨p,
    (ENat.natCast_le_natCast.2 (Nat.add_le_add_right hkl 1)).trans_lt hp⟩

/-- If some radius gives an infinite group, the critical radius is the supremum of the frame
thresholds. -/
theorem criticalRadius_eq_iSup_frameThreshold {n : ℕ} (hn : (infiniteRadii n).Nonempty) :
    criticalRadius n = ⨆ k : ℕ, frameThreshold n k := by
  have hbound (k : ℕ) : frameThreshold n k ≤ criticalRadius n :=
    csInf_le (bddBelow_frameThresholdRadii n k) (criticalRadius_mem_frameThresholdRadii hn k)
  refine le_antisymm ?_ (ciSup_le hbound)
  apply le_of_forall_lt_imp_le_of_dense
  intro s hs
  let _ : Finite (GG n n s s) := finite_GG_of_lt_criticalRadius hs
  let k := (nthRootsFinset n (1 : ℂ)).card * Nat.card (GG n n s s)
  have hnot : s ∉ frameThresholdRadii n k := by
    rintro ⟨p, hp⟩
    have hle : (reachableFrames n s p).encard ≤ (k : ℕ∞) := by
      simpa only [k, Nat.cast_mul] using encard_reachableFrames_le_card
        (order_ne_zero_of_nonempty hn) p
    exact hp.not_ge (hle.trans (ENat.natCast_le_natCast.2 (Nat.le_succ k)))
  have hle : s ≤ frameThreshold n k := by
    by_contra! h
    exact hnot (mem_frameThresholdRadii_of_le h.le (frameThreshold_mem_frameThresholdRadii hn k))
  have hbdd : BddAbove (range (frameThreshold n)) := by
    refine ⟨criticalRadius n, ?_⟩
    rintro _ ⟨l, rfl⟩
    exact hbound l
  exact hle.trans (le_ciSup hbdd k)

end TDCSG.CriticalRadius

end

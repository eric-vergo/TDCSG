/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.MinimalBoundary
public import TDCSG.CriticalRadius.RejoinCount
import TDCSG.CriticalRadius.HeightPair
import TDCSG.CriticalRadius.RayResynchronization
import TDCSG.CriticalRadius.SmallFrameRank

/-!
# Disjoint limiting branches or a reachable boundary chord

If two limiting branches can rejoin only after each encounters a boundary center
missed by the other, a rejoin gives distinct limiting boundary offsets in one
infinite orbit. Their difference belongs to twice the integral rotation ring.
With at least three supported heights on finitely many parallel slices, the
branches must stay disjoint.
-/

@[expose] public section

open Complex IntermediateField Metric Set

namespace TDCSG.CriticalRadius

/-- A chord between distinct boundary offsets of the ray, realized by a translation
frame in a single infinite physical orbit. -/
def HasReachableBoundaryChord (n : ℕ) (r : ℝ) (p : ℂ) (a : ℕ → ℂ) : Prop :=
  ∃ x ∈ rayBoundaryOffsets r p a, ∃ w ∈ rayBoundaryOffsets r p a,
    x ≠ w ∧ w - x ∈ twiceRotationRing n ∧ IsAlgebraic ℚ (w - x) ∧
    ∃ d ∈ ({leftCenter, rightCenter} : Set ℂ), ∃ e ∈ ({leftCenter, rightCenter} : Set ℂ),
      (orbit n n r r (d + x)).Infinite ∧ e + w ∈ orbit n n r r (d + x) ∧
      ReachableFrame n r (d + x) (1, e + w - (d + x))

variable {n : ℕ} {p V : ℂ} {r : ℝ} {a c b d e f : ℕ → ℂ}

private theorem IsSwitchRay.reachable_iff_first (h : IsSwitchRay n r p a c)
    (hn : n ≠ 0) (v : ℂ) (i : ℕ) :
    ReachableFrame n r (p + v) (1, c i - (a i + v)) ↔
      ReachableFrame n r (p + v) (1, c 0 - (a 0 + v)) := by
  induction i with
  | zero => exact Iff.rfl
  | succ i ih =>
    rw [← ih]
    have ha (j : ℕ) : dist (p + v) (a j + v) ≤ r := by rw [dist_add_right]; exact h.active j
    obtain ⟨k, hk⟩ := h.step i
    constructor
    · intro hframe
      exact hframe.switch hn (h.center _) (h.center _) (ha _) (ha _)
        ⟨k, by rw [add_sub_add_right_eq_sub, ← neg_sub, mul_neg, hk, neg_sub]⟩
    · intro hframe
      exact hframe.switch hn (h.center _) (h.center _) (ha _) (ha _)
        ⟨k, by rw [add_sub_add_right_eq_sub, hk]⟩

/-- Any two states on rays with a common initial state are connected by a translation
frame between their physical evaluations. -/
theorem IsSwitchRay.reachable_between_branches (h : IsSwitchRay n r p b d)
    (hn : n ≠ 0) (h' : IsSwitchRay n r p e f) (h₀ : (b 0, d 0) = (e 0, f 0)) (i j : ℕ) :
    ReachableFrame n r (d i + (p - b i)) (1, f j + (p - e j) - (d i + (p - b i))) := by
  let v := d i - b i
  have hs : ReachableFrame n r (p + v) (1, d i - (b i + v)) := by
    simp only [v, add_sub_cancel, sub_self]
    exact .one
  have hfirst := (h.reachable_iff_first hn v i).mp hs
  rw [(Prod.mk.inj h₀).1, (Prod.mk.inj h₀).2] at hfirst
  have ht := (h'.reachable_iff_first hn v j).mpr hfirst
  convert ht using 1
  · unfold v
    ring
  · refine Prod.ext rfl ?_
    simp only [v]
    ring

/-- At prime power orders an intersection of pulled-back centers forces the
physical labels to agree, even on different rays through the same start. -/
theorem IsSwitchRay.label_eq_of_isPrimePow (h : IsSwitchRay n r p b d)
    (hpow : IsPrimePow n) (h' : IsSwitchRay n r p e f) (h₀ : (b 0, d 0) = (e 0, f 0))
    {i j : ℕ} (heq : b i = e j) : d i = f j := by
  have hf := h.reachable_between_branches hpow.ne_zero h' h₀ i j
  symm
  apply hf.center_eq_of_isPrimePow hpow (h.center i) (h'.center j)
  simp only [heq, one_mul]
  ring

/-- At a prime power order disjoint labelled tails already have disjoint
pulled-back centers. -/
theorem HasDisjointSwitchLimits.exists_disjoint_centers (hl : HasDisjointSwitchLimits a c)
    (hpow : IsPrimePow n) (h : IsSwitchRay n r p a c) :
    ∃ b d e : ℕ → ℂ, IsSwitchRayLimit a c b d ∧ IsSwitchRayLimit a c e d ∧ b 0 = e 0 ∧
      Disjoint (range fun i : ℕ ↦ b (i + 1)) (range fun i : ℕ ↦ e (i + 1)) := by
  obtain ⟨b, d, e, hb, he, h₀, hd⟩ := hl
  refine ⟨b, d, e, hb, he, h₀, disjoint_left.mpr ?_⟩
  rintro _ ⟨i, rfl⟩ ⟨j, hji⟩
  have heq := (hb.isSwitchRay hpow.ne_zero h).label_eq_of_isPrimePow hpow
    (he.isSwitchRay hpow.ne_zero h) (Prod.ext h₀ rfl) hji.symm
  exact disjoint_left.mp hd (mem_range_self i) ⟨j, Prod.ext hji heq.symm⟩

private theorem IsSwitchRay.chord_of_branch_contacts (h : IsSwitchRay n r p a c) (hn : n ≠ 0)
    (hb : IsSwitchRayLimit a c b d) (he : IsSwitchRayLimit a c e d) (h₀ : b 0 = e 0)
    {i j : ℕ} (hi : dist p (b i) = r) (hj : dist p (e j) = r) (hne : b i ≠ e j) :
    HasReachableBoundaryChord n r p a := by
  have hb' := hb.isSwitchRay hn h
  have he' := he.isSwitchRay hn h
  have hδ : p - e j - (p - b i) ∈ twiceRotationRing n := by
    have hb₀ := CosetWalk.sub_first_mem_twiceRotationRing hn hb'.center hb'.step i
    have he₀ := CosetWalk.sub_first_mem_twiceRotationRing hn he'.center he'.step j
    rw [h₀] at hb₀
    rw [sub_sub_sub_cancel_left]
    simpa only [sub_sub_sub_cancel_right] using sub_mem hb₀ he₀
  have hframe := hb'.reachable_between_branches hn he' (Prod.ext h₀ rfl) i j
  refine ⟨p - b i, ⟨by rwa [← dist_eq_norm], fun k ↦ hb.offsets_subset p k
    (subset_closure (mem_range_self i))⟩, p - e j, ⟨by rwa [← dist_eq_norm],
    fun k ↦ he.offsets_subset p k (subset_closure (mem_range_self j))⟩,
    fun h ↦ hne (sub_right_inj.mp h), hδ,
    isAlgebraic_of_mem_cyclotomicField (mem_cyclotomicField_of_mem_twiceRotationRing hδ),
    d i, hb'.center i, d j, he'.center j, ?_, ?_, hframe⟩
  · rw [orbit_eq_of_mem (hb'.eval_mem_orbit i)]
    exact hb'.infinite_orbit
  · simpa only [one_mul, add_sub_cancel] using hframe.eval_mem_orbit

/-- On a finite family of parallel slices, a reachable chord places the squared
critical radius in the field generated by any visited height over the algebraic reals. -/
theorem HasReachableBoundaryChord.sq_mem_adjoin_slice_height
    (hc : HasReachableBoundaryChord n (criticalRadius n) p a)
    (hn : n ≠ 0) (h : IsSwitchRay n (criticalRadius n) p a c) (hV : ‖V‖ = 1)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
    (htr : Transcendental ℚ (criticalRadius n)) (j : ℕ) :
    criticalRadius n ^ 2 ∈ (algebraicClosure ℚ ℝ)⟮((a j - p) / V).im⟯ := by
  obtain ⟨x, hx, w, hw, hne, _, hδ, -⟩ := hc
  have hVa := isAlgebraic_direction_of_parallel_slices hn hV h.infinite_range_pulledBack
    h.center h.step hf
  have hdiff : IsAlgebraic ℚ (-w / V - -x / V) := by
    rw [← sub_div, neg_sub_neg, div_eq_mul_inv, ← neg_sub]
    exact hδ.neg.mul hVa.inv
  obtain ⟨i, hi⟩ := (boundarySliceHeights_subset_recurrentSliceHeights
    (mem_boundarySliceHeights_of_mem_rayBoundaryOffsets hf hx)).exists
  have hsq (z : ℂ) (hz : ‖z‖ = criticalRadius n) :
      (-z / V).re ^ 2 + (-z / V).im ^ 2 = criticalRadius n ^ 2 := by
    rw [pow_two, pow_two, ← normSq_apply, ← Complex.sq_norm, norm_div, norm_neg, hV, div_one, hz]
  apply (sq_mem_adjoin_slice_height_iff_exists_algebraic_displacement hn hV
    h.infinite_range_pulledBack h.center h.active h.step hf htr j).mpr
  refine ⟨_, _, _, _, ?_, ?_, ?_, hsq x hx.1, hsq w hw.1, ?_⟩
  · rw [← hi]
    exact isAlgebraic_sub_slice_heights hn hVa h.center h.step i j
  · simpa only [sub_im] using isAlgebraic_im hdiff
  · simpa only [sub_re] using isAlgebraic_re hdiff
  · have hV₀ := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
    exact fun he ↦ hne (neg_injective ((div_left_inj₀ hV₀).mp
      (Complex.ext (congrArg Prod.fst he) (congrArg Prod.snd he))))

/-- Every critical ray has two limiting branches with disjoint positive tails
or a reachable chord of distinct limiting offsets in one infinite orbit. -/
theorem IsSwitchRay.disjoint_limits_or_reachable_chord
    (h : IsSwitchRay n (criticalRadius n) p a c) (hn : n ≠ 0) :
    HasDisjointSwitchLimits a c ∨ HasReachableBoundaryChord n (criticalRadius n) p a ∧
      ∃ u, (limitBoundaryCenters a c p (criticalRadius n) u).Nontrivial := by
  obtain ⟨b, d, e, hb, he, h₀, _, hrejoin⟩ :=
    h.exists_limits_of_failed_resynchronizations hn (h.exists_not_resynchronizes hn)
  by_cases hd : Disjoint (range fun i : ℕ ↦ (b (i + 1), d (i + 1)))
      (range fun i : ℕ ↦ (e (i + 1), d (i + 1)))
  · exact Or.inl ⟨b, d, e, hb, he, h₀, hd⟩
  obtain ⟨_, ⟨m, rfl⟩, ⟨k, hkm⟩⟩ := not_disjoint_iff.mp hd
  obtain ⟨⟨i, _, hi, hmiss⟩, ⟨j, hj, hj', _⟩⟩ :=
    hrejoin (Nat.succ_pos m) (Nat.succ_pos k) hkm.symm
  have hne := hmiss j hj.2.le
  exact Or.inr ⟨h.chord_of_branch_contacts hn hb he h₀ hi hj' hne,
    (b 0, d 0), b i, ⟨hi, b, d, 0, i, hb, rfl, rfl⟩,
    e j, ⟨hj', e, d, 0, j, he, Prod.ext h₀.symm rfl, rfl⟩, hne⟩

/-- At least three supported heights force disjoint limiting branches. -/
theorem IsSwitchRay.hasDisjointSwitchLimits_of_three_le_card
    (h : IsSwitchRay n (criticalRadius n) p a c) (hn : n ≠ 0) (hV : ‖V‖ = 1)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
    {Y : ℝ} {S : Finset ℝ} {q : ℝ → ℚ} (hs : IsNormalizedWidthSupport (criticalRadius n) Y S q)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) (j : ℕ)
    (hY : IsAlgebraic ℚ (((a j - p) / V).im - Y)) (hcard : 3 ≤ S.card) :
    HasDisjointSwitchLimits a c := by
  rcases h.disjoint_limits_or_reachable_chord hn with hd | ⟨_, u, hu⟩
  · exact hd
  have hsub := h.subsingleton_limitBoundaryCenters hn hV hf hs htr j hY hcard u
  exact (hu.not_subsingleton hsub).elim

end TDCSG.CriticalRadius

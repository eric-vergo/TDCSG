/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.BlockSync
public import TDCSG.CriticalRadius.TripodLimit
import TDCSG.CriticalRadius.PreferredLimits
import TDCSG.CriticalRadius.RayOrbitClosure
import TDCSG.CriticalRadius.RayResynchronization
import TDCSG.CriticalRadius.SyncReach

/-!
# Tripods in limits of preferred critical rays

Failure of bounded block synchronization produces pairs of limits with a long common
prefix but no later common block of the same length. Preferred comparison makes their
last common state well defined along the second ray. Passing to a limit at such states
gives a two-sided path and a third arm disjoint from it beyond the root.
-/

public section

open Filter Metric Set
open scoped Topology

namespace TDCSG.CriticalRadius

variable {n L : ℕ} {r : ℝ} {p : ℂ} {a c b d e f : ℕ → ℂ} {S : Set ℂ}
  {order : LinearOrder ℂ}

/-- Every limit of shifts of a recurrent ray is a limit of arbitrarily late shifts. -/
private theorem IsRecurrentSwitchRay.limit_of_tendsto (hr : IsRecurrentSwitchRay a c)
    {s : ℕ → ℕ} {x : ℕ → ℂ × ℂ} (hx : Tendsto (switchRayShift a c ∘ s) atTop (𝓝 x)) :
    IsSwitchRayLimit a c (fun i ↦ (x i).1) (fun i ↦ (x i).2) := by
  intro N
  refine mem_closure_iff.mpr fun U hU hxU ↦ ?_
  obtain ⟨q, hq⟩ := (hx.eventually (hU.mem_nhds hxU)).exists
  obtain ⟨_, hB⟩ := hr hU ⟨_, hq, subset_closure (mem_range_self (s q))⟩
  obtain ⟨k, -, hk⟩ := hB N
  exact ⟨_, hk, N + k, Nat.le_add_right _ _, rfl⟩

/-- On a fixed finite window, equalities between two limits with a common root
correspond exactly to label and displacement matches on approximating blocks. -/
private theorem IsSwitchRay.eventually_matches_pair
    (h : IsSwitchRay n r p a c) {s t : ℕ → ℕ} {x y : ℕ → ℂ × ℂ}
    (hx : Tendsto (switchRayShift a c ∘ s) atTop (𝓝 x))
    (hy : Tendsto (switchRayShift a c ∘ t) atTop (𝓝 y)) (hstart : x 0 = y 0) (N : ℕ) :
    ∀ᶠ q in atTop, ∀ i ≤ N, ∀ j ≤ N, x i = y j ↔
      c (s q + i) = c (t q + j) ∧ a (s q + i) - a (s q) = a (t q + j) - a (t q) := by
  filter_upwards [h.eventually_matches_block h.order_ne_zero hx N,
    h.eventually_matches_block h.order_ne_zero hy N] with q hq₁ hq₂ i hi j hj
  rw [(hq₁ i hi).1, (hq₁ i hi).2, (hq₂ j hj).1, (hq₂ j hj).2, hstart, sub_left_inj,
    Prod.ext_iff, and_comm]

/-- Failure of bounded block synchronization gives two limits agreeing initially
through step `L` but sharing no further block of `L` steps at positive indices. -/
theorem IsSwitchRay.exists_limits_of_no_block_sync
    (h : IsSwitchRay n r p a c) (hr : IsRecurrentSwitchRay a c)
    (hfail : ¬ HasUniformBlockSync a c L) :
    ∃ b d e f : ℕ → ℂ, IsSwitchRayLimit a c b d ∧ IsSwitchRayLimit a c e f ∧
      (∀ t ≤ L, (b t, d t) = (e t, f t)) ∧
      ∀ i j : ℕ, 0 < i → 0 < j → ¬ ∀ t ≤ L, (b (i + t), d (i + t)) = (e (j + t), f (j + t)) := by
  let ε (q : ℕ) := (1 : ℝ) / (q + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  unfold HasUniformBlockSync at hfail
  push Not at hfail
  choose s t hmatch hclose hno using fun q : ℕ ↦ hfail (ε q) (by unfold ε; positivity) q
  obtain ⟨x, y, φ, hφ, hx, hy, hstart⟩ :=
    h.exists_paired_shift_subseq (s := s) (t := t) hε (fun q ↦ (hclose q).le)
      (fun q ↦ (hmatch q 0 (Nat.zero_le _)).1)
  refine ⟨_, _, _, _, hr.limit_of_tendsto hx, hr.limit_of_tendsto hy, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := (h.eventually_matches_pair hx hy hstart L).exists
    simp only [Function.comp_apply] at hq
    intro i hi
    obtain ⟨hc, hd⟩ := hmatch (φ q) i hi
    exact (hq i hi i hi).mpr ⟨hc, by linear_combination -hd⟩
  · intro m k hm hk hnext
    change ∀ l ≤ L, x (m + l) = y (k + l) at hnext
    obtain ⟨q, hq, hpair⟩ := ((hφ.tendsto_atTop.eventually_ge_atTop (max m k)).and
      (h.eventually_matches_pair hx hy hstart (max m k + L))).exists
    simp only [Function.comp_apply] at hpair
    obtain ⟨hc, hd⟩ := (hpair m (by omega) k (by omega)).mp (hnext 0 (Nat.zero_le _))
    refine hno (φ q) m k ⟨hm, by omega, hk, by omega, hc, hd⟩ ?_
    intro l hl
    obtain ⟨hc', hd'⟩ := (hpair (m + l) (by omega) (k + l) (by omega)).mp (hnext l hl)
    rw [Nat.add_assoc, Nat.add_assoc]
    exact ⟨hc', by linear_combination hd - hd'⟩

/-- The boundary centres support only finitely many labelled states. -/
private theorem IsSwitchRay.finite_boundary_indices (h : IsSwitchRay n r p a c) :
    Set.Finite {i | dist p (a i) = r} := by
  refine Set.Finite.of_injOn (f := fun i ↦ (a i, c i)) ?_ h.injective.injOn
    ((h.finite_centres_on_sphere h.order_ne_zero p).prod
      ((finite_singleton rightCenter).insert leftCenter))
  exact fun i hi ↦ ⟨⟨mem_range_self i, mem_sphere.mpr ((dist_comm _ _).trans hi)⟩, h.center i⟩

/-- Infinitely many meetings on the second ray give meetings arbitrarily far out
on both rays, since each state occurs at most once on the second ray. -/
private theorem IsSwitchRay.exists_late_meeting (h : IsSwitchRay n r p e f)
    (hinf : {j | ∃ i, (b i, d i) = (e j, f j)}.Infinite) (M N : ℕ) :
    ∃ i j, M < i ∧ N < j ∧ (b i, d i) = (e j, f j) := by
  have hfin := ((finite_Iic M).image (fun i ↦ (b i, d i))).preimage h.injective.injOn
  obtain ⟨j, ⟨⟨i, hij⟩, hnot⟩, hj⟩ := (hinf.sdiff hfin).exists_gt N
  exact ⟨i, j, lt_of_not_ge (fun hi ↦ hnot ⟨i, hi, hij⟩), hj, hij⟩

/-- After their last common state along the second ray, that ray misses the entire
first ray. The shared prefix puts this state at or after step `L` on both rays. -/
theorem IsPreferredSwitchRay.exists_last_rejoin
    (h : IsPreferredSwitchRay n r p S order a c) (hS : IsSwitchRayRestriction S)
    (hb : IsSwitchRayLimit a c b d) (he : IsSwitchRayLimit a c e f)
    (hcommon : ∀ t ≤ L, (b t, d t) = (e t, f t))
    (hno : ∀ i j : ℕ, 0 < i → 0 < j →
      ¬ ∀ t ≤ L, (b (i + t), d (i + t)) = (e (j + t), f (j + t))) :
    ∃ i j : ℕ, L ≤ i ∧ L ≤ j ∧ (b i, d i) = (e j, f j) ∧
      ∀ t k : ℕ, j < k → (b t, d t) ≠ (e k, f k) := by
  have hn := h.toIsSwitchRay.order_ne_zero
  have hb' := hb.isSwitchRay hn h.toIsSwitchRay
  have he' := he.isSwitchRay hn h.toIsSwitchRay
  let J := {j | ∃ i, (b i, d i) = (e j, f j)}
  have hJ : J.Finite := by
    by_contra hinf
    obtain ⟨M, hM⟩ := Set.Finite.exists_le hb'.finite_boundary_indices
    obtain ⟨N, hN⟩ := Set.Finite.exists_le he'.finite_boundary_indices
    obtain ⟨i, j, hi, hj, hij⟩ := he'.exists_late_meeting hinf M N
    obtain ⟨u, v, hu, hv, huv⟩ := he'.exists_late_meeting hinf (i + L) (j + L)
    have hend : (b (i + (u - i)), d (i + (u - i))) = (e (j + (v - j)), f (j + (v - j))) := by
      rwa [Nat.add_sub_of_le (by omega : i ≤ u), Nat.add_sub_of_le (by omega : j ≤ v)]
    have heq := h.eq_of_rejoin_of_boundary_eq hn hS hb he hij hend
      (fun l _ hl ↦ False.elim ((hN (j + l) hl).not_gt (by omega)))
      (fun l _ hl ↦ False.elim ((hM (i + l) hl).not_gt (by omega)))
    exact hno i j (by omega) (by omega) fun t ht ↦ heq.2 t (by omega)
  obtain ⟨j, ⟨i, hij⟩, hmax⟩ := J.exists_max_image id hJ ⟨L, L, hcommon L le_rfl⟩
  have hj : L ≤ j := hmax L ⟨L, hcommon L le_rfl⟩
  refine ⟨i, j, ?_, hj, hij, fun t k hk htk ↦ hk.not_ge (hmax k ⟨t, htk⟩)⟩
  by_contra! hi
  have : i = j := he'.injective ((hcommon i hi.le).symm.trans hij)
  omega

/-- Every tail of a late-shift limit of a recurrent ray has the same closure of
labelled centres as the recurrent ray. -/
theorem IsSwitchRayLimit.closure_labelled_centres_tail_eq (hl : IsSwitchRayLimit a c b d)
    (hr : IsRecurrentSwitchRay a c) (m : ℕ) :
    closure ((fun i ↦ (b i, d i)) '' Ici m) = closure (range fun i ↦ (a i, c i)) := by
  let g (z : ℂ × ℂ) := (-z.1, z.2)
  have hg : Continuous g := continuous_fst.neg.prodMk continuous_snd
  have heq := congrArg (fun K ↦ closure (g '' K)) (hl.closure_states_tail_eq hr 0 m)
  simpa only [closure_image_closure hg, image_image, ← range_comp', g, zero_sub, neg_neg] using heq

/-- A late-shift limit of a recurrent ray has the same closure of labelled centres. -/
theorem IsSwitchRayLimit.closure_labelled_centres_eq (hl : IsSwitchRayLimit a c b d)
    (hr : IsRecurrentSwitchRay a c) :
    closure (range fun i ↦ (b i, d i)) = closure (range fun i ↦ (a i, c i)) := by
  simpa only [Ici_zero_eq_univ, image_univ] using hl.closure_labelled_centres_tail_eq hr 0

/-- The past ending at any index of a two-sided limiting path has the full
labelled state closure of the recurrent ray. -/
theorem IsRecurrentSwitchRay.closure_past_eq (hr : IsRecurrentSwitchRay a c)
    {x : ℤ → ℂ × ℂ}
    (hx : ∀ j : ℤ, IsSwitchRayLimit a c (fun i ↦ (x (j + i)).1) (fun i ↦ (x (j + i)).2))
    (m : ℤ) :
    closure (range fun i : ℕ ↦ x (m - i)) = closure (range fun i ↦ (a i, c i)) := by
  refine Subset.antisymm (closure_minimal (range_subset_iff.mpr fun i ↦ ?_) isClosed_closure) ?_
  · rw [← (hx (m - i)).closure_labelled_centres_eq hr]
    exact subset_closure ⟨0, by simp⟩
  intro z hz
  refine mem_closure_iff.mpr fun U hU hzU ↦ ?_
  obtain ⟨W, hW, hzW, hWU⟩ := normal_exists_closure_subset isClosed_singleton hU
    (singleton_subset_iff.mpr hzU)
  obtain ⟨B, hB⟩ := hr.bounded_gap_of_continuous continuous_id hW hz (hzW (mem_singleton z))
  -- The window of B + 1 states ending at m contains a visit to the closure of W.
  let F (k : ℕ) := (fun v : ℕ → ℂ × ℂ ↦ v k) ⁻¹' closure W
  have hclosed : IsClosed (⋃ k ∈ Iic B, F k) :=
    (finite_Iic B).isClosed_biUnion fun k _ ↦ isClosed_closure.preimage (continuous_apply k)
  have hmem : (fun i : ℕ ↦ x (m - B + i)) ∈ ⋃ k ∈ Iic B, F k := by
    refine closure_minimal ?_ hclosed (hx (m - B) 0)
    rintro _ ⟨j, -, rfl⟩
    obtain ⟨k, hk, hvisit⟩ := hB j
    exact mem_iUnion₂.mpr ⟨k, hk, subset_closure hvisit⟩
  obtain ⟨k, hk, hvisit⟩ := mem_iUnion₂.mp hmem
  have hk' : k ≤ B := hk
  exact ⟨_, hWU hvisit, B - k, congrArg x (by omega)⟩

/-- A tripod in the limit set of a limit also belongs to the original limit set. -/
theorem HasSwitchTripod.of_limit (hl : IsSwitchRayLimit a c b d)
    (ht : HasSwitchTripod b d) : HasSwitchTripod a c := by
  obtain ⟨x, e, f, hx, he, hroot, hdisj⟩ := ht
  exact ⟨x, e, f, fun j ↦ hl.trans (hx j), hl.trans he, hroot, hdisj⟩

/-- A recurrent limit of a preferred ray at a transcendental critical radius
has a tripod in its own limit set. -/
private theorem IsPreferredSwitchRay.hasSwitchTripod_of_recurrent_limit
    (h : IsPreferredSwitchRay n (criticalRadius n) p S order a c)
    (hS : IsSwitchRayRestriction S) (htr : ¬ IsAlgebraic ℚ (criticalRadius n))
    (hl : IsSwitchRayLimit a c b d) (hr : IsRecurrentSwitchRay b d) :
    HasSwitchTripod b d := by
  have hb := hl.isSwitchRay h.toIsSwitchRay.order_ne_zero h.toIsSwitchRay
  apply hb.exists_tripod_of_long_arms
  intro L
  have hfail : ¬ HasUniformBlockSync b d L :=
    fun hs ↦ htr (h.isAlgebraic_of_recurrent_block_sync hS hl hr hs)
  obtain ⟨u, v, w, z, hu, hw, hcommon, hno⟩ := hb.exists_limits_of_no_block_sync hr hfail
  obtain ⟨i, j, hi, -, hij, hdisj⟩ :=
    h.exists_last_rejoin hS (hl.trans hu) (hl.trans hw) hcommon hno
  exact ⟨u, v, w, z, i, j, hu, hw, hi, hij, hdisj⟩

/-- Every late-shift limit of a preferred ray at a transcendental critical radius has
a tripod in its limit set. -/
theorem IsPreferredSwitchRay.hasSwitchTripod_of_limit
    (h : IsPreferredSwitchRay n (criticalRadius n) p S order a c)
    (hS : IsSwitchRayRestriction S) (htr : ¬ IsAlgebraic ℚ (criticalRadius n))
    (hl : IsSwitchRayLimit a c b d) : HasSwitchTripod b d := by
  have hn := h.toIsSwitchRay.order_ne_zero
  obtain ⟨e, f, -, he, hr⟩ := (hl.isSwitchRay hn h.toIsSwitchRay).exists_recurrent hn
  exact (h.hasSwitchTripod_of_recurrent_limit hS htr (hl.trans he) hr).of_limit he

/-- At a transcendental critical radius, the limits of every preferred switch ray
contain a two-sided path and a third arm meeting it only at its root. -/
theorem IsPreferredSwitchRay.hasSwitchTripod
    (h : IsPreferredSwitchRay n (criticalRadius n) p S order a c)
    (hS : IsSwitchRayRestriction S) (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) :
    HasSwitchTripod a c := by
  obtain ⟨b, d, -, hl, hr⟩ := h.toIsSwitchRay.exists_recurrent h.toIsSwitchRay.order_ne_zero
  exact (h.hasSwitchTripod_of_recurrent_limit hS htr hl hr).of_limit hl

/-- Every tie-breaking order admits a preferred ray with a tripod in its limit set
when the critical radius is transcendental. -/
theorem exists_preferred_tripod (htr : ¬ IsAlgebraic ℚ (criticalRadius n))
    (order : LinearOrder ℂ) :
    ∃ (p : ℂ) (a c : ℕ → ℂ), IsPreferredSwitchRay n (criticalRadius n) p univ order a c ∧
      HasSwitchTripod a c := by
  obtain ⟨p, a, c, h, -⟩ := exists_preferred_disjoint_limits htr order
  exact ⟨p, a, c, h, h.hasSwitchTripod isSwitchRayRestriction_univ htr⟩

end TDCSG.CriticalRadius

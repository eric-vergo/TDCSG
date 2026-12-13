/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.StrictOrbit
public import TDCSG.Family.InfiniteIsolation
import TDCSG.Family.PlaneReturnIsolation
import TDCSG.Family.WordIsolation

/-!
# Finite strict orbits and interior seeds

If a seed has a finite strict orbit and is not finitely isolated, every neighborhood of the
seed contains an open ball on which the orbit size is bounded by the order times the size of
the strict orbit. In particular, a seed in the interior of the infinite-orbit locus with a
finite strict orbit is finitely isolated.
-/

@[expose] public section

open Complex Filter Metric Polynomial Set
open TDCSG.CriticalRadius
open scoped Topology

namespace TDCSG.Family

variable {n : ℕ} {r : ℝ} {p : ℂ}

private def strictReachableFrames (n : ℕ) (r : ℝ) (p : ℂ) : Set (ℂ × ℂ) :=
  ⋃ s < r, reachableFrames n s p

private theorem encard_strictReachableFrames_le (hn : n ≠ 0) :
    (strictReachableFrames n r p).encard ≤ n * (strictOrbit n r p).encard := by
  let f : ℂ × ℂ → ℂ × ℂ := fun x ↦ (x.1, x.1 * p + x.2)
  calc
    _ ≤ ((nthRootsFinset n (1 : ℂ) : Set ℂ) ×ˢ strictOrbit n r p).encard :=
      encard_le_encard_of_injOn (f := f) (fun x hx ↦ ?_) ?_
    _ = _ := by rw [encard_prod, encard_coe_eq_coe_finsetCard,
      (Complex.isPrimitiveRoot_exp n hn).card_nthRootsFinset]
  · obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 hx
    have hframe : ReachableFrame n s p x := hx
    exact ⟨(mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).2 (hframe.pow_fst_eq_one hn),
      ⟨s, hs, hframe.eval_mem_orbit⟩⟩
  · rintro ⟨u, b⟩ _ ⟨v, d⟩ _ he
    have hu : u = v := congrArg Prod.fst he
    subst v
    exact Prod.ext rfl (add_left_cancel (congrArg Prod.snd he))

private theorem subset_strictReachableFrames_of_active {q : ℂ}
    (h : ∀ f ∈ strictReachableFrames n r p, ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ),
      f.1 * q + f.2 ∈ closedBall c r → f.1 * p + f.2 ∈ ball c r) :
    reachableFrames n r q ⊆ strictReachableFrames n r p := by
  intro f hf
  change ReachableFrame n r q f at hf
  induction hf with
  | one => exact mem_iUnion₂.2 ⟨r - 1, sub_lt_self _ zero_lt_one, ReachableFrame.one⟩
  | @step u b c _ hc hmem ih =>
    have hlt := mem_ball.1 (h (u, b) ih c hc hmem)
    obtain ⟨s, hs, hframe⟩ := mem_iUnion₂.1 ih
    have hf : ReachableFrame n s p (u, b) := hframe
    exact mem_iUnion₂.2 ⟨max s (dist (u * p + b) c), max_lt hs hlt,
      (hf.mono (le_max_left _ _)).step hc (mem_closedBall.2 (le_max_right _ _))⟩

/-- Near a seed with finite strict orbit, every infinite full orbit starts in a disk
with algebraic center whose boundary passes through the seed. -/
theorem exists_pos_algebraic_contact_of_finite_strictOrbit (hn : n ≠ 0)
    (hp : (strictOrbit n r p).Finite) :
    ∃ ε > (0 : ℝ), ∀ y : ℂ, dist y p < ε → (orbit n n r r y).Infinite →
      ∃ c : ℂ, IsAlgebraic ℚ c ∧ dist p c = r ∧ dist y c ≤ r := by
  obtain ⟨ε, hε, hgap⟩ := exists_radius_add_le_dist_of_finite (r := r) hp
  refine ⟨ε, hε, fun y hy hinf ↦ ?_⟩
  by_contra h
  have hsub : reachableFrames n r y ⊆ strictReachableFrames n r p := by
    apply subset_strictReachableFrames_of_active
    intro f hf c hc hyc
    obtain ⟨s, hs, hframe⟩ := mem_iUnion₂.mp hf
    have hf' : ReachableFrame n s p f := hframe
    have hu := hf'.pow_fst_eq_one hn
    have he (x : ℂ) := dist_affine_eq_dist_pullback (b := f.2) (p := x) (c := c)
      (norm_eq_one_of_pow_eq_one hu hn)
    refine mem_ball.mpr (lt_of_not_ge fun hle ↦ ?_)
    rcases hle.eq_or_lt with hpc | hpc
    · refine h ⟨(c - f.2) / f.1, ?_, (he p).symm.trans hpc.symm,
        (he y).symm.trans_le (mem_closedBall.mp hyc)⟩
      rw [div_eq_mul_inv]
      exact ((isAlgebraic_of_mem_centers hc).sub (hf'.isAlgebraic_snd hn)).mul
        (isAlgebraic_of_pow_eq_one hn hu).inv
    · have htri := dist_triangle p y ((c - f.2) / f.1)
      rw [← he p, ← he y, dist_comm p y] at htri
      linarith only [htri, hy, mem_closedBall.mp hyc,
        hgap _ ⟨s, hs, hf'.eval_mem_orbit⟩ _ hc hpc]
  have hfin : (reachableFrames n r y).Finite := by
    apply finite_of_encard_le_coe (k := n * (strictOrbit n r p).ncard)
    rw [Nat.cast_mul, hp.cast_ncard_eq]
    exact (encard_le_encard hsub).trans (encard_strictReachableFrames_le hn)
  rw [← image_reachableFrames_eq_orbit hn] at hinf
  exact hinf (hfin.image _)

/-- Every neighborhood of a seed that has a finite strict orbit and is not finitely isolated
contains an open ball on which the full orbit size is at most the order times the strict orbit
size of the original seed. -/
theorem mem_closure_interior_encard_orbit_le_of_not_finitelyIsolated (hn : n ≠ 0)
    (hp : (strictOrbit n r p).Finite) (h : ¬ FinitelyIsolated n r p) :
    p ∈ closure (interior {q : ℂ | (orbit n n r r q).encard ≤ n * (strictOrbit n r p).encard}) := by
  classical
  let F := strictReachableFrames n r p
  have hcard : F.encard ≤ n * (strictOrbit n r p).encard :=
    encard_strictReachableFrames_le hn
  have hF : F.Finite := finite_of_encard_le_coe (k := n * (strictOrbit n r p).ncard) (by
    rw [Nat.cast_mul, hp.cast_ncard_eq]
    exact hcard)
  have hnorm {f : ℂ × ℂ} (hf : f ∈ F) : ‖f.1‖ = 1 := by
    obtain ⟨s, _, hs⟩ := mem_iUnion₂.1 hf
    exact norm_eq_one_of_pow_eq_one (ReachableFrame.pow_fst_eq_one hs hn) hn
  have heval {f : ℂ × ℂ} (hf : f ∈ F) : f.1 * p + f.2 ∈ strictOrbit n r p := by
    obtain ⟨s, hs, hframe⟩ := mem_iUnion₂.1 hf
    exact ⟨s, hs, ReachableFrame.eval_mem_orbit hframe⟩
  have hreach {f : ℂ × ℂ} (hf : f ∈ F) : ReachableFrame n r p f := by
    obtain ⟨s, hs, hframe⟩ := mem_iUnion₂.1 hf
    exact ReachableFrame.mono hframe hs.le
  let C : Set ℂ := {leftCenter, rightCenter}
  let A : Set ((ℂ × ℂ) × ℂ) := (F ×ˢ C) ∩ {t | dist (t.1.1 * p + t.1.2) t.2 = r}
  have hFC : (F ×ˢ C).Finite := hF.prod ((finite_singleton rightCenter).insert leftCenter)
  let : Fintype A := ((hFC.subset inter_subset_left) : A.Finite).fintype
  choose T hTp hT using fun t : A ↦
    exists_positive_diskTests_of_frame_mem_closedBall (hreach t.2.1.1) t.2.1.2
      (mem_closedBall.2 (le_of_eq t.2.2))
  have hexists (W : Finset (GG n n r r × C)) :
      ∃ z : ℂ, z ≠ p ∧ ∀ t ∈ W, t ∈ diskTestSignature n r p ↔ t ∈ diskTestSignature n r z := by
    by_contra hW
    exact h ⟨W, fun q hq ↦ not_not.1 fun hne ↦ hW ⟨q, hne, hq⟩⟩
  obtain ⟨z, hzp, hz⟩ := hexists (Finset.univ.biUnion T)
  obtain ⟨δ, hδ, hgap⟩ := exists_radius_add_le_dist_of_finite (r := r) hp
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨w, hw, haway⟩ := exists_nearby_away_from_common_contacts hzp (lt_min hδ hε)
  have hwδ := mem_ball.1 (ball_subset_ball (min_le_left δ ε) hw)
  let D : Set ((ℂ × ℂ) × ℂ) := (F ×ˢ C) ∩ {t | r ≤ dist (t.1.1 * p + t.1.2) t.2}
  have hD : D.Finite := hFC.subset inter_subset_left
  have houtside (t : (ℂ × ℂ) × ℂ) (ht : t ∈ D) : r < dist (t.1.1 * w + t.1.2) t.2 := by
    have hdist (q : ℂ) :=
      dist_affine_eq_dist_pullback (b := t.1.2) (p := q) (c := t.2) (hnorm ht.1.1)
    have hle : r ≤ dist (t.1.1 * p + t.1.2) t.2 := ht.2
    rcases eq_or_lt_of_le hle with heq | hlt
    · let a : A := ⟨t, ht.1, heq.symm⟩
      have hzmem := mem_closedBall.1 (hT a z fun t' ht' ↦
        (hz t' (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ a, ht'⟩)).1 (hTp a ht'))
      change dist (t.1.1 * z + t.1.2) t.2 ≤ r at hzmem
      rw [hdist] at heq hzmem ⊢
      exact haway _ heq.symm hzmem
    · have htri := dist_triangle p w ((t.2 - t.1.2) / t.1.1)
      rw [← hdist p, ← hdist w, dist_comm p w] at htri
      linarith only [htri, hwδ, hgap _ (heval ht.1.1) _ ht.1.2 hlt]
  refine ⟨w, mem_interior_iff_mem_nhds.2 ?_,
    by rw [dist_comm]; exact mem_ball.1 (ball_subset_ball (min_le_right δ ε) hw)⟩
  have hnear : ∀ᶠ q in 𝓝 w, ∀ t ∈ D, r < dist (t.1.1 * q + t.1.2) t.2 := by
    refine hD.eventually_all.2 fun t ht ↦ ?_
    have hcont : Continuous (fun q : ℂ ↦ dist (t.1.1 * q + t.1.2) t.2) := by fun_prop
    exact hcont.continuousAt.eventually (eventually_gt_nhds (houtside t ht))
  refine hnear.mono fun q hq ↦ ?_
  have hsub : reachableFrames n r q ⊆ F :=
    subset_strictReachableFrames_of_active fun f hf c hc hmem ↦ by
      refine mem_ball.2 (lt_of_not_ge fun hle ↦ ?_)
      exact (hq (f, c) ⟨⟨hf, hc⟩, hle⟩).not_ge (mem_closedBall.1 hmem)
  rw [← image_reachableFrames_eq_orbit hn]
  exact (encard_image_le _ _).trans ((encard_le_encard hsub).trans hcard)

/-- A seed with finite strict orbit is finitely isolated if every seed in some neighborhood
has more orbit points than the order times the size of that strict orbit. -/
theorem finitelyIsolated_of_mem_interior_lt_encard_orbit (hn : n ≠ 0)
    (hp : (strictOrbit n r p).Finite)
    (h : p ∈ interior {q : ℂ | n * (strictOrbit n r p).encard < (orbit n n r r q).encard}) :
    FinitelyIsolated n r p := by
  by_contra hiso
  obtain ⟨ε, hε, hlarge⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h)
  obtain ⟨q, hq, hpq⟩ := Metric.mem_closure_iff.1
    (mem_closure_interior_encard_orbit_le_of_not_finitelyIsolated hn hp hiso) ε hε
  have hlargeq : n * (strictOrbit n r p).encard < (orbit n n r r q).encard :=
    hlarge (mem_ball.2 (by rwa [dist_comm]))
  exact hlargeq.not_ge (interior_subset hq)

/-- An interior point of the infinite-orbit locus with finite strict orbit is finitely isolated. -/
theorem finitelyIsolated_of_mem_interior_infinite_orbit (hn : n ≠ 0)
    (hp : (strictOrbit n r p).Finite) (h : p ∈ interior {q : ℂ | (orbit n n r r q).Infinite}) :
    FinitelyIsolated n r p := by
  refine finitelyIsolated_of_mem_interior_lt_encard_orbit hn hp (interior_mono ?_ h)
  intro q hq
  change (orbit n n r r q).Infinite at hq
  change n * (strictOrbit n r p).encard < (orbit n n r r q).encard
  rw [encard_eq_top_iff.2 hq, ← hp.cast_ncard_eq, ← Nat.cast_mul]
  exact ENat.natCast_lt_top _

/-- If a seed with finite strict orbit lies in the interior of the critical infinite-orbit locus,
the critical radius admits a finitely isolated point in an infinite orbit. -/
theorem criticalRadius_mem_infiniteIsolationRadii_of_mem_interior_infinite_orbit
    (hp : (strictOrbit n (criticalRadius n) p).Finite)
    (h : p ∈ interior {q : ℂ | (orbit n n (criticalRadius n) (criticalRadius n) q).Infinite}) :
    criticalRadius n ∈ infiniteIsolationRadii n := by
  have hinf := interior_subset h
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hinf⟩
  exact ⟨p, finitelyIsolated_of_mem_interior_infinite_orbit hn hp h, hinf⟩

/-- If a seed with finite strict orbit lies in the interior of the critical infinite-orbit locus,
the critical radius is algebraic. -/
theorem isAlgebraic_criticalRadius_of_mem_interior_infinite_orbit
    (hp : (strictOrbit n (criticalRadius n) p).Finite)
    (h : p ∈ interior {q : ℂ | (orbit n n (criticalRadius n) (criticalRadius n) q).Infinite}) :
    IsAlgebraic ℚ (criticalRadius n) :=
  isAlgebraic_of_mem_infiniteIsolationRadii
    (criticalRadius_mem_infiniteIsolationRadii_of_mem_interior_infinite_orbit hp h)

end TDCSG.Family

end

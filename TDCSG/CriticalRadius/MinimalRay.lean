/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.MinimalStrict
public import TDCSG.CriticalRadius.SwitchBridge
import Mathlib.Order.Interval.Set.Infinite
import TDCSG.CriticalRadius.RayOrbitClosure
import TDCSG.CriticalRadius.RayRejoin
import TDCSG.CriticalRadius.SyncReach

/-!
# Physical orbits of limiting rays in a minimal strict set

At a transcendental critical radius, every minimal strict set supports a recurrent ray
whose limits include a tripod and bridges in all directions. On each arm the evaluations
eventually share one strict orbit with closure the entire set. The two orbits of a
bridge are disjoint, although they belong to the same full orbit.
-/

@[expose] public section

open Complex Metric Set

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r : ℝ} {K : Set ℂ} {p : ℂ} {a c b d : ℕ → ℂ} {x : ℤ → ℂ × ℂ}

/-- All sufficiently late evaluations share one infinite strict orbit with closure `K`. -/
def HasDenseStrictTail (n : ℕ) (r : ℝ) (K : Set ℂ) (p : ℂ) (a c : ℕ → ℂ) : Prop :=
  ∃ O : Set ℂ, O.Infinite ∧ closure O = K ∧
    ∃ N : ℕ, ∀ i ≥ N, dist p (a i) < r ∧ strictOrbit n r (c i + (p - a i)) = O

/-- The two directions of a bridge eventually evaluate into disjoint infinite strict
orbits with closure `K`. Both are rooted on the boundary in the full orbit of the contact. -/
def HasDenseBridgeTails (n : ℕ) (r : ℝ) (K : Set ℂ) (p : ℂ) (x : ℤ → ℂ × ℂ) : Prop :=
  let E (i : ℤ) := (x i).2 + (p - (x i).1)
  ∃ y ∈ K ∩ diskBoundary r, ∃ z ∈ K ∩ diskBoundary r,
    orbit n n r r y = orbit n n r r (E 0) ∧ orbit n n r r z = orbit n n r r (E 0) ∧
    (strictOrbit n r y).Infinite ∧ (strictOrbit n r z).Infinite ∧
    Disjoint (strictOrbit n r y) (strictOrbit n r z) ∧
    closure (strictOrbit n r y) = K ∧ closure (strictOrbit n r z) = K ∧
    ∃ M : ℕ, ∀ i j : ℤ, i < -(M : ℤ) → (M : ℤ) < j →
      strictOrbit n r (E i) = strictOrbit n r y ∧ strictOrbit n r (E j) = strictOrbit n r z

/-- Evaluations stay in a closed set under limits of late shifts. -/
theorem IsSwitchRayLimit.eval_mem_of_isClosed (hl : IsSwitchRayLimit a c b d)
    (hK : IsClosed K) (he : ∀ i, c i + (p - a i) ∈ K) (i : ℕ) : d i + (p - b i) ∈ K := by
  have hf : Continuous (fun u : ℂ × ℂ ↦ u.2 + (p - u.1)) :=
    continuous_snd.add (continuous_const.sub continuous_fst)
  refine closure_minimal ?_ hK (hl.closure_subset hf 0 (subset_closure (mem_range_self i)))
  rintro _ ⟨j, -, rfl⟩
  exact he j

/-- The evaluations on a strict tail of a switch ray share one strict orbit. -/
theorem IsSwitchRay.strictOrbit_eq_of_tail (h : IsSwitchRay n r p a c)
    {N : ℕ} (hN : ∀ i ≥ N, dist p (a i) < r) (i : ℕ) (hi : N ≤ i) :
    strictOrbit n r (c i + (p - a i)) = strictOrbit n r (c N + (p - a N)) := by
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    obtain ⟨k, hk⟩ := h.step i
    exact (strictOrbit_eq_of_mem (n := n) (p := c i + (p - a i))
      ⟨_, max_lt (hN i hi) (hN _ (Nat.le_succ_of_le hi)),
        CosetWalk.switch_eval_mem_orbit (h.center i) (h.center (i + 1))
          (le_max_left _ _) (le_max_right _ _) hk⟩).trans ih

/-- An injective switch ray evaluating in a minimal strict set eventually evaluates into
one infinite strict orbit dense in that set. -/
theorem IsSwitchRay.hasDenseStrictTail (h : IsSwitchRay n r p a c) (hK : IsMinimalStrictSet n r K)
    (he : ∀ i, c i + (p - a i) ∈ K) : HasDenseStrictTail n r K p a c := by
  obtain ⟨N, hN⟩ := h.exists_strict_tail
  let O := strictOrbit n r (c N + (p - a N))
  have heq := h.strictOrbit_eq_of_tail hN
  have hinf : O.Infinite := by
    intro hfin
    have hc : ({leftCenter, rightCenter} : Set ℂ).Finite := (finite_singleton _).insert _
    refine Ici_infinite N (Finite.of_injOn (f := fun i ↦ (a i, c i)) ?_ h.injective.injOn
      ((hc.prod hfin).image (fun u ↦ (u.1 + p - u.2, u.1))))
    intro i hi
    have hmem : c i + (p - a i) ∈ O := (heq i hi).subset (mem_strictOrbit_self _ _ _)
    exact ⟨(c i, c i + (p - a i)), ⟨h.center i, hmem⟩, Prod.ext (by dsimp; ring) rfl⟩
  exact ⟨O, hinf, hK.dense _ (he N) hinf, N, fun i hi ↦ ⟨hN i hi, heq i hi⟩⟩

/-- Every late-shift limit inherits a dense strict tail, even if the limit visits the
boundary before the start of the tail. -/
theorem IsSwitchRayLimit.hasDenseStrictTail (hl : IsSwitchRayLimit a c b d)
    (h : IsSwitchRay n r p a c) (hK : IsMinimalStrictSet n r K)
    (he : ∀ i, c i + (p - a i) ∈ K) : HasDenseStrictTail n r K p b d :=
  (hl.isSwitchRay h.order_ne_zero h).hasDenseStrictTail hK
    (hl.eval_mem_of_isClosed hK.compact.isClosed he)

private theorem eval_mem_two_sided
    (hl : ∀ j : ℤ, IsSwitchRayLimit a c (fun i ↦ (x (j + i)).1) (fun i ↦ (x (j + i)).2))
    (hK : IsClosed K) (he : ∀ i, c i + (p - a i) ∈ K) (j : ℤ) :
    (x j).2 + (p - (x j).1) ∈ K := by
  simpa only [Nat.cast_zero, add_zero] using (hl j).eval_mem_of_isClosed hK he 0

/-- All three arms of a limiting tripod eventually have dense strict orbits. The disjointness
of the positive arms concerns labelled states. -/
theorem HasSwitchTripod.exists_dense_arms (ht : HasSwitchTripod a c)
    (h : IsSwitchRay n r p a c) (hK : IsMinimalStrictSet n r K)
    (he : ∀ i, c i + (p - a i) ∈ K) :
    ∃ (x : ℤ → ℂ × ℂ) (e f : ℕ → ℂ),
      (∀ j : ℤ, IsSwitchRayLimit a c (fun i ↦ (x (j + i)).1) (fun i ↦ (x (j + i)).2)) ∧
      IsSwitchRayLimit a c e f ∧ x 0 = (e 0, f 0) ∧
      (∀ (t : ℤ) (k : ℕ), 0 < k → x t ≠ (e k, f k)) ∧
      HasDenseStrictTail n r K p (fun i ↦ (x i).1) (fun i ↦ (x i).2) ∧
      HasDenseStrictTail n r K p (fun i ↦ (x (-(i : ℤ))).1) (fun i ↦ (x (-(i : ℤ))).2) ∧
      HasDenseStrictTail n r K p e f := by
  obtain ⟨x, e, f, hx, hf, hroot, havoid⟩ := ht
  have hforward : IsSwitchRayLimit a c (fun i ↦ (x i).1) (fun i ↦ (x i).2) := by
    simpa only [zero_add] using hx 0
  have hback := IsSwitchRay.reverse_of_two_sided fun j ↦ (hx j).isSwitchRay h.order_ne_zero h
  exact ⟨x, e, f, hx, hf, hroot, havoid, hforward.hasDenseStrictTail h hK he,
    hback.hasDenseStrictTail hK (fun _ ↦ eval_mem_two_sided hx hK.compact.isClosed he _),
    hf.hasDenseStrictTail h hK he⟩

/-- Starting at a boundary contact, the orbit of a dense strict tail has a representative
on a disk boundary in the same minimal set. -/
theorem HasDenseStrictTail.exists_boundary_point (ht : HasDenseStrictTail n r K p a c)
    (h : IsSwitchRay n r p a c) (hb : c 0 + (p - a 0) ∈ diskBoundary r) :
    ∃ y ∈ K ∩ diskBoundary r, orbit n n r r y = orbit n n r r (c 0 + (p - a 0)) ∧
      (strictOrbit n r y).Infinite ∧ closure (strictOrbit n r y) = K ∧
      ∃ N : ℕ, ∀ i ≥ N, strictOrbit n r (c i + (p - a i)) = strictOrbit n r y := by
  obtain ⟨O, hinf, hcl, N, hN⟩ := ht
  have hmem := h.eval_mem_orbit N
  rw [orbit_eq_iUnion_strictOrbit h.order_ne_zero hb] at hmem
  obtain ⟨y, hy, hy'⟩ := mem_iUnion₂.mp hmem
  have heq := (strictOrbit_eq_of_mem hy').symm.trans (hN N le_rfl).2
  have hclosure := (congrArg closure heq).trans hcl
  exact ⟨y, ⟨hclosure.subset (subset_closure (mem_strictOrbit_self _ _ _)), hy.2⟩,
    orbit_eq_of_mem hy.1, heq.symm ▸ hinf, hclosure, N,
    fun i hi ↦ (hN i hi).2.trans heq.symm⟩

/-- The two strict orbits of a bridge evaluating in a minimal strict set are disjoint
and have that set as their common closure. -/
theorem IsSwitchBridge.hasDenseBridgeTails (hx : IsSwitchBridge n r p x)
    (htr : Transcendental ℚ r) (hK : IsMinimalStrictSet n r K)
    (he : ∀ j, (x j).2 + (p - (x j).1) ∈ K) : HasDenseBridgeTails n r K p x := by
  have hpos : IsSwitchRay n r p (fun i ↦ (x i).1) (fun i ↦ (x i).2) := by
    simpa only [zero_add] using hx.ray 0
  have hneg := IsSwitchRay.reverse_of_two_sided hx.ray
  have hb : (x 0).2 + (p - (x 0).1) ∈ diskBoundary r := by
    refine mem_diskBoundary_iff.mpr ⟨(x 0).2, ?_, ?_⟩
    · simpa only [Nat.cast_zero] using hpos.center 0
    · simpa only [mem_sphere, dist_eq_norm, add_sub_cancel_left] using hx.boundary
  obtain ⟨y, hy, hoy, hiy, hcy, A, hA⟩ :=
    (hneg.hasDenseStrictTail hK (fun _ ↦ he _)).exists_boundary_point hneg
      (by simpa only [Nat.cast_zero, neg_zero] using hb)
  obtain ⟨z, hz, hoz, hiz, hcz, B, hB⟩ :=
    (hpos.hasDenseStrictTail hK (fun _ ↦ he _)).exists_boundary_point hpos
      (by simpa only [Nat.cast_zero] using hb)
  simp only [Nat.cast_zero, neg_zero] at hoy hoz
  obtain ⟨D, hD⟩ := hx.exists_disjoint_strict_orbits htr
  let M := max (max A B) D
  refine ⟨y, hy, z, hz, hoy, hoz, hiy, hiz, ?_, hcy, hcz, M, fun i j hi hj ↦ ?_⟩
  · rw [← hA (M + 1) (by omega), ← hB (M + 1) (by omega)]
    exact (hD _ _ (by omega) (by omega)).2.2
  · constructor
    · simpa only [show -((-i).toNat : ℤ) = i by omega] using hA (-i).toNat (by omega)
    · simpa only [show (j.toNat : ℤ) = j by omega] using hB j.toNat (by omega)

/-- The contact itself is a strict split. -/
theorem HasDenseBridgeTails.hasStrictSplit (ht : HasDenseBridgeTails n r K p x) :
    HasStrictSplit n r ((x 0).2 + (p - (x 0).1)) := by
  obtain ⟨y, hy, z, hz, hoy, hoz, hiy, hiz, hd, -⟩ := ht
  exact ⟨y, ⟨hoy.subset (mem_orbit_self _ _ _ _ _), hy.2⟩,
    z, ⟨hoz.subset (mem_orbit_self _ _ _ _ _), hz.2⟩, hiy, hiz, hd⟩

/-- All sufficiently distant opposite evaluations belong to the same full orbit.
Their disjoint strict orbits are both infinite with closure exactly `K`. -/
theorem HasDenseBridgeTails.exists_disjoint_dense_orbits (ht : HasDenseBridgeTails n r K p x) :
    let E (i : ℤ) := (x i).2 + (p - (x i).1)
    ∃ M : ℕ, ∀ i j : ℤ, i < -(M : ℤ) → (M : ℤ) < j →
      E i ∈ K ∧ E j ∈ K ∧ orbit n n r r (E i) = orbit n n r r (E j) ∧
      (strictOrbit n r (E i)).Infinite ∧ (strictOrbit n r (E j)).Infinite ∧
      Disjoint (strictOrbit n r (E i)) (strictOrbit n r (E j)) ∧
      closure (strictOrbit n r (E i)) = K ∧ closure (strictOrbit n r (E j)) = K := by
  obtain ⟨y, -, z, -, hoy, hoz, hiy, hiz, hd, hcy, hcz, M, hM⟩ := ht
  refine ⟨M, fun i j hi hj ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hM i j hi hj
  have hy := h₁.subset (mem_strictOrbit_self _ _ _)
  have hz := h₂.subset (mem_strictOrbit_self _ _ _)
  refine ⟨hcy.subset (subset_closure hy), hcz.subset (subset_closure hz), ?_, ?_⟩
  · rw [orbit_eq_of_mem (strictOrbit_subset_orbit n r y hy),
      orbit_eq_of_mem (strictOrbit_subset_orbit n r z hz), hoy, hoz]
  · rw [h₁, h₂]
    exact ⟨hiy, hiz, hd, hcy, hcz⟩

/-- At a phase whose orbit misses both disk boundaries, any choice of tie-breaking order
gives a preferred ray evaluating entirely in the same minimal strict set. -/
theorem IsMinimalStrictSet.exists_preferred (hK : IsMinimalStrictSet n r K) (hp : p ∈ K)
    (hd : Disjoint (orbit n n r r p) (diskBoundary r)) (order : LinearOrder ℂ) :
    ∃ a c : ℕ → ℂ, IsPreferredSwitchRay n r p univ order a c ∧ a 0 = c 0 ∧
      ∀ i, c i + (p - a i) ∈ K := by
  have hn := hK.order_ne_zero
  obtain ⟨u, v, hzero, hinf, hv, hu, hstep, -⟩ :=
    exists_infinite_switch_walk_of_infinite_orbit hn (hK.infinite p hp)
  obtain ⟨a, c, hroot, h⟩ :=
    exists_preferred_switch_ray hn order hinf hv hu (fun _ ↦ mem_univ _) hstep
  have h₀ : a 0 = c 0 := by rw [(Prod.mk.inj hroot).1, (Prod.mk.inj hroot).2, hzero]
  refine ⟨a, c, h, h₀, fun i ↦ hK.invariant p hp ?_⟩
  rw [strictOrbit_eq_orbit_of_disjoint_diskBoundary hn hd]
  simpa only [h₀, add_sub_cancel] using h.toIsSwitchRay.eval_mem_orbit i

/-- At any boundary-free phase in a minimal strict set, one recurrent ray gives a tripod
and bridges facing every direction in the same limit set. -/
theorem IsMinimalStrictSet.exists_recurrent_switch_limits
    (hK : IsMinimalStrictSet n (criticalRadius n) K)
    (htr : Transcendental ℚ (criticalRadius n)) (hp : p ∈ K)
    (hd : Disjoint (orbit n n (criticalRadius n) (criticalRadius n) p)
      (diskBoundary (criticalRadius n))) :
    let r := criticalRadius n
    ∃ a c : ℕ → ℂ, IsSwitchRay n r p a c ∧ IsRecurrentSwitchRay a c ∧
      (∀ i, c i + (p - a i) ∈ K) ∧ HasSwitchTripod a c ∧
      ∀ v : ℂ, ∃ x : ℤ → ℂ × ℂ,
        (∀ j : ℤ, IsSwitchRayLimit a c (fun i ↦ (x (j + i)).1) (fun i ↦ (x (j + i)).2)) ∧
        IsSwitchBridge n r p x ∧ 0 ≤ (star (p - (x 0).1) * v).re ∧
          HasDenseBridgeTails n r K p x := by
  classical
  obtain ⟨b, d, h, -, he⟩ := hK.exists_preferred hp hd (linearOrderOfSTO WellOrderingRel)
  obtain ⟨a, c, ha, hl, hr⟩ := h.toIsSwitchRay.exists_recurrent hK.order_ne_zero
  have hmem := hl.eval_mem_of_isClosed hK.compact.isClosed he
  refine ⟨a, c, ha, hr, hmem, h.hasSwitchTripod_of_limit isSwitchRayRestriction_univ htr hl,
    fun v ↦ ?_⟩
  obtain ⟨x, hx, hb, hv⟩ := ha.exists_switch_bridge v
  exact ⟨x, hx, hb, hv, hb.hasDenseBridgeTails htr hK
    (eval_mem_two_sided hx hK.compact.isClosed hmem)⟩

/-- Uncountably many distinct full orbits in any minimal strict set are infinite, avoid
both disk boundaries, and have closure exactly the set. -/
theorem IsMinimalStrictSet.not_countable_boundary_free_orbits (hK : IsMinimalStrictSet n r K) :
    ¬ (orbit n n r r '' {z ∈ K | Disjoint (orbit n n r r z) (diskBoundary r) ∧
      (orbit n n r r z).Infinite ∧ closure (orbit n n r r z) = K}).Countable := by
  intro hc
  have hU := hc.sUnion fun O hO ↦ by
    obtain ⟨z, -, rfl⟩ := hO
    exact countable_physical_orbit hK.order_ne_zero r z
  obtain ⟨p, hp, hpU, hd⟩ := hK.exists_boundary_free hU
  have heq := strictOrbit_eq_orbit_of_disjoint_diskBoundary hK.order_ne_zero hd
  have hinf := hK.infinite p hp
  have hcl : closure (orbit n n r r p) = K := by
    rw [← heq]
    exact hK.dense p hp (heq.symm ▸ hinf)
  exact hpU (mem_sUnion.mpr ⟨_, ⟨p, ⟨hp, hd, hinf, hcl⟩, rfl⟩, mem_orbit_self _ _ _ _ _⟩)

/-- Transcendence alone gives a minimal strict set and one recurrent source for a tripod
and directional bridges. Apply `HasSwitchTripod.exists_dense_arms` to its tripod. -/
theorem exists_minimal_recurrent_switch_ray (htr : Transcendental ℚ (criticalRadius n)) :
    let r := criticalRadius n
    ∃ K : Set ℂ, IsMinimalStrictSet n r K ∧
      ∃ p ∈ K, ∃ a c : ℕ → ℂ, IsSwitchRay n r p a c ∧ IsRecurrentSwitchRay a c ∧
        (∀ i, c i + (p - a i) ∈ K) ∧ HasSwitchTripod a c ∧
        ∀ v : ℂ, ∃ x : ℤ → ℂ × ℂ,
          (∀ j : ℤ, IsSwitchRayLimit a c (fun i ↦ (x (j + i)).1) (fun i ↦ (x (j + i)).2)) ∧
          IsSwitchBridge n r p x ∧ 0 ≤ (star (p - (x 0).1) * v).re ∧
            HasDenseBridgeTails n r K p x := by
  have hn : (infiniteRadii n).Nonempty := by
    by_contra h
    exact htr (isAlgebraic_criticalRadius_of_not_nonempty h)
  obtain ⟨K, hK⟩ := exists_minimalStrictSet
    (mem_infiniteRadii.mp (criticalRadius_mem_infiniteRadii hn))
  obtain ⟨p, hp, -, hd⟩ := hK.exists_boundary_free countable_empty
  exact ⟨K, hK, p, hp, hK.exists_recurrent_switch_limits htr hp hd⟩

end TDCSG.CriticalRadius

end

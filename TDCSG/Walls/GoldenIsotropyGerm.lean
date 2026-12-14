/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.GoldenIsotropy
public import TDCSG.Continuation.GermTaylor

/-!
# Strict motions and single-valued germs on the earlier order-ten cores

Between two points already active at smaller radii, each closed frame is
realized with strict slack. Consequently the orders of the six exceptional
affine stabilizers give exactly the allowed Taylor degrees for strict path
independence. Outside these orbits every germ is path independent.
-/

@[expose] public section

open Metric TDCSG.CriticalRadius TDCSG.Continuation

namespace TDCSG.Supercritical.GoldenIsotropy

variable {r s t : ℝ} {p q : ℂ}

/-- Points active at some smaller radius at or above the order-ten overlap threshold. -/
def earlierCore (r : ℝ) : Set ℂ :=
  {p | ∃ t, overlapSuperRadius 10 10 ≤ t ∧ t < r ∧ p ∈ activeCore 10 10 t}

/-- The core grows with the overlap. -/
theorem core_mono (h : s ≤ t) : activeCore 10 10 s ⊆ activeCore 10 10 t := by
  rintro x ⟨y, hy, hx⟩
  exact ⟨y, ⟨closedBall_subset_closedBall h hy.1, closedBall_subset_closedBall h hy.2⟩, hx⟩

/-- Above the union threshold the earlier cores fill both open disks. -/
theorem earlierCore_eq_openUnion (hr : 2 < r) : earlierCore r = openUnion r := by
  have hu : overlapSuperRadius 10 10 ≤ 2 := by
    rw [overlapSuperRadius_ten]
    exact TenCover.radius_bounds.2.le.trans (by norm_num)
  ext p
  constructor
  · rintro ⟨t, -, ht, hp⟩
    exact (activeCore_subset_closedUnion _ _ _ hp).imp
      (fun h ↦ closedBall_subset_ball ht h) (fun h ↦ closedBall_subset_ball ht h)
  · intro hp
    obtain ⟨s, hs, hs', hp⟩ : ∃ s, 2 ≤ s ∧ s < r ∧ p ∈ closedUnion s := by
      rcases hp with hl | hr'
      · exact ⟨max 2 (dist p leftCenter), le_max_left .., max_lt hr (mem_ball.mp hl),
          .inl (mem_closedBall.mpr (le_max_right ..))⟩
      · exact ⟨max 2 (dist p rightCenter), le_max_left .., max_lt hr (mem_ball.mp hr'),
          .inr (mem_closedBall.mpr (le_max_right ..))⟩
    exact ⟨s, hu.trans hs, hs', by
      rwa [activeCore_eq_closedUnion (by decide) (by decide) hs]⟩

/-- From an earlier core the strictly realizable motions are the closed frames
whose endpoints also belong to earlier cores. -/
theorem motion_iff (hp : p ∈ earlierCore r) (u : ℂ) :
    (∃ a : Motion 10 r p q, a.slope = u) ↔
      q ∈ earlierCore r ∧ ReachableFrame 10 r p (u, q - u * p) := by
  obtain ⟨t, ht, ht', hp⟩ := hp
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨s, hs, hf⟩ := a.legal
    refine ⟨⟨max t s, ht.trans (le_max_left ..), max_lt ht' hs, ?_⟩, hf.mono hs.le⟩
    have h := (hf.mono (le_max_right t s)).eval_mem_orbit
    apply orbit_subset_activeCore (core_mono (le_max_left t s) hp)
    simpa using h
  · rintro ⟨⟨s, -, hs, hq⟩, hf⟩
    refine ⟨⟨u, max t s, max_lt ht' hs, ?_⟩, rfl⟩
    refine reachableFrame_ten_of_activeCore (ht.trans (le_max_left ..))
      (core_mono (le_max_left ..) hp) ?_ hf
    simpa using core_mono (le_max_right t s) hq

/-- The strict motion orbit is the closed orbit restricted to the earlier cores. -/
theorem motion_nonempty_iff (hp : p ∈ earlierCore r) :
    Nonempty (Motion 10 r p q) ↔ q ∈ earlierCore r ∧ q ∈ orbit 10 10 r r p := by
  constructor
  · rintro ⟨a⟩
    obtain ⟨hq, hf⟩ := (motion_iff hp _).mp ⟨a, rfl⟩
    exact ⟨hq, by simpa using hf.eval_mem_orbit⟩
  · rintro ⟨hq, h⟩
    rw [← image_reachableFrames_eq_orbit (by decide : 10 ≠ 0)] at h
    obtain ⟨⟨u, b⟩, hf, rfl⟩ := h
    change ReachableFrame 10 r p (u, b) at hf
    obtain ⟨a, -⟩ := (motion_iff hp u).mpr ⟨hq, by simpa using hf⟩
    exact ⟨a⟩

/-- The strict return slopes are exactly the roots of unity of the exceptional order. -/
theorem loop_iff (hp : p ∈ earlierCore r) (i : Fin 6) (hi : p ∈ orbit 10 10 r r (seed i))
    (u : ℂ) : (∃ a : Motion 10 r p p, a.slope = u) ↔ u ^ multiplicity i = 1 := by
  rw [motion_iff hp, and_iff_right hp]
  obtain ⟨_, ht, ht', -⟩ := hp
  exact (six_orbits (ht.trans ht'.le)).2.2.1 i p hi u

/-- At an exceptional point, every nonzero Taylor coefficient must have degree
divisible by the order of the stabilizer, and this condition is sufficient. -/
theorem pathIndependent_iff_dvd (hp : p ∈ earlierCore r) (i : Fin 6)
    (hi : p ∈ orbit 10 10 r r (seed i)) (g : HolGerm p) :
    PathIndependent 10 r g ↔ ∀ k, g.coeff k ≠ 0 → multiplicity i ∣ k := by
  rw [pathIndependent_iff (by decide)]
  constructor
  · intro h k hk
    have hu := Complex.isPrimitiveRoot_exp (multiplicity i) (by fin_cases i <;> decide)
    obtain ⟨a, ha⟩ := (loop_iff hp i hi _).mpr hu.pow_eq_one
    apply (hu.pow_eq_one_iff_dvd k).mp
    rw [← ha]
    exact (transport_eq_iff a g).mp (h a) k hk
  · intro h a
    apply (transport_eq_iff a g).mpr
    intro k hk
    obtain ⟨l, rfl⟩ := h k hk
    rw [pow_mul, (loop_iff hp i hi a.slope).mp ⟨a, rfl⟩, one_pow]

/-- Away from the six exceptional orbits all holomorphic germs are path independent. -/
theorem pathIndependent_of_regular (hp : p ∈ earlierCore r)
    (h : ∀ i, p ∉ orbit 10 10 r r (seed i)) (g : HolGerm p) : PathIndependent 10 r g := by
  rw [pathIndependent_iff (by decide)]
  intro a
  have hf := ((motion_iff hp _).mp ⟨a, rfl⟩).2
  obtain ⟨t, ht, ht', hp⟩ := hp
  have ha := ((six_orbits (ht.trans ht'.le)).2.2.2 p (core_mono ht'.le hp) h a.slope).mp hf
  exact (transport_eq_iff a g).mpr fun k _ ↦ by rw [ha, one_pow]

end TDCSG.Supercritical.GoldenIsotropy

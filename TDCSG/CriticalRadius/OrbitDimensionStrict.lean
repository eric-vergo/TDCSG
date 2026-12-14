/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.OrbitDimensionRay
public import TDCSG.CriticalRadius.OrbitDimensionLens
import Mathlib.Algebra.AlgebraicCard

/-!
# Strict orbits at mixed-order extrema

Strict moves preserve the mixed seed threshold at its own radius.
If the strict orbit of an interior seed of the infinite-orbit locus
is finite, at least three distinct cyclotomic centers are tied.
-/

@[expose] public section

open Complex MeasureTheory Metric Polynomial Set TDCSG.Supercritical
open TDCSG.CriticalRadius.ProjectionHeight TDCSG.CriticalRadius.FixedLens
open scoped Topology

namespace TDCSG.CriticalRadius.OrbitDimension

variable {m n : ℕ} {p q : ℂ} {r : ℝ}

/-- Strict motion at a common radius needs just one smaller common radius. -/
theorem mem_openOrbit_iff : q ∈ openOrbit m n r r p ↔ ∃ s < r, q ∈ orbit m n s s p := by
  constructor
  · rintro ⟨a, ha, b, hb, hz⟩
    exact ⟨max a b, max_lt ha hb, orbit_mono _ _ (le_max_left ..) (le_max_right ..) _ hz⟩
  · rintro ⟨a, ha, hz⟩
    exact ⟨a, ha, a, ha, hz⟩

private theorem frame_shrink {i : ℕ} {f : ℂ × ℂ} (h : Path m n (ball p r) i f) :
    ∃ s < r, Path m n (closedBall p s) i f := by
  induction h with
  | one => exact ⟨r - 1, sub_lt_self _ zero_lt_one, .one⟩
  | step _ ht ha ih =>
    obtain ⟨s, hs, hf⟩ := ih
    exact ⟨_, max_lt hs (mem_ball.mp ha), (hf.mono (closedBall_subset_closedBall
      (le_max_left ..))).step ht (mem_closedBall.mpr (le_max_right ..))⟩

theorem image_frames_eq_openOrbit (hN : m.lcm n ≠ 0) (p : ℂ) (r : ℝ) :
    (fun f : ℂ × ℂ ↦ f.1 * p + f.2) '' frames m n (ball p r) = openOrbit m n r r p := by
  apply Subset.antisymm
  · rintro _ ⟨f, ⟨i, hi⟩, rfl⟩
    obtain ⟨s, hs, hf⟩ := frame_shrink hi
    exact mem_openOrbit_iff.mpr ⟨s, hs, hf.eval_mem_orbit hN Subset.rfl⟩
  · intro z hz
    obtain ⟨s, hs, hz'⟩ := mem_openOrbit_iff.mp hz
    rw [← image_frames_eq_orbit hN] at hz'
    exact image_mono (frames_mono (closedBall_subset_ball hs)) hz'

private theorem frame_subset (h : ∀ f ∈ frames m n (ball p r),
    ∀ j c, Turn m n j c → (c - f.2) / f.1 ∈ closedBall q r → (c - f.2) / f.1 ∈ ball p r) :
    frames m n (closedBall q r) ⊆ frames m n (ball p r) := by
  rintro f ⟨i, hi⟩
  refine ⟨i, ?_⟩
  induction hi with
  | one => exact .one
  | step _ ht ha ih => exact ih.step ht (h _ ⟨_, ih⟩ _ _ ht ha)

/-- No algebraic test center ties at this seed. This covers every prefix of every
word, whether or not the prefix is active. -/
def Regular (r : ℝ) (p : ℂ) : Prop :=
  ∀ a, IsAlgebraic ℚ a → dist p a ≠ r

theorem Regular.frames_eq (hp : Regular r p) (hN : m.lcm n ≠ 0) :
    frames m n (ball p r) = frames m n (closedBall p r) := by
  refine Subset.antisymm (frames_mono ball_subset_closedBall) (frame_subset ?_)
  rintro ⟨u, b⟩ ⟨i, hi⟩ j c ht ha
  have he := hp _ (isAlgebraic_of_mem_cyclotomicField (hi.test_size hN ht).mem_field)
  exact mem_ball.mpr ((mem_closedBall.mp ha).lt_of_ne (by rwa [dist_comm]))

theorem Regular.orbit_eq (hp : Regular r p) (hN : m.lcm n ≠ 0) :
    openOrbit m n r r p = orbit m n r r p := by
  rw [← image_frames_eq_openOrbit hN, ← image_frames_eq_orbit hN, hp.frames_eq hN]

theorem Regular.disjoint (hp : Regular r p) (hN : m.lcm n ≠ 0) :
    Disjoint (orbit m n r r p) (diskBoundary r) := by
  rw [← image_frames_eq_orbit hN]
  apply disjoint_left.mpr
  rintro _ ⟨⟨u, b⟩, ⟨i, hi⟩, rfl⟩ hb
  obtain ⟨c, hc, he⟩ := mem_diskBoundary_iff.mp hb
  obtain ⟨j, ht⟩ : ∃ j, Turn m n j c := by
    rcases hc with rfl | rfl
    · exact ⟨m, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨n, .inr ⟨rfl, rfl⟩⟩
  apply hp _ (isAlgebraic_of_mem_cyclotomicField (hi.test_size hN ht).mem_field)
  rw [← dist_affine_eq_dist_pullback (norm_eq_one_of_pow_eq_one (hi.bounds hN).1 hN)]
  exact mem_sphere.mp he

private theorem finite_frames (hN : m.lcm n ≠ 0) (hp : (openOrbit m n r r p).Finite) :
    (frames m n (ball p r)).Finite := by
  let T := (nthRootsFinset (m.lcm n) (1 : ℂ) : Set ℂ) ×ˢ openOrbit m n r r p
  have ht : T.Finite := (Finset.finite_toSet _).prod hp
  refine (ht.image (fun z ↦ (z.1, z.2 - z.1 * p))).subset ?_
  rintro ⟨u, b⟩ ⟨i, hi⟩
  have hz : u * p + b ∈ openOrbit m n r r p := by
    rw [← image_frames_eq_openOrbit hN]
    exact ⟨_, ⟨i, hi⟩, rfl⟩
  exact ⟨(u, u * p + b), ⟨(mem_nthRootsFinset (Nat.pos_of_ne_zero hN) _).mpr
    (hi.bounds hN).1, hz⟩, by simp⟩

/-- A finite strict orbit confines nearby infinite seeds to a union of
closed disks through the given point, with centers in the rotation field. -/
theorem contact_of_finite (hN : m.lcm n ≠ 0) (hp : (openOrbit m n r r p).Finite) :
    ∃ ε > 0, ∀ q ∈ ball p ε, (orbit m n r r q).Infinite →
      ∃ a ∈ cyclotomicField (m.lcm n), dist p a = r ∧ dist q a ≤ r := by
  obtain ⟨ε, hε, hg⟩ := exists_radius_add_le_dist_of_finite (r := r) hp
  refine ⟨ε, hε, fun q hq hi ↦ ?_⟩
  by_contra hex
  apply hi
  rw [← image_frames_eq_orbit hN]
  apply ((finite_frames hN hp).subset (frame_subset ?_)).image
  rintro ⟨u, b⟩ ⟨i, ht⟩ j c hc ha
  have hy : u * p + b ∈ openOrbit m n r r p := by
    rw [← image_frames_eq_openOrbit hN]
    exact ⟨_, ⟨i, ht⟩, rfl⟩
  have hc' : c ∈ ({leftCenter, rightCenter} : Set ℂ) := by
    rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  let a := (c - b) / u
  have hqa : dist q a ≤ r := mem_closedBall'.mp ha
  rw [mem_ball']
  change dist p a < r
  rcases lt_trichotomy (dist p a) r with h | h | h
  · exact h
  · exact (hex ⟨_, (ht.test_size hN hc).mem_field, h, hqa⟩).elim
  · have he : dist (u * p + b) c = dist p a :=
      dist_affine_eq_dist_pullback (norm_eq_one_of_pow_eq_one (ht.bounds hN).1 hN)
    have hg' := hg _ hy c hc' (h.trans_eq he.symm)
    linarith [dist_triangle p q a, mem_ball'.mp hq]

/-- At an interior seed of the infinite locus, finiteness of the strict
orbit forces the seed into the common rotation field. -/
theorem mem_field_of_finite (hN : m.lcm n ≠ 0) (hp : (openOrbit m n r r p).Finite)
    (hi : ∀ᶠ q in 𝓝 p, (orbit m n r r q).Infinite) : p ∈ cyclotomicField (m.lcm n) := by
  obtain ⟨ε, hε, h⟩ := contact_of_finite hN hp
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp hi
  obtain ⟨a, ha, he, -⟩ := h p (mem_ball_self hε) hi.self_of_nhds
  have aux (b : ℂ) (hab : a ≠ b) :
      ∃ c ∈ cyclotomicField (m.lcm n), dist p c = r ∧ a ≠ c ∧ b ≠ c := by
    obtain ⟨v, hv, hv', ht⟩ := common_shift p a b hab (min ε δ) (lt_min hε hδ)
    have hnear : dist (p + v) p < min ε δ := by simpa [dist_eq_norm] using hv
    obtain ⟨c, hc, hec, hle⟩ := h (p + v) (mem_ball.mpr (lt_min_iff.mp hnear).1)
      (hd (lt_min_iff.mp hnear).2)
    refine ⟨c, hc, hec, ?_, ?_⟩
    · rintro rfl
      exact hv'.not_ge (hle.trans_eq he.symm)
    · rintro rfl
      rw [← hec] at hle
      linarith [ht p, (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hle,
        (sq_lt_sq₀ dist_nonneg dist_nonneg).mpr hv']
  obtain ⟨b, hb, heb, hab, -⟩ := aux (a + 1) (by simp)
  obtain ⟨c, hc, hec, hac, hbc⟩ := aux b hab
  exact center_mem_of_three_points (fun _ hx ↦ conj_mem_cyclotomicField hx)
    ha hb hc hab hac hbc (mem_sphere'.mpr he) (mem_sphere'.mpr heb) (mem_sphere'.mpr hec)

/-- The corresponding square belongs to the rotation field as well. -/
theorem sq_mem_of_finite (hN : m.lcm n ≠ 0) (hp : (openOrbit m n r r p).Finite)
    (hi : ∀ᶠ q in 𝓝 p, (orbit m n r r q).Infinite) : (r : ℂ) ^ 2 ∈ cyclotomicField (m.lcm n) := by
  obtain ⟨_, hε, h⟩ := contact_of_finite hN hp
  obtain ⟨a, ha, he, -⟩ := h p (mem_ball_self hε) hi.self_of_nhds
  have hd := (cyclotomicField (m.lcm n)).sub_mem (mem_field_of_finite hN hp hi) ha
  rw [← he, dist_eq_norm, ← mul_conj']
  exact mul_mem hd (conj_mem_cyclotomicField hd)

/-- The threshold is constant along the closure of its strict orbit. -/
theorem value_eq (h : Admissible m n) (hp : value m n p = r)
    (hq : q ∈ closure (openOrbit m n r r p)) : value m n q = r := by
  have he : EqOn (value m n) (fun _ ↦ r) (openOrbit m n r r p) := by
    intro z hz
    obtain ⟨s, hs, hz'⟩ := mem_openOrbit_iff.mp hz
    have ht (t : ℝ) (hst : s ≤ t) : value m n z ≤ t ↔ r ≤ t := by
      rw [← hp, ← infinite_iff h, ← infinite_iff h, orbit_eq_of_mem (orbit_mono m n hst hst p hz')]
    refine ((ht r hs.le).mpr le_rfl).antisymm (le_of_not_gt fun hlt ↦ ?_)
    exact (max_lt hs hlt).not_ge ((ht _ (le_max_left ..)).mp (le_max_right ..))
  exact he.closure (lipschitz_value h).continuous continuous_const hq

end TDCSG.CriticalRadius.OrbitDimension

end

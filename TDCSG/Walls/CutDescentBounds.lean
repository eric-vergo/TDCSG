/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.CutDescentEnclosure
public import TDCSG.CriticalRadius.OrbitRankGrowth
import TDCSG.CriticalRadius.Algebraicity

/-!
# Uniform finite orbits and exact fivefold cuts

The frames bounding a component that misses a central ball can be chosen
independently of the seed and of the radius above any fixed number exceeding
the critical radius. They bound every finite closed orbit, and also every
strict orbit up to and including its seed threshold.
-/

@[expose] public section

open Metric Set TDCSG.CriticalRadius TDCSG.Supercritical TDCSG.Five TDCSG.Five.Label

namespace TDCSG.Walls.FiniteCut

local notation "R" => criticalRadius 5
local notation "S" => necklaceRadius 5
local notation "T" => seedThreshold 5

variable {x : ℂ} {r t ε : ℝ}

private theorem radii_five : (infiniteRadii 5).Nonempty :=
  ⟨_, infinite_GG_of_infinite_orbit five_critical_coexistence.1⟩

private theorem room_for_strip {u : ℝ} (hu : u ≤ 11 / 5) (hu₀ : R < u) (hr : u ≤ r)
    (hs : r ≤ S) :
    r ≤ 3 ∧ ((r + u) / 2) ^ 2 < 6 := by
  have h : S < 8 / 3 := by
    rw [necklaceRadius_five]
    have ha : 20 / 9 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hb : Real.sqrt (4 - Real.sqrt 5) < 4 / 3 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    linarith
  exact ⟨by linarith, by nlinarith [one_le_criticalRadius radii_five]⟩

/-- At every positive margin above criticality, a single finite family of maps
covers all closed orbits that miss a given central ball. -/
theorem exists_avoidance_frames (ht : R < t) (hε : 0 < ε) :
    ∃ F : Set (ℂ → ℂ), F.Finite ∧ ∀ r : ℝ, t ≤ r → ∀ x : ℂ,
      (∀ y ∈ orbit 5 5 r r x, ε < ‖y‖) → orbit 5 5 r r x ⊆ (fun f ↦ f x) '' F := by
  have hR : R < 11 / 5 := by
    rw [criticalRadius_five]
    apply (Real.sqrt_lt' (by norm_num)).mpr
    nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  let u := min t (11 / 5)
  have hu : R < u := lt_min ht hR
  obtain ⟨ρ, hρ, hρε⟩ := exists_between (lt_min hε (sub_pos.mpr hu))
  obtain ⟨hρε, hρu⟩ := lt_min_iff.mp hρε
  obtain ⟨V, hf, hv⟩ := exists_frame_list hρ hρu
  let A (q : ℂ × Fin 5 × Label) (z : ℂ) :=
    q.1 + 2 * ((z + 1) / 2 - proj q.2.2) / dir q.2.1
  refine ⟨insert id (A '' V), (hf.image _).insert _, fun r hr x hx y hy ↦ ?_⟩
  rcases le_or_gt r S with hs | hs
  · obtain ⟨hr', hm⟩ := room_for_strip (min_le_right t _) hu ((min_le_left _ _).trans hr) hs
    rcases hv r ((min_le_left _ _).trans hr) hr' hm x
        (fun z hz ↦ hρε.trans (hx z hz)) hy with h | ⟨q, hq, rfl⟩
    · exact ⟨id, mem_insert .., h.symm⟩
    · exact ⟨A q, mem_insert_of_mem _ (mem_image_of_mem _ hq), rfl⟩
  by_cases hU : x ∈ closedUnion r
  · have hz : (0 : ℂ) ∈ closedUnion r := by
      left
      simpa [leftDisk, leftCenter] using
        (by linarith [two_lt_necklaceRadius_five] : 1 ≤ r)
    obtain ⟨p, hp, hd⟩ := Metric.mem_closure_iff.mp
      ((allDense_of_superRadius_lt five_admissible
        (superRadius_five_eq_necklaceRadius.trans_lt hs)).2 x hU hz) ε hε
    rw [dist_zero_left] at hd
    exact (hd.not_ge (hx p hp).le).elim
  obtain ⟨g, hg, rfl⟩ := hy
  exact ⟨id, mem_insert .., (apply_eq_of_notMem_diskUnion hg hU).symm⟩

private theorem size_of_frames {F : Set (ℂ → ℂ)} {U : Set ℂ} (hf : F.Finite)
    (h : U ⊆ (fun f ↦ f x) '' F) : U.Finite ∧ U.ncard ≤ F.ncard :=
  ⟨(hf.image _).subset h, (ncard_le_ncard h (hf.image _)).trans (ncard_image_le hf)⟩

/-- Above a fixed radius larger than critical, a component missing the indicated
ball has uniformly bounded size. -/
theorem exists_uniform_avoidance (ht : R < t) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ r : ℝ, t ≤ r → ∀ x : ℂ, (∀ y ∈ orbit 5 5 r r x, ε < ‖y‖) →
      (orbit 5 5 r r x).Finite ∧ (orbit 5 5 r r x).ncard ≤ N := by
  obtain ⟨F, hf, h⟩ := exists_avoidance_frames ht hε
  exact ⟨F.ncard, fun r hr x hx ↦ size_of_frames hf (h r hr x hx)⟩

/-- Every infinite fivefold orbit above criticality approaches zero at its own radius. -/
theorem zero_mem_closure_orbit_five (hr : R < r) (hx : (orbit 5 5 r r x).Infinite) :
    0 ∈ closure (orbit 5 5 r r x) := by
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨_, h⟩ := exists_uniform_avoidance hr (half_pos hε)
  by_contra! ha
  exact hx (h r le_rfl x fun y hy ↦
    (half_lt_self hε).trans_le (by simpa using ha y hy)).1

/-- The supremum over the two orientations of finite cuts equals the endpoint
price for every represented fivefold pair. -/
theorem exact_five : Exact 5 := by
  refine exact_five_iff.mpr fun x r s hrs hx ↦ ?_
  obtain ⟨t, ht, hs⟩ := exists_between hrs
  exact closure_mono (show orbit 5 5 t t x ⊆ strictOrbit 5 s x from fun _ hy ↦ ⟨t, hs, hy⟩)
    (zero_mem_closure_orbit_five
      ((criticalRadius_le (infinite_GG_of_infinite_orbit hx)).trans_lt ht)
      (hx.mono (orbit_mono 5 5 ht.le ht.le x)))

/-- A common finite family of maps covers every closed orbit below the seed threshold
and every strict orbit at or below it, uniformly over seeds and all radii at least `t`. -/
theorem exists_uniform_frames_five (ht : R < t) :
    ∃ F : Set (ℂ → ℂ), F.Finite ∧ ∀ r : ℝ, t ≤ r → ∀ x : ℂ,
      (r < T x → orbit 5 5 r r x ⊆ (fun f ↦ f x) '' F) ∧
      (r ≤ T x → strictOrbit 5 r x ⊆ (fun f ↦ f x) '' F) := by
  obtain ⟨u, hu, hut⟩ := exists_between ht
  obtain ⟨F, hf, h⟩ := exists_avoidance_frames hu (sub_pos.mpr hu)
  have bound (r : ℝ) (hr : u ≤ r) (x : ℂ) (hx : r < T x) :
      orbit 5 5 r r x ⊆ (fun f ↦ f x) '' F := by
    refine h r hr x fun y hy ↦ ?_
    by_contra! hρ
    have hi := infinite_orbit_add_dist five_critical_coexistence.1 y
    rw [dist_zero_left] at hi
    have he : R + ‖y‖ ≤ r := by linarith
    have hy' := hi.mono (orbit_mono 5 5 he he y)
    rw [orbit_eq_of_mem hy] at hy'
    exact hx.not_ge ((infinite_orbit_iff_seedThreshold_le radii_five).mp hy')
  refine ⟨F, hf, fun r hr x ↦ ⟨bound r (hut.le.trans hr) x, ?_⟩⟩
  rintro hx y ⟨s, hs, hy⟩
  have hs' := le_max_left s u
  exact bound _ (le_max_right s u) x ((max_lt hs (hut.trans_le hr)).trans_le hx)
    (orbit_mono 5 5 hs' hs' x hy)

/-- A uniform bound for closed and strict components over the entire half-line
`r ≥ t`, with equality in the seed threshold allowed on the strict side. -/
theorem exists_uniform_bound_five (ht : R < t) :
    ∃ N : ℕ, ∀ r : ℝ, t ≤ r → ∀ x : ℂ,
      (r < T x → (orbit 5 5 r r x).Finite ∧ (orbit 5 5 r r x).ncard ≤ N) ∧
      (r ≤ T x → (strictOrbit 5 r x).Finite ∧ (strictOrbit 5 r x).ncard ≤ N) := by
  obtain ⟨F, hf, h⟩ := exists_uniform_frames_five ht
  exact ⟨F.ncard, fun r hr x ↦ ⟨fun hx ↦ size_of_frames hf ((h r hr x).1 hx),
    fun hx ↦ size_of_frames hf ((h r hr x).2 hx)⟩⟩

/-- A single word-ball depth detects the seed threshold at every seed and every
radius above the chosen cutoff. -/
theorem exists_uniform_test_five (ht : R < t) :
    ∃ N : ℕ, ∀ r : ℝ, t ≤ r → ∀ x : ℂ, T x ≤ r ↔ N < (orbitWordBall 5 r N x).card := by
  obtain ⟨N, h⟩ := exists_uniform_bound_five ht
  refine ⟨N, fun r hr x ↦ ⟨fun hx ↦ lt_card_orbitWordBall_of_lt_encard (by decide) ?_, ?_⟩⟩
  · rw [((infinite_orbit_iff_seedThreshold_le radii_five).mpr hx).encard_eq]
    exact WithTop.coe_lt_top _
  · contrapose!
    intro hx
    obtain ⟨hf, hb⟩ := (h r hr x).1 hx
    rw [← ncard_coe_finset]
    exact (ncard_le_ncard (orbitWordBall_subset_orbit 5 r N x) hf).trans hb

/-- Above criticality the strict threshold test uses a strict inequality. -/
theorem infinite_strictOrbit_five_iff (hr : R < r) :
    (strictOrbit 5 r x).Infinite ↔ T x < r := by
  obtain ⟨_, h⟩ := exists_uniform_bound_five hr
  exact ⟨fun hi ↦ lt_of_not_ge fun hx ↦ hi ((h r le_rfl x).2 hx).1,
    fun hx ↦ (infinite_orbit_seedThreshold radii_five x).mono fun _ hy ↦ ⟨_, hx, hy⟩⟩

/-- An algebraic fivefold seed has algebraic threshold. -/
theorem isAlgebraic_seedThreshold_five (hx : IsAlgebraic ℚ x) : IsAlgebraic ℚ (T x) := by
  rcases ((isLeast_seedThreshold radii_five).2 (mem_range_self x)).eq_or_lt with he | ht
  · rw [← he]
    exact isAlgebraic_criticalRadius_five
  exact isAlgebraic_seedThreshold_of_finite_strictOrbit radii_five hx
    (not_infinite.mp (mt (infinite_strictOrbit_five_iff ht).mp (lt_irrefl _)))

/-- Every local maximum of the fivefold seed threshold has algebraic value. -/
theorem isAlgebraic_seedThreshold_five_of_isLocalMax (hx : IsLocalMax T x) :
    IsAlgebraic ℚ (T x) := by
  rcases ((isLeast_seedThreshold radii_five).2 (mem_range_self x)).eq_or_lt with he | ht
  · rw [← he]
    exact isAlgebraic_criticalRadius_five
  exact isAlgebraic_seedThreshold_of_isLocalMax_of_finite_strictOrbit radii_five hx
    (not_infinite.mp (mt (infinite_strictOrbit_five_iff ht).mp (lt_irrefl _)))

end TDCSG.Walls.FiniteCut

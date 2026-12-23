/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

open Metric Set TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.OrbitMeter TDCSG.Walls.OrbitRow TDCSG.Walls.StarModel TDCSG.Walls.StarMeter
open TDCSG.Walls.ChartMargin TDCSG.Continuation TDCSG.Continuation.ReturnGermLimit

namespace TDCSG.ChartMarginReview

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

variable {b N r s ε : ℝ} {x y : ℂ}

/-- At a fixed offset, inclusion in the reverse direction holds even globally. -/
theorem reversed (hsr : s ≤ r) (x : ℂ) : row s x ⊆ row r x := by
  rintro _ ⟨l, hl, rfl, hm⟩
  exact ⟨l, hl, rfl, (show T _ ≤ s from hm).trans hsr⟩

/-- The finite error can be nonzero in both coordinates, even with all five crops. -/
theorem ambiguity (hN : 1 ≤ N) :
    let δ := 1 / (1000 * N ^ 2)
    ∃ x : ℂ, T x ≤ 4 + δ ∧ ‖x‖ = δ ∧ ∀ i : Fin 5,
      sample x i (4 + δ) ∩ closedBall 0 N = sample 0 i 4 ∩ closedBall 0 N ∧
      dist (endpoint x i 0) (endpoint 0 i 0) = δ := by
  let δ := 1 / (1000 * N ^ 2)
  have hn := zero_lt_one.trans_le hN
  have hd : 0 < δ := by unfold δ; positivity
  have he : ‖(δ : ℂ)‖ = δ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  obtain ⟨hx, h⟩ := five_crops hN δ he.le (4 + δ) ⟨le_rfl, by change 4 + δ ≤ 4 + 2 * δ; linarith⟩
  refine ⟨δ, hx, he, fun i ↦ ⟨h i, ?_⟩⟩
  rw [dist_eq_norm, show endpoint δ i 0 - endpoint 0 i 0 = dir i * δ by unfold endpoint; ring,
    norm_mul, norm_dir, one_mul, he]

/-- No uniform positive clearance works all the way down to the first radius,
even for offsets one unit apart and equal strictly supercritical radii. -/
theorem vanishing_margin (hb : R < b) {κ : ℝ} (hk : 0 < κ) :
    ∃ r ∈ Ioc R b, ¬∃ z, T z < r - κ ∧ r + κ < T (z - 1) := by
  obtain ⟨r, hr, h⟩ := exists_between (lt_min hb (lt_add_of_pos_right R hk))
  refine ⟨r, ⟨hr, (lt_min_iff.mp h).1.le⟩, ?_⟩
  rintro ⟨z, hz, -⟩
  have hl : R ≤ T z := (isLeast_seedThreshold five_radii).2 (mem_range_self z)
  linarith [(lt_min_iff.mp h).2]

/-- Conditional obstruction to extending uniform observation estimates to
arbitrarily small positive slack above the critical radius. -/
theorem empty_crop (hb : R < b) (hi : interior (closedSublevel R) = ∅) (N : ℝ) :
    ∃ x : ℂ, ∃ r ∈ Ioc R b, row r x ∩ closedBall 0 N = ∅ := by
  let U (l : Label) := (fun x ↦ 2 * proj l - x) ⁻¹' (closedSublevel R)ᶜ
  have ho (l : Label) : IsOpen (U l) :=
    (isClosed_closedSublevel R).isOpen_compl.preimage (continuous_const.sub continuous_id)
  have hd (l : Label) : Dense (U l) :=
    (interior_eq_empty_iff_dense_compl.mp hi).preimage (isOpenMap_sub_left _)
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  let F := {l : Label | weight l = 0 ∧ ‖proj l‖ ≤ b + 2 + ‖x‖ ∧ ‖internal l‖ ≤ N}
  have hf : F.Finite := finite_window ..
  let A := insert b ((fun l ↦ T (2 * proj l - x)) '' F)
  have hA : A.Finite := (hf.image _).insert _
  obtain ⟨s, hs, hmin⟩ := hA.isCompact.exists_isLeast ⟨b, mem_insert ..⟩
  have hRs : R < s := by
    rcases hs with rfl | ⟨l, -, rfl⟩
    · exact hb
    · exact lt_of_not_ge (mem_iInter.mp hx l)
  obtain ⟨r, hr, hrs⟩ := exists_between hRs
  have hrb := hrs.le.trans (hmin (show b ∈ A from mem_insert ..))
  refine ⟨x, r, ⟨hr, hrb⟩, eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro _ ⟨⟨l, hl, rfl, ht⟩, hu⟩
  have hn : ‖2 * proj l‖ ≤ r + 1 + ‖x‖ := by
    simpa using (norm_add_le (2 * proj l - x) x).trans
      (add_le_add_left (norm_le_add_one ht) ‖x‖)
  rw [norm_mul, Complex.norm_two] at hn
  have hlF : l ∈ F := ⟨hl, by linarith [norm_nonneg (proj l)], by simpa using hu⟩
  exact hrs.not_ge ((hmin (mem_insert_of_mem _ (mem_image_of_mem _ hlF))).trans ht)

/-- The first-radius window has interior precisely when a single internal
radius guarantees occupancy for all offsets arbitrarily close to criticality. -/
theorem occupied_iff (hb : R < b) :
    (∃ N : ℝ, ∀ r ∈ Ioc R b, ∀ x z : ℂ, (row r x ∩ closedBall z N).Nonempty) ↔
      (interior (closedSublevel R)).Nonempty := by
  constructor
  · rintro ⟨N, h⟩
    by_contra hn
    obtain ⟨x, r, hr, he⟩ := empty_crop hb (not_nonempty_iff_eq_empty.mp hn) N
    exact (h r hr x 0).ne_empty he
  rintro ⟨p, hp⟩
  obtain ⟨δ, hd, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  obtain ⟨A, hA, hround⟩ := rounding
  let N := max 1 (A / δ + 1)
  have hN : 1 ≤ N := le_max_left ..
  have hε : A / N < δ := by
    rw [div_lt_iff₀ (zero_lt_one.trans_le hN), mul_comm]
    exact (div_lt_iff₀ hd).mp ((lt_add_one _).trans_le (le_max_right ..))
  refine ⟨N, fun r hr x z ↦ ?_⟩
  obtain ⟨l, hl, hx, hz⟩ := hround N hN (p + x) z
  have ht : T (2 * proj l - x) ≤ R := by
    apply hsub
    rw [mem_ball, dist_comm, dist_eq_norm, show p - (2 * proj l - x) = p + x - 2 * proj l by abel]
    exact hx.trans_lt hε
  exact ⟨_, ⟨l, hl, rfl, ht.trans hr.1.le⟩,
    by rwa [mem_closedBall, dist_comm, dist_eq_norm]⟩

/-- The conditional empty crop is realized by an actual chart of a strict seed. -/
theorem empty_chart (hb : R < b) (hi : interior (closedSublevel R) = ∅) (N : ℝ) :
    ∃ r ∈ Ioc R b, ∃ y z : ℂ, T y < r ∧ sample y 0 r ∩ closedBall z N = ∅ := by
  obtain ⟨x, r, hr, he⟩ := empty_crop hb hi N
  obtain ⟨l, -, ht, hrow⟩ := exists_sample hr.1 x
  refine ⟨r, hr, _, -internal l, ht, eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro p ⟨hp, hz⟩
  apply eq_empty_iff_forall_notMem.mp he (p + internal l)
  rw [hrow]
  exact ⟨⟨p, hp, rfl⟩, by simpa [mem_closedBall, dist_eq_norm] using hz⟩

/-- Without a noise bound a single source site can have two exact nearby shifts. -/
theorem two_shifts :
    ∃ x u : ℂ, (0 : ℂ) ∈ row 6 x ∧ ∃ l k : Label, l ≠ k ∧ weight l = 0 ∧ weight k = 0 ∧
      dist (internal l) u ≤ 1 ∧ dist (internal k) u ≤ 1 ∧
      0 ∈ (fun t ↦ t + internal l) '' row 6 x ∧ 0 ∈ (fun t ↦ t + internal k) '' row 6 x := by
  let a := basis 0 - basis 1
  have ha : weight a = 0 := by simp [a]
  have hn : a ≠ 0 := by
    intro h
    have he := congrFun h 0
    norm_num [a, basis_apply] at he
  have hp : ‖proj a‖ ≤ 2 := by
    rw [map_sub, proj_basis, proj_basis]
    apply (norm_sub_le ..).trans
    rw [norm_dir, norm_dir]
    norm_num
  have hi : ‖internal a‖ ≤ 2 := by
    rw [internal_sub, internal_basis, internal_basis]
    apply (norm_sub_le ..).trans
    rw [norm_pow, norm_pow, norm_dir, norm_dir]
    norm_num
  have ht : T (proj a) ≤ 6 := by
    have h₀ : T 0 ≤ 4 := zero_mem_closedSublevel critical_lt_four.le
    have h := (lipschitzWith_seedThreshold five_radii).dist_le_mul (proj a) 0
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff, dist_zero_right] at h
    linarith [h.1]
  have hz : internal 0 = 0 := (internal_eq_zero_iff_proj_eq_zero _).mpr (map_zero _)
  have h₀ : (0 : ℂ) ∈ row 6 (proj a) :=
    ⟨0, map_zero _, hz.symm, by simpa [closedSublevel] using ht⟩
  have h₁ : internal a ∈ row 6 (proj a) :=
    (internal_mem_row_iff ha).mpr (by simpa [closedSublevel, two_mul] using ht)
  let u := -internal a / 2
  have hu : ‖u‖ ≤ 1 := by rw [norm_div, norm_neg, Complex.norm_two]; linarith
  refine ⟨_, u, h₀, 0, -a, by simpa using hn, map_zero _,
    by rw [map_neg, ha, neg_zero], by rwa [hz, dist_zero_left], ?_, ⟨0, h₀, by simp [hz]⟩,
    ⟨internal a, h₁, by simp [internal_neg]⟩⟩
  rwa [dist_eq_norm, internal_neg, show -internal a - u = u by unfold u; ring]

/-- The proposed registration is shared across crops. Even for disjoint
crops the corrected label cannot change with the crop. -/
theorem noisy_alignment_iff (hs : R < s) (hr : s ≤ r) (hx : T x ≤ r) (hy : T y ≤ s)
    (i : Fin 5) (u : ℂ) (hε : 2 * (r + s + 2) * ε < Real.sqrt 5) :
    (∀ M : ℝ, ∃ N ≥ M, ∃ z : ℂ, ∀ p ∈ sample x i r ∩ closedBall z N,
      ∃ q ∈ sample y 0 s, dist p (q + u) ≤ ε) ↔
      r = s ∧ ∃ l : Label, weight l = 0 ∧ endpoint x i l = y ∧ dist (internal l) u ≤ ε := by
  constructor
  · intro h
    let A := {p ∈ sample x i r | ∃ q ∈ sample y 0 s, dist p (q + u) ≤ ε}
    have hsub : A ⊆ row r (-endpoint x i 0) := by
      rw [← sample_eq_row (hs.trans_le hr) hx]
      exact fun _ hp ↦ hp.1
    have hn : A.Nonempty := by
      obtain ⟨C, -, ho⟩ := occupied s hs
      obtain ⟨N, hN, z, hz⟩ := h C
      have he := ho N hN r hr (-endpoint x i 0) z
      rw [← sample_eq_row (hs.trans_le hr) hx] at he
      obtain ⟨p, hp⟩ := he
      exact ⟨p, hp.1, hz p hp⟩
    have hm : ∀ p ∈ A, ∃ q ∈ row s (-endpoint y 0 0), dist p (q + u) ≤ ε := by
      rw [← sample_eq_row hs hy]
      exact fun _ hp ↦ hp.2
    obtain ⟨l, ⟨hl, hu, hshift⟩, -⟩ := unique_shift hε hsub hn hm
    rw [← sample_eq_row hs hy] at hshift
    have hh : ∀ M : ℝ, ∃ N ≥ M, ∃ z : ℂ,
        sample x i r ∩ closedBall z N ⊆ (fun t ↦ t + internal l) '' sample y 0 s := by
      intro M
      obtain ⟨N, hN, z, hz⟩ := h M
      exact ⟨N, hN, z, fun p hp ↦ hshift ⟨hp.1, hz p hp⟩⟩
    obtain ⟨he, k, hk, hy', he'⟩ := (alignment_iff hs hr hx hy i (internal l)).mp hh
    exact ⟨he, k, hk, hy', by rwa [he']⟩
  · rintro ⟨he, l, hl, hy', hu⟩ M
    obtain ⟨N, hN, z, hz⟩ := (alignment_iff hs hr hx hy i (internal l)).mpr
      ⟨he, l, hl, hy', rfl⟩ M
    refine ⟨N, hN, z, fun p hp ↦ ?_⟩
    obtain ⟨q, hq, rfl⟩ := hz hp
    exact ⟨q, hq, by rwa [dist_add_left]⟩

/-- The same observation certifies a strict motion of the stated slope.
The observation radius and the motion radius are independent. -/
theorem motion_iff (hr : R < r) (hx : T x ≤ r) (hy : T y ≤ r)
    (hxs : T x < s) (hys : T y < s) (i : Fin 5) (h₀ : 0 ≤ ε)
    (hε : 4 * (r + 1) * ε < Real.sqrt 5) :
    (∃ a : Motion 5 s x y, a.slope = dir i) ↔
      ∃ u : ℂ, ∀ M : ℝ, ∃ N ≥ M, ∃ z : ℂ, ∀ p ∈ sample x i r ∩ closedBall z N,
        ∃ q ∈ sample y 0 r, dist p (q + u) ≤ ε := by
  have h : 2 * (r + r + 2) * ε < Real.sqrt 5 := by linarith
  simp_rw [five_motion_iff hxs hys, noisy_alignment_iff hr le_rfl hx hy i _ h]
  constructor
  · rintro ⟨l, hl, he⟩
    exact ⟨internal l, trivial, l, hl, he, by simpa using h₀⟩
  · rintro ⟨_, -, l, hl, he, -⟩
    exact ⟨l, hl, he⟩

/-- If the registration is allowed to change, all finite crops can match
exactly for every index even when there is no motion of any slope. -/
theorem varying_shift (hr : R < r) :
    ∃ x y : ℂ, T x < r ∧ T y < r ∧ ∀ i : Fin 5,
      (∀ z : ℂ, ∀ N : ℝ, ∃ u : ℂ, sample x i r ∩ closedBall z N =
        ((fun t ↦ t + u) '' sample y 0 r) ∩ closedBall z N) ∧
      ¬∃ a : Motion 5 r x y, a.slope = dir i := by
  obtain ⟨x, hx, hrep⟩ := exists_repetitive hr
  let f (p : Fin 5 × Label) := endpoint x p.1 p.2
  obtain ⟨y, hy, hn⟩ := ((countable_range f).dense_compl ℝ).inter_open_nonempty
    {y | T y < r} (isOpen_lt continuous_threshold continuous_const) ⟨x, hx⟩
  change T y < r at hy
  refine ⟨x, y, hx, hy, fun i ↦ ⟨?_, ?_⟩⟩
  · intro z N
    obtain ⟨_, -, h⟩ := relativelyDense_occurrences hr hx.le hy.le (hrep i) 0 z N
    obtain ⟨t, ht, -⟩ := h 0
    refine ⟨-t, ?_⟩
    ext p
    constructor
    · rintro ⟨hp, hz⟩
      rw [mem_closedBall, dist_eq_norm] at hz
      exact ⟨⟨p + t, (ht p hz).mp hp, by simp⟩, by rwa [mem_closedBall, dist_eq_norm]⟩
    · rintro ⟨⟨q, hq, rfl⟩, hz⟩
      refine ⟨(ht _ (by rwa [mem_closedBall, dist_eq_norm] at hz)).mpr ?_, hz⟩
      simpa using hq
  · rw [five_motion_iff hx hy i]
    rintro ⟨l, -, he⟩
    exact hn ⟨(i, l), he⟩

/-- A shared set of reported coordinates, each with its own error in the
two explanations. The crop condition is imposed on the true source sites. -/
theorem reported_points (a : ℝ) (ha : R < a) :
    ∃ C ≥ (1 : ℝ), ∀ N : ℝ, C ≤ N → ∀ r s : ℝ, s ∈ Icc a 4 → r ∈ Icc s 4 →
      ∀ x y : ℂ, T x ≤ r → T y ≤ s → ∀ (i : Fin 5) (u z : ℂ) (D : Set ℂ),
      (∀ p ∈ sample x i r ∩ closedBall z N, ∃ w ∈ D, dist p w ≤ 1 / 32) →
      (∀ w ∈ D, ∃ q ∈ sample y 0 s, dist (q + u) w ≤ 1 / 32) →
      ∃ l : Label, weight l = 0 ∧ dist (internal l) u ≤ 1 / 16 ∧
        r - s + dist (endpoint x i l) y ≤ C / N := by
  obtain ⟨C, hc, h⟩ := noisy_chart_bound a 4 ha
  refine ⟨C, hc, fun N hN r s hs hr x y hx hy i u z D hp hq ↦ ?_⟩
  have hε : 2 * (r + s + 2) * (1 / 16) < Real.sqrt 5 := by
    have h' : 2 * (4 + 4 + 2) * (1 / 16) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith [hr.2, hs.2]
  have hm : ∀ p ∈ sample x i r ∩ closedBall z N, ∃ q ∈ sample y 0 s,
      dist p (q + u) ≤ 1 / 16 := by
    intro p h'
    obtain ⟨w, hw, hw'⟩ := hp p h'
    obtain ⟨q, hq, hq'⟩ := hq w hw
    exact ⟨q, hq, (dist_triangle_right _ _ w).trans (by linarith)⟩
  obtain ⟨l, hl, hd, -, he⟩ := h N hN r s hs hr x y hx hy i u z _ hε hm
  exact ⟨l, hl, hd, he⟩

end TDCSG.ChartMarginReview

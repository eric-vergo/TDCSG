/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TDCSG.CriticalRadius.MinimalLargeOrbits

/-!
# Moving disk descriptions of minimal strict sets

At a transcendental radius, a minimal strict set with interior admits a finite disk
description in which all radii vary together. At nearby smaller radii it describes
exactly the large orbits in the set. These orbits become uniformly dense as the radius
increases to its original value.
-/

@[expose] public section

open Complex Filter Metric Set
open scoped Topology

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r : ℝ} {K : Set ℂ}

/-- In any minimal strict set, every sufficiently large orbit contained in the set has an
`ε`-dense word ball of uniformly bounded length at every sufficiently close radius from below. -/
theorem IsMinimalStrictSet.exists_uniform_orbitWordBall_dense (hK : IsMinimalStrictSet n r K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ j M : ℕ, ∃ t < r, ∀ s ∈ Icc t r, ∀ x : ℂ, orbit n n s s x ⊆ K →
      ↑M < (orbit n n s s x).encard → ∀ y ∈ K, ∃ z ∈ orbitWordBall n s j x, dist y z < ε := by
  let V (p : K) := ball (p : ℂ) (ε / 2)
  have hV : K ⊆ ⋃ p, V p :=
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (half_pos hε)⟩
  obtain ⟨F, hF⟩ := hK.compact.elim_finite_subcover V (fun _ ↦ isOpen_ball) hV
  choose j M t ht hit using fun p : K ↦ hK.exists_uniform_orbitWordBall_hit
    (U := V p) isOpen_ball ⟨p, p.2, mem_ball_self (half_pos hε)⟩
  obtain ⟨a, ha, -⟩ := hK.exists_infinite
  obtain ⟨b, hb, -⟩ := mem_iUnion₂.1 (hF ha)
  obtain ⟨q, -, hmax⟩ := F.exists_max_image t ⟨b, hb⟩
  refine ⟨F.sup j, F.sup M, t q, ht q, fun s hs x hx hcard y hy ↦ ?_⟩
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 (hF hy)
  have hpM : ↑(M p) < (orbit n n s s x).encard :=
    (ENat.natCast_le_natCast.2 (Finset.le_sup hp)).trans_lt hcard
  obtain ⟨z, hz, hzp⟩ := hit p s ⟨(hmax p hp).trans hs.1, hs.2⟩ x hx hpM
  refine ⟨z, orbitWordBall_mono n s x (Finset.le_sup hp) hz, ?_⟩
  exact (dist_triangle_right y z (p : ℂ)).trans_lt
    ((add_lt_add (mem_ball.1 hyp) (mem_ball.1 hzp)).trans_eq (add_halves ε))

private theorem exists_smaller_open_disk_inter {A : Finset ℂ}
    (hne : (interior (⋂ a ∈ A, closedBall a r)).Nonempty) :
    ∃ v < r, (⋂ a ∈ A, ball a v).Nonempty := by
  obtain ⟨p, hp⟩ := hne
  have hnear : ∀ᶠ v in 𝓝 r, ∀ a ∈ A, dist p a < v := by
    refine A.finite_toSet.eventually_all.2 fun a ha ↦ eventually_gt_nhds ?_
    have hsub : (⋂ b ∈ A, closedBall b r) ⊆ closedBall a r :=
      fun _ hx ↦ mem_iInter₂.1 hx a ha
    have h := interior_mono hsub hp
    rwa [interior_closedBall', mem_ball] at h
  have hlt : ∀ᶠ v in 𝓝[<] r, v < r := self_mem_nhdsWithin
  obtain ⟨v, hv, hdist⟩ := (hlt.and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨v, hv, p, mem_iInter₂.2 fun a ha ↦ mem_ball.2 (hdist a ha)⟩

private theorem IsMinimalStrictSet.exists_moving_disk_threshold (hK : IsMinimalStrictSet n r K)
    (hInt : (interior K).Nonempty) (hr : ¬ IsAlgebraic ℚ r) :
    ∃ T : Finset (Finset ℂ), (∀ B ∈ T, ∀ a ∈ B, IsAlgebraic ℚ a) ∧
      let D (s : ℝ) := ⋃ B ∈ T, ⋂ a ∈ B, closedBall a s
      (∃ M : ℕ, ∃ t < r, ∀ s ∈ Icc t r, D s = {x ∈ K | ↑M < (orbit n n s s x).encard} ∧
        (D s).Nonempty ∧ IsCompact (D s) ∧ ∀ x ∈ D s, orbit n n s s x ⊆ D s) ∧
      ∀ L : ℕ, ∃ t < r, ∀ s ∈ Icc t r, ∀ x ∈ D s, ↑L < (orbit n n s s x).encard := by
  obtain ⟨A, hA, hne, hsub, -⟩ := hK.exists_eq_orbitWordHits_disk_inter hInt hr
  let V (s : ℝ) := ⋂ a ∈ A, closedBall a s
  have hmono : Monotone V := by
    intro s t hst x hx
    exact mem_iInter₂.2 fun a ha ↦ closedBall_subset_closedBall hst (mem_iInter₂.1 hx a ha)
  have hVK : V r ⊆ K := hsub.trans interior_subset
  have hcomp : IsCompact (V r) :=
    hK.compact.of_isClosed_subset (isClosed_biInter fun _ _ ↦ isClosed_closedBall) hVK
  have hinf : ∀ x ∈ V r, (strictOrbit n r x).Infinite :=
    fun _ hx ↦ hK.infinite_strictOrbit_of_mem_interior hr (hsub hx)
  obtain ⟨v, hv, hU⟩ := exists_smaller_open_disk_inter hne
  let U := ⋂ a ∈ A, ball a v
  have hUV : U ⊆ V v := fun _ hx ↦
    mem_iInter₂.2 fun a ha ↦ ball_subset_closedBall (mem_iInter₂.1 hx a ha)
  have hsat : ∀ x ∈ K, orbit n n r r x ⊆ K := fun _ ↦ hK.orbit_subset hInt hr
  obtain ⟨j, M, t, ht, he⟩ := hK.exists_orbitWordHits_eq_large hsat hcomp hVK hinf
    (isOpen_biInter_finset fun _ _ ↦ isOpen_ball) hU (hUV.trans (hmono hv.le))
  obtain ⟨T, hT, hform⟩ := exists_finite_disk_formula_orbitWordHits_uniform_radius
    (j := j) hK.order_ne_zero A hA
  refine ⟨T, hT, ⟨M, max v t, max_lt hv ht, fun s hs ↦ ?_⟩, fun L ↦ ?_⟩
  · obtain ⟨hvs, hts⟩ := max_le_iff.1 hs.1
    have huv := hUV.trans (hmono hvs)
    have heq := he s ⟨hts, hs.2⟩ (V s) huv (hmono hs.2)
    simp only [← hform s]
    refine ⟨heq, ?_, ?_, fun _ hx ↦ orbit_subset_orbitWordHits_of_eq_large hsat hs.2 heq hx⟩
    · obtain ⟨p, hp⟩ := hU
      exact ⟨p, p, orbitWordBall_mono n s p (Nat.zero_le j) (Finset.mem_singleton_self p), huv hp⟩
    · exact hK.compact.of_isClosed_subset
        (isClosed_orbitWordHits (isClosed_biInter fun _ _ ↦ isClosed_closedBall))
        (heq.subset.trans fun _ hx ↦ hx.1)
  · obtain ⟨u, hu, hb⟩ := exists_uniform_lt_encard_orbit_of_mem_orbitWordHits hcomp hinf L
    refine ⟨u, hu, fun s hs ↦ ?_⟩
    simp only [← hform s]
    exact hb s hs.1 j (V s) (hmono hs.2)

/-- One finite family of algebraic centers describes the large orbits in a minimal strict
set with interior at all sufficiently close radii from below. -/
theorem IsMinimalStrictSet.exists_moving_disk_formula (hK : IsMinimalStrictSet n r K)
    (hInt : (interior K).Nonempty) (hr : ¬ IsAlgebraic ℚ r) :
    ∃ T : Finset (Finset ℂ), (∀ B ∈ T, ∀ a ∈ B, IsAlgebraic ℚ a) ∧
      ∃ M : ℕ, ∃ t < r, ∀ s ∈ Icc t r,
        (⋃ B ∈ T, ⋂ a ∈ B, closedBall a s) = {x ∈ K | ↑M < (orbit n n s s x).encard} := by
  obtain ⟨T, hT, ⟨M, t, ht, hD⟩, -⟩ := hK.exists_moving_disk_threshold hInt hr
  exact ⟨T, hT, M, t, ht, fun s hs ↦ (hD s hs).1⟩

/-- The moving disks recover the entire minimal strict set at the given radius. The nearby
sets are compact and invariant under full moves. Their minimum orbit sizes tend to infinity,
their orbits become uniformly dense, and the sets converge in Hausdorff distance. -/
theorem IsMinimalStrictSet.exists_moving_disk_family (hK : IsMinimalStrictSet n r K)
    (hInt : (interior K).Nonempty) (hr : ¬ IsAlgebraic ℚ r) :
    ∃ T : Finset (Finset ℂ), (∀ B ∈ T, ∀ a ∈ B, IsAlgebraic ℚ a) ∧
      let D (s : ℝ) := ⋃ B ∈ T, ⋂ a ∈ B, closedBall a s
      D r = K ∧ Monotone D ∧
      (∃ M : ℕ, ∃ t < r, ∀ s ∈ Icc t r, D s = {x ∈ K | ↑M < (orbit n n s s x).encard} ∧
        (D s).Nonempty ∧ IsCompact (D s) ∧ ∀ x ∈ D s, orbit n n s s x ⊆ D s) ∧
      (∀ L : ℕ, ∃ t < r, ∀ s ∈ Icc t r, ∀ x ∈ D s, ↑L < (orbit n n s s x).encard) ∧
      (∀ ε > (0 : ℝ), ∃ j : ℕ, ∃ t < r, ∀ s ∈ Icc t r, ∀ x ∈ D s, ∀ y ∈ K,
        ∃ z ∈ orbitWordBall n s j x, dist y z < ε) ∧
      Tendsto (fun s ↦ hausdorffDist (D s) K) (𝓝[<] r) (𝓝 0) := by
  obtain ⟨T, hT, ⟨M, t, ht, hD⟩, hg⟩ := hK.exists_moving_disk_threshold hInt hr
  let D (s : ℝ) := ⋃ B ∈ T, ⋂ a ∈ B, closedBall a s
  have hroot : D r = K := by
    refine (hD r ⟨ht.le, le_rfl⟩).1.trans (Subset.antisymm (fun _ hx ↦ hx.1) ?_)
    intro x hx
    exact ⟨hx, by rw [(hK.infinite x hx).encard_eq]; exact ENat.natCast_lt_top _⟩
  have hmono : Monotone D := by
    intro s u hsu x hx
    obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨B, hB, mem_iInter₂.2 fun a ha ↦
      closedBall_subset_closedBall hsu (mem_iInter₂.1 hxB a ha)⟩
  have hdense (ε : ℝ) (hε : 0 < ε) :
      ∃ j : ℕ, ∃ u < r, ∀ s ∈ Icc u r, ∀ x ∈ D s, ∀ y ∈ K,
        ∃ z ∈ orbitWordBall n s j x, dist y z < ε := by
    obtain ⟨j, L, u, hu, hit⟩ := hK.exists_uniform_orbitWordBall_dense hε
    obtain ⟨v, hv, hL⟩ := hg L
    refine ⟨j, max t (max u v), max_lt ht (max_lt hu hv), fun s hs x hx ↦ ?_⟩
    obtain ⟨hts, huv⟩ := max_le_iff.1 hs.1
    obtain ⟨hus, hvs⟩ := max_le_iff.1 huv
    have hsat := (hD s ⟨hts, hs.2⟩).2.2.2 x hx
    exact hit s ⟨hus, hs.2⟩ x (hsat.trans ((hmono hs.2).trans hroot.subset))
      (hL s ⟨hvs, hs.2⟩ x hx)
  refine ⟨T, hT, hroot, hmono, ⟨M, t, ht, hD⟩, hg, hdense, Metric.tendsto_nhds.2 ?_⟩
  intro ε hε
  obtain ⟨j, u, hu, hit⟩ := hdense (ε / 2) (half_pos hε)
  have hnear : ∀ᶠ s in 𝓝[<] r, max t u < s :=
    (eventually_gt_nhds (max_lt ht hu)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hnear, self_mem_nhdsWithin] with s hs hsr
  obtain ⟨hts, hus⟩ := max_le_iff.1 hs.le
  have hle : s ≤ r := le_of_lt hsr
  obtain ⟨-, ⟨x, hx⟩, -, hsat⟩ := hD s ⟨hts, hle⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg]
  refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_) (half_lt_self hε)
  · exact fun y hy ↦ ⟨y, hroot.subset (hmono hle hy), by simpa using (half_pos hε).le⟩
  · intro y hy
    obtain ⟨z, hz, hdist⟩ := hit s ⟨hus, hle⟩ x hx y hy
    exact ⟨z, hsat x hx (orbitWordBall_subset_orbit n s j x hz), hdist.le⟩

end TDCSG.CriticalRadius

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.UniformAccess
public import TDCSG.Walls.UniformSeparation
public import TDCSG.Walls.FiniteErrors
import TDCSG.DiskUnion
import TDCSG.Walls.FoldSyndrome
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Finite stabilizer tests at the fivefold threshold and above

* `EventuallySync.tendsto_dist_zero` says that the distance between two families of
  seeds tends to zero if every fixed group element eventually fixes both or neither.
* `finite_stabilizer_tests` says that for every positive tolerance a finite list of
  fixed-point tests determines each point of the closed union to that tolerance.
* `finite_stabilizer_tests_iff` shows that the threshold for finite tests is sharp.
* `wordBall_diameter` gives a uniform bound on the diameter of any point code
  satisfying the Knill–Laflamme equations for a sufficiently large word ball.
* `wordBall_diameter_iff` shows that the same threshold is necessary even for two sites.
-/

@[expose] public section

open Set Metric Filter Topology

namespace TDCSG.Supercritical

variable {I : Type*} {r : ℝ} {x y : I → ℂ} {U : Ultrafilter I}

/-- If the first family avoids every constant along the ultrafilter, so does
each of its translates, including the one with a strict interior limit. -/
private theorem EventuallySync.dist_of_varying (h : EventuallySync U r x y)
    (hr : necklaceRadius 5 ≤ r)
    (hx : ∀ᶠ i in (U : Filter I), x i ∈ closedUnion r)
    (hy : ∀ᶠ i in (U : Filter I), y i ∈ closedUnion r)
    (hv : ¬ ∃ p, ∀ᶠ i in (U : Filter I), x i = p) :
    Tendsto (fun i ↦ dist (x i) (y i)) (U : Filter I) (𝓝 0) := by
  obtain ⟨g, z, hz, hn, ht⟩ := uniform_access_five hr U x hx
  have hm : ∀ᶠ i in (U : Filter I), g.val (y i) ∈ closedUnion r :=
    hy.mono fun _ hi ↦ apply_mem_diskUnion g.property hi
  obtain ⟨w, hw, hw'⟩ := closedUnion_ultralimit U _ hm
  have hne : ∀ᶠ i in (U : Filter I), g.val (x i) ≠ z := by
    refine (U.em fun i ↦ g.val (x i) = z).resolve_left ?_
    exact fun he ↦ hv ⟨g.val.symm z, he.mono fun _ hi ↦ g.val.eq_symm_apply.mpr hi⟩
  have he := (h.apply g).limit_eq hr hz hn hw ht hw' hne hm
  simpa only [he, dist_self] using (ht.dist hw').congr' (h.dist_eq g)

/-- For arbitrary filters, agreement on each individual test eventually forces
the distance to tend to zero. -/
theorem EventuallySync.tendsto_dist_zero {L : Filter I} (h : EventuallySync L r x y)
    (hr : necklaceRadius 5 ≤ r) (hx : ∀ᶠ i in L, x i ∈ closedUnion r)
    (hy : ∀ᶠ i in L, y i ∈ closedUnion r) :
    Tendsto (fun i ↦ dist (x i) (y i)) L (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro U hu
  have hs : EventuallySync U r x y := fun g ↦ (h g).filter_mono hu
  have hx' := hx.filter_mono hu
  have hy' := hy.filter_mono hu
  by_cases h₁ : ∃ p, ∀ᶠ i in (U : Filter I), x i = p
  · by_cases h₂ : ∃ q, ∀ᶠ i in (U : Filter I), y i = q
    · obtain ⟨p, hp⟩ := h₁
      obtain ⟨q, hq⟩ := h₂
      have he : p = q := by
        obtain ⟨i, hi, hj, rfl, rfl⟩ := (hx'.and (hy'.and (hp.and hq))).exists
        refine Five.stabilizer_injective hr hi hj fun g ↦ ?_
        obtain ⟨j, hj, hxj, hyj⟩ := ((hs g).and (hp.and hq)).exists
        rwa [hxj, hyj] at hj
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hp, hq] with i hi hj
      simp [hi, hj, he]
    have hs' : EventuallySync U r y x := fun g ↦ (hs g).mono fun _ hi ↦ hi.symm
    simpa only [dist_comm] using hs'.dist_of_varying hr hy' hx' h₂
  exact hs.dist_of_varying hr hx' hy' h₁

/-- A common finite set of tests works simultaneously for all pairs of seeds. -/
theorem finite_stabilizer_tests (hr : necklaceRadius 5 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset (GG 5 5 r r), ∀ x ∈ closedUnion r, ∀ y ∈ closedUnion r,
      (∀ g ∈ F, g.val x = x ↔ g.val y = y) → dist x y < ε := by
  classical
  by_contra! hn
  choose x hx y hy hs hd using hn
  have h : EventuallySync atTop r x y :=
    fun g ↦ (eventually_finset_mem_atTop g).mono fun F hg ↦ hs F g hg
  have ht := h.tendsto_dist_zero hr (Eventually.of_forall hx) (Eventually.of_forall hy)
  obtain ⟨F, hF⟩ := (ht.eventually_lt_const hε).exists
  exact hF.not_ge (hd F)

private theorem threshold_of_two_sites (hr : 0 < r)
    (h : ∀ (p : ℂ) (P : Fin 2 → ℂ), (∀ i, P i ∈ closedUnion r) →
      (∀ (g h : GG 5 5 r r) (i j : Fin 2),
        g.val (P i) = h.val (P j) ↔ i = j ∧ g.val p = h.val p) → P 0 = P 1) :
    necklaceRadius 5 ≤ r := by
  by_contra! hlt
  obtain ⟨p, P, hm, hs⟩ := Five.exists_common_syndrome hr hlt 2
  have he := h p P (fun i ↦ .inl (ball_subset_closedBall (hm i))) hs
  exact zero_ne_one ((hs 1 1 0 1).mp he).1

/-- Below the threshold even agreement on every test allows two distinct sites. -/
theorem finite_stabilizer_tests_iff (hr : 0 < r) :
    (∀ ε > (0 : ℝ), ∃ F : Finset (GG 5 5 r r), ∀ x ∈ closedUnion r, ∀ y ∈ closedUnion r,
      (∀ g ∈ F, g.val x = x ↔ g.val y = y) → dist x y < ε) ↔ necklaceRadius 5 ≤ r := by
  refine ⟨fun h ↦ threshold_of_two_sites hr ?_, fun h _ ↦ finite_stabilizer_tests h⟩
  intro p P hm hs
  by_contra hne
  obtain ⟨F, hF⟩ := h _ (dist_pos.mpr hne)
  refine lt_irrefl _ (hF _ (hm 0) _ (hm 1) ?_)
  intro g _
  exact (hs g 1 0 0).trans ((and_congr_left' (iff_of_true rfl rfl)).trans
    (hs g 1 1 1).symm)

open FiniteErrors

/-- A common error budget bounds the diameter of all point codes in the closed
union, regardless of the size of their alphabets. -/
theorem wordBall_diameter (hr : necklaceRadius 5 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℕ, ∀ C ≥ B, ∀ {ι : Type*} (P : ι → ℂ), (∀ i, P i ∈ closedUnion r) →
      KL (wordBall 5 r C) P → Metric.diam (range P) < ε := by
  obtain ⟨F, hF⟩ := finite_stabilizer_tests hr (half_pos hε)
  obtain ⟨B, hB⟩ := exists_subset_wordBall F
  refine ⟨B, fun C hC ι P hm hkl ↦ lt_of_le_of_lt
    (diam_le_of_forall_dist_le (half_pos hε).le ?_) (half_lt_self hε)⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact (hF _ (hm i) _ (hm j) fun g hg ↦ hkl.same_fixing (one_mem_wordBall ..)
    (wordBall_mono 5 r hC (hB hg)) i j).le

/-- Even for two sites, uniform collapse of code diameters occurs exactly at
and above the necklace radius. -/
theorem wordBall_diameter_iff (hr : 0 < r) :
    (∀ ε > (0 : ℝ), ∃ B : ℕ, ∀ P : Fin 2 → ℂ, (∀ i, P i ∈ closedUnion r) →
      KL (wordBall 5 r B) P → Metric.diam (range P) < ε) ↔ necklaceRadius 5 ≤ r := by
  constructor
  · intro h
    apply threshold_of_two_sites hr
    intro p P hm hs
    by_contra hne
    obtain ⟨B, hB⟩ := h _ (dist_pos.mpr hne)
    have hkl : KL (wordBall 5 r B) P :=
      kl_of_common_syndrome (p := p) fun g _ f _ ↦ hs g f
    exact (hB P hm hkl).not_ge (dist_le_diam_of_mem (finite_range P).isBounded
      (mem_range_self 0) (mem_range_self 1))
  intro h ε hε
  obtain ⟨B, hB⟩ := wordBall_diameter h hε
  exact ⟨B, hB B le_rfl⟩

end TDCSG.Supercritical

end

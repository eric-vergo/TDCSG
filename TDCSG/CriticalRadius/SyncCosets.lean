/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.LocalEscape
public import TDCSG.CriticalRadius.UniformSync
import TDCSG.CriticalRadius.SyncGenerators
import TDCSG.ForMathlib.BoundedSteps

/-!
# Bounded index changes on a patch force algebraicity

At a transcendental critical radius, every coset of a subgroup with a proper
integer height has arbitrarily large gaps, with a uniform bound on the wait for
a gap of a given length. Two such gaps trap the component accessible by bounded
changes of index. Three sufficiently small displacements on a recurrent patch
would force that finite component to contain infinitely many offsets.
-/

public section

open Metric Set

namespace TDCSG.CriticalRadius

variable {n : ℕ} {p : ℂ} {a c : ℕ → ℂ} {H : AddSubgroup ℂ} {U : Set (ℂ × ℂ)}
  {v w d : ℂ} {α β ε : ℝ} {M N : ℕ}

private theorem IsSwitchRay.exists_coset_gap (h : IsSwitchRay n (criticalRadius n) p a c)
    (hn : n ≠ 0) (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) (f : H →+ ℤ)
    (hproper : ∀ (C : ℤ) (R : ℝ), {z : H | |f z| ≤ C ∧ ‖(z : ℂ)‖ ≤ R}.Finite) (B : ℕ) :
    ∃ m : ℕ, ∀ (T : ℕ) (x : ℂ), ∃ j ∈ Icc T (T + m), ∀ k ≤ B, a (j + k) - x ∉ H := by
  obtain ⟨m, hm⟩ := exists_window_escaping_family_cosets_of_bounded_gap hn htr B Unit
  refine ⟨m, fun T x ↦ ?_⟩
  by_contra! hbad
  have hgap (i : ℕ) (hi : i ≤ m) : ∃ k ≤ B, a (T + (i + k)) - x ∈ H := by
    simpa only [Nat.add_assoc] using hbad (T + i) (mem_Icc.mpr ⟨Nat.le_add_right _ _,
      Nat.add_le_add_left hi T⟩)
  obtain ⟨_, _, hz, hnot⟩ := hm h T (fun j ↦ a j - x ∈ H) hgap (fun _ ↦ H) (fun _ ↦ x)
    (fun _ ↦ f) (fun _ ↦ hproper)
  exact hnot () hz

/-- At a transcendental critical radius, any sufficiently late index is trapped
in a finite set of late indices under bounded jumps within its coset. -/
theorem IsSwitchRay.exists_finite_coset_component (h : IsSwitchRay n (criticalRadius n) p a c)
    (hn : n ≠ 0) (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) (f : H →+ ℤ)
    (hproper : ∀ (C : ℤ) (R : ℝ), {z : H | |f z| ≤ C ∧ ‖(z : ℂ)‖ ≤ R}.Finite) (B T : ℕ) :
    ∃ L, ∀ i ≥ L, ∃ J : Set ℕ, J.Finite ∧ i ∈ J ∧
      ∀ j ∈ J, T ≤ j ∧ ∀ k, k ≤ j + B → j ≤ k + B → a k - a j ∈ H → k ∈ J := by
  obtain ⟨m, hm⟩ := h.exists_coset_gap hn htr f hproper B
  refine ⟨T + m, fun i hi ↦ ?_⟩
  obtain ⟨l, ⟨hl, hl'⟩, hleft⟩ := hm T (a i)
  obtain ⟨u, ⟨hu, _⟩, hright⟩ := hm (i + 1) (a i)
  let J := {j ∈ Ico l u | a j - a i ∈ H}
  refine ⟨J, (finite_Ico l u).subset (sep_subset _ _),
    ⟨⟨hl'.trans hi, hu⟩, by simp⟩, ?_⟩
  rintro j ⟨⟨hlj, hju⟩, hj⟩
  refine ⟨hl.trans hlj, fun k hkj hjk hstep ↦ ?_⟩
  have hk : a k - a i ∈ H := by
    simpa only [sub_add_sub_cancel] using H.add_mem hstep hj
  refine ⟨⟨?_, ?_⟩, hk⟩
  · by_contra! hkl
    exact hleft (j - l) (by omega) (by rwa [Nat.add_sub_of_le hlj])
  · by_contra! huk
    exact hright (k - u) (by omega) (by rwa [Nat.add_sub_of_le huk])

/-- Three small displacements with the third of infinite order modulo the first two
cannot all act through bounded changes of index at a transcendental critical radius. -/
theorem IsSwitchRay.isAlgebraic_of_bounded_patch_steps
    (h : IsSwitchRay n (criticalRadius n) p a c) (hn : n ≠ 0)
    (f : H →+ ℤ) (hproper : ∀ (C : ℤ) (R : ℝ), {z : H | |f z| ≤ C ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hv : v ∈ H) (hw : w ∈ H) (hd : d ∈ H) (hcoord : d = α • v + β • w)
    (horder : ∀ k : ℕ, 0 < k → ∀ i j : ℤ, k • d ≠ i • v + j • w)
    (hpatch : ∀ L, ∃ i ≥ L, ∀ z : ℂ, ‖z‖ ≤ ‖v‖ + ‖w‖ + ‖d‖ → (p - a i - z, c i) ∈ U)
    (hstep : ∀ u ∈ ({v, w, d} : Set ℂ), ∀ z ∈ ({u, -u} : Set ℂ), ∃ B T : ℕ,
      ∀ t ≥ T, (p - a t, c t) ∈ U →
        ∃ s, s ≤ t + B ∧ t ≤ s + B ∧ c s = c t ∧ a s - a t = z) :
    IsAlgebraic ℚ (criticalRadius n) := by
  classical
  by_contra htr
  let D := ⋃ u ∈ ({v, w, d} : Set ℂ), ({u, -u} : Set ℂ)
  have hD : D.Finite := by
    exact (((finite_singleton d).insert w).insert v).biUnion fun u _ ↦
      (finite_singleton (-u)).insert u
  have hDH : D ⊆ H := by
    intro z hz
    obtain ⟨u, hu, hu'⟩ := mem_iUnion₂.mp hz
    have hmem : u ∈ H := insert_subset hv (pair_subset_iff.mpr ⟨hw, hd⟩) hu
    exact pair_subset_iff.mpr ⟨hmem, H.neg_mem hmem⟩ hu'
  have hall (z : ℂ) (hz : z ∈ D) : ∃ B T : ℕ, ∀ t ≥ T, (p - a t, c t) ∈ U →
      ∃ s, s ≤ t + B ∧ t ≤ s + B ∧ c s = c t ∧ a s - a t = z := by
    obtain ⟨u, hu, hu'⟩ := mem_iUnion₂.mp hz
    exact hstep u hu z hu'
  choose! B T hmove using hall
  obtain ⟨b, hb⟩ := (hD.image B).bddAbove
  obtain ⟨t, ht⟩ := (hD.image T).bddAbove
  obtain ⟨L, hL⟩ := h.exists_finite_coset_component hn htr f hproper b t
  obtain ⟨i, hi, hU⟩ := hpatch L
  obtain ⟨J, hfin, hiJ, hJ⟩ := hL i hi
  let P := (fun j ↦ a j - a i) '' {j ∈ J | c j = c i}
  have hzero : 0 ∈ P := ⟨i, ⟨hiJ, rfl⟩, sub_self _⟩
  have hclosed (z : ℂ) (hz : z ∈ D) (x : ℂ) (hx : ‖x‖ ≤ ‖v‖ + ‖w‖ + ‖d‖)
      (hmem : x ∈ P) : x + z ∈ P := by
    obtain ⟨j, ⟨hj, hc⟩, rfl⟩ := hmem
    have hU' : (p - a j, c j) ∈ U := by
      simpa only [hc, sub_sub_sub_cancel_right] using hU _ hx
    obtain ⟨hj', hclose⟩ := hJ j hj
    obtain ⟨k, hkj, hjk, hck, he⟩ := hmove z hz j ((ht (mem_image_of_mem _ hz)).trans hj') hU'
    have hB := hb (mem_image_of_mem _ hz)
    exact ⟨k, ⟨hclose k (by omega) (by omega) (he.symm ▸ hDH hz), hck.trans hc⟩, by
      linear_combination he⟩
  have hinf := infinite_of_bounded_steps hcoord horder hzero (by
    intro u hu x hx hxu
    refine ⟨hclosed u (mem_iUnion₂.mpr ⟨u, hu, by simp⟩) x hx, fun hmem ↦ ?_⟩
    simpa only [add_neg_cancel_right] using
      hclosed (-u) (mem_iUnion₂.mpr ⟨u, hu, by simp⟩) _ hxu hmem)
  exact hinf ((hfin.sep (fun j ↦ c j = c i)).image _ |>.subset (sep_subset P _))

/-- On a recurrent patch it suffices to realize all small same-label
displacements with an eventual lag bound depending on the displacement. -/
theorem IsSwitchRay.isAlgebraic_of_bounded_patch_lag
    (h : IsSwitchRay n (criticalRadius n) p a c) (hn : n ≠ 0)
    (hr : IsRecurrentSwitchRay a c) (hε : 0 < ε)
    (hU : IsOpen U) (hne : ∃ t, (p - a t, c t) ∈ U)
    (hlag : ∀ ⦃i j⦄, c i = c j → dist (a i) (a j) < ε → ∃ B T : ℕ,
      ∀ t ≥ T, (p - a t, c t) ∈ U →
        ∃ s, s ≤ t + B ∧ t ≤ s + B ∧ c s = c t ∧ a s - a t = a j - a i) :
    IsAlgebraic ℚ (criticalRadius n) := by
  obtain ⟨t, ht⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU _ ht
  have hη : 0 < min ε (δ / 2) := lt_min hε (half_pos hδ)
  obtain ⟨v, w, d, α, β, hcoord, horder, hsmall, hreal, H, f, hp, hv, hw, hd⟩ :=
    h.exists_small_sync_generators hn hη
  obtain ⟨hsmallε, hsmallδ⟩ := lt_min_iff.mp hsmall
  refine h.isAlgebraic_of_bounded_patch_steps hn f hp hv hw hd hcoord horder (U := U) ?_ ?_
  · obtain ⟨_, hgap⟩ := hr.bounded_gap_state (p := p) isOpen_ball
      (subset_closure (mem_range_self t)) (mem_ball_self (half_pos hδ))
    intro L
    obtain ⟨k, _, hk⟩ := hgap L
    refine ⟨L + k, Nat.le_add_right L k, fun z hz ↦ hball ?_⟩
    apply mem_ball.mpr
    apply lt_of_le_of_lt (dist_triangle _ (p - a (L + k), c (L + k)) _)
    have he : dist (p - a (L + k) - z, c (L + k)) (p - a (L + k), c (L + k)) = ‖z‖ := by
      rw [Prod.dist_eq]
      simp
    rw [he]
    linarith only [hz, hsmallδ, mem_ball.mp hk]
  · intro u hu z hz
    obtain ⟨i, j, hc, hij⟩ := hreal u hu
    have hnorm : ‖u‖ < ε := by
      simp only [mem_insert_iff, mem_singleton_iff] at hu
      rcases hu with he | he | he <;> rw [he] <;>
        linarith only [hsmallε, norm_nonneg v, norm_nonneg w, norm_nonneg d]
    have hdist : dist (a i) (a j) < ε := by rwa [dist_eq_norm', hij]
    rcases hz with rfl | rfl
    · rw [← hij]
      exact hlag hc hdist
    · rw [← hij, neg_sub]
      exact hlag hc.symm (by rwa [dist_comm])

/-- Uniform synchronization on a recurrent critical ray with a nonempty open
patch preserved by the matching blocks forces algebraicity. -/
theorem IsSwitchRay.isAlgebraic_of_uniform_sync_patch
    (h : IsSwitchRay n (criticalRadius n) p a c) (hn : n ≠ 0)
    (hr : IsRecurrentSwitchRay a c) (hε : 0 < ε)
    (hs : UniformRaySyncAt a c ε M N) (hpatch : IsRaySyncPatch p a c ε M N U)
    (hU : IsOpen U) (hne : ∃ t, (p - a t, c t) ∈ U) :
    IsAlgebraic ℚ (criticalRadius n) := by
  exact h.isAlgebraic_of_bounded_patch_lag hn hr hε hU hne fun _ _ hc hd ↦
    h.exists_bounded_sync_lag hn hr hs hpatch hU hne hc hd

end TDCSG.CriticalRadius

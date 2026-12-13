/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.DiskSigns
import Mathlib.Data.Set.Finite.Powerset

/-!
# Stability of finite disk patterns

For a finite set of algebraic centers, the patterns of passes and failures of the closed
disk tests of a common radius are locally constant at every transcendental radius.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace TDCSG.CriticalRadius

private theorem eventually_preserves_strict_disk_signs {A : Set ℂ} {r : ℝ} {p : ℂ}
    (hf : A.Finite) :
    ∀ᶠ z : ℂ × ℝ in 𝓝 (p, r), ∀ a ∈ A,
      (dist p a < r → dist z.1 a < z.2) ∧ (r < dist p a → z.2 < dist z.1 a) := by
  refine hf.eventually_all.2 fun a _ ↦ ?_
  have hd : ContinuousAt (fun z : ℂ × ℝ ↦ dist z.1 a) (p, r) :=
    (continuous_fst.dist continuous_const).continuousAt
  have hs : ContinuousAt (fun z : ℂ × ℝ ↦ z.2) (p, r) := continuous_snd.continuousAt
  refine Eventually.and ?_ ?_
  · by_cases h : dist p a < r
    · exact (hd.eventually_lt hs h).mono fun _ hz _ ↦ hz
    · exact Eventually.of_forall fun _ hp ↦ (h hp).elim
  · by_cases h : r < dist p a
    · exact (hs.eventually_lt hd h).mono fun _ hz _ ↦ hz
    · exact Eventually.of_forall fun _ hp ↦ (h hp).elim

/-- A pattern realized near a point and a transcendental radius can be realized by strict
comparisons at that radius in any neighborhood of the point. -/
theorem eventually_exists_strict_disk_pattern {A : Set ℂ} {r : ℝ} {p : ℂ}
    (hr : ¬ IsAlgebraic ℚ r) (hf : A.Finite) (ha : ∀ a ∈ A, IsAlgebraic ℚ a)
    {U : Set ℂ} (hU : U ∈ 𝓝 p) :
    ∀ᶠ z : ℂ × ℝ in 𝓝 (p, r), ∃ x ∈ U, ∀ a ∈ A,
      (dist z.1 a ≤ z.2 → dist x a < r) ∧ (z.2 < dist z.1 a → r < dist x a) := by
  filter_upwards [eventually_preserves_strict_disk_signs (p := p) (r := r) hf] with z hz
  let P : Set ℂ := {a ∈ A | dist z.1 a ≤ z.2}
  let N : Set ℂ := {a ∈ A | z.2 < dist z.1 a}
  have hP : P ⊆ A := fun _ hp ↦ hp.1
  have hN : N ⊆ A := fun _ hn ↦ hn.1
  have hd : Disjoint P N := disjoint_left.2 fun _ hp hn ↦ hn.2.not_ge hp.2
  have hpP : ∀ a ∈ P, dist p a ≤ r :=
    fun a hp ↦ le_of_not_gt fun h ↦ ((hz a hp.1).2 h).not_ge hp.2
  have hpN : ∀ a ∈ N, r ≤ dist p a :=
    fun a hn ↦ le_of_not_gt fun h ↦ hn.2.not_ge ((hz a hn.1).1 h).le
  have hc := mem_closure_strict_disk_signs hr (hf.subset hP) (hf.subset hN) hd
    (fun a hp ↦ ha a (hP hp)) (fun a hn ↦ ha a (hN hn)) hpP hpN
  obtain ⟨x, hxU, hx⟩ := mem_closure_iff_nhds.1 hc U hU
  exact ⟨x, hxU, fun a ha ↦ ⟨fun h ↦ hx.1 a ⟨ha, h⟩, fun h ↦ hx.2 a ⟨ha, h⟩⟩⟩

/-- The set of patterns of closed disk membership for finitely many algebraic centers is
locally constant at a transcendental common radius. -/
theorem eventually_disk_patterns_eq {A : Set ℂ} {r : ℝ}
    (hr : ¬ IsAlgebraic ℚ r) (hf : A.Finite) (ha : ∀ a ∈ A, IsAlgebraic ℚ a) :
    ∀ᶠ s in 𝓝 r, Set.range (fun p : ℂ ↦ {a ∈ A | dist p a ≤ s}) =
      Set.range (fun p : ℂ ↦ {a ∈ A | dist p a ≤ r}) := by
  let pattern (s : ℝ) (p : ℂ) : Set ℂ := {a ∈ A | dist p a ≤ s}
  change ∀ᶠ s in 𝓝 r, range (pattern s) = range (pattern r)
  obtain ⟨M, hMpos, hM⟩ := hf.isBounded.subset_closedBall_lt 0 (0 : ℂ)
  let b : ℝ := max r 0 + 1
  let R : ℝ := M + b
  have hb : r < b := (le_max_left _ _).trans_lt (lt_add_one _)
  have hR : 0 < R := by dsimp [R, b]; positivity
  have hnone {p : ℂ} {s : ℝ} (hp : p ∉ closedBall 0 R) (hs : s < b) :
      pattern s p = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro a ⟨ha, hpa⟩
    apply hp
    change dist p 0 ≤ R
    calc
      dist p 0 ≤ dist p a + dist a 0 := dist_triangle _ _ _
      _ ≤ s + M := add_le_add hpa (hM ha)
      _ ≤ R := by dsimp [R]; linarith
  let q₀ : ℂ := ((R + 1 : ℝ) : ℂ)
  have hq₀ : q₀ ∉ closedBall 0 R := by
    rw [mem_closedBall, dist_zero_right, show q₀ = ((R + 1 : ℝ) : ℂ) from rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (lt_add_one R).not_ge
  have hforward : ∀ᶠ s in 𝓝 r, ∀ q ∈ closedBall (0 : ℂ) R, pattern s q ∈ range (pattern r) := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually ?_
    intro q _
    have hswap : Tendsto Prod.swap (𝓝 (r, q)) (𝓝 (q, r)) := continuous_swap.continuousAt
    filter_upwards [hswap.eventually (eventually_exists_strict_disk_pattern hr hf ha univ_mem)]
      with z hz
    obtain ⟨x, _, hx⟩ := hz
    refine ⟨x, ?_⟩
    ext a
    change a ∈ A ∧ dist x a ≤ r ↔ a ∈ A ∧ dist z.2 a ≤ z.1
    exact and_congr_right fun ha ↦
      ⟨fun h ↦ le_of_not_gt fun h' ↦ ((hx a ha).2 h').not_ge h,
        fun h ↦ ((hx a ha).1 h).le⟩
  have hreverse : ∀ᶠ s in 𝓝 r, ∀ P ∈ 𝒫 A, P ∈ range (pattern r) → P ∈ range (pattern s) := by
    refine hf.powerset.eventually_all.2 fun P _ ↦ ?_
    by_cases hP : P ∈ range (pattern r)
    · obtain ⟨p, rfl⟩ := hP
      obtain ⟨x, _, hx⟩ :=
        (eventually_exists_strict_disk_pattern (p := p) hr hf ha (U := univ) univ_mem).self_of_nhds
      have hline : Tendsto (fun s : ℝ ↦ (x, s)) (𝓝 r) (𝓝 (x, r)) :=
        (continuous_const.prodMk continuous_id).continuousAt
      filter_upwards [hline.eventually (eventually_preserves_strict_disk_signs hf)] with s hs _
      refine ⟨x, ?_⟩
      ext a
      change a ∈ A ∧ dist x a ≤ s ↔ a ∈ A ∧ dist p a ≤ r
      exact and_congr_right fun ha ↦
        ⟨fun h ↦ le_of_not_gt fun h' ↦ ((hs a ha).2 ((hx a ha).2 h')).not_ge h,
          fun h ↦ ((hs a ha).1 ((hx a ha).1 h)).le⟩
    · exact Eventually.of_forall fun _ h ↦ (hP h).elim
  filter_upwards [eventually_lt_nhds hb, hforward, hreverse] with s hs hforward hreverse
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, rfl⟩
    by_cases hq : q ∈ closedBall 0 R
    · exact hforward q hq
    · exact ⟨q₀, (hnone hq₀ hb).trans (hnone hq hs).symm⟩
  · rintro _ ⟨q, rfl⟩
    exact hreverse _ (fun _ ha ↦ ha.1) ⟨q, rfl⟩

/-- For all radii sufficiently close to a transcendental radius, each point can be
approximated by points making the same open disk membership comparisons strict. -/
theorem eventually_mem_closure_strict_disk_signs {A : Set ℂ} {r : ℝ}
    (hr : ¬ IsAlgebraic ℚ r) (hf : A.Finite) (ha : ∀ a ∈ A, IsAlgebraic ℚ a) :
    ∀ᶠ s in 𝓝 r, ∀ p : ℂ, p ∈ closure {q : ℂ | ∀ a ∈ A,
      (dist p a < s → dist q a < s) ∧ (s ≤ dist p a → s < dist q a)} := by
  filter_upwards [eventually_mem_closure_strict_disk_signs_of_subsets hr hf ha] with s hs p
  let P : Set ℂ := {a ∈ A | dist p a < s}
  let N : Set ℂ := {a ∈ A | s ≤ dist p a}
  have hd : Disjoint P N := disjoint_left.2 fun _ hp hn ↦ hn.2.not_gt hp.2
  refine closure_mono ?_ (hs P (fun _ h ↦ h.1) N (fun _ h ↦ h.1) hd p
    (fun _ h ↦ h.2.le) (fun _ h ↦ h.2))
  intro q hq a ha
  exact ⟨fun h ↦ hq.1 a ⟨ha, h⟩, fun h ↦ hq.2 a ⟨ha, h⟩⟩

end TDCSG.CriticalRadius

end

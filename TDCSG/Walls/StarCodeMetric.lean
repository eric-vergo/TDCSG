/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarLower
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import TDCSG.Walls.RhombHole
import TDCSG.Family.RepeatWord
import TDCSG.CriticalRadius.IntervalOrbit

/-!
# Physical distance and disk word length

If `StarCloudWords s ρ n` with `ρ ≥ 0`, a common constant `B` works for all vertices
`x,y` of either one-sided set and all radii `r ≥ s`. The minimum actual length `m`
of a word carrying `starCloud n x` to `starCloud n y` satisfies

`2 * φ ^ n * ‖x - y‖ ≤ m ≤ B * ⌈‖x - y‖⌉₊`.

The upper bound even allows one word to work on the whole offset ball of radius `ρ`.
-/

@[expose] public section

open Set TDCSG.CriticalRadius TDCSG.Family
open scoped goldenRatio

namespace TDCSG.Five.Label

variable {s ρ : ℝ} {n : ℕ}

/-- Actual disk-word lengths between two points, counting every letter including idle turns. -/
def diskWordLengths (r : ℝ) (x y : ℂ) : Set ℕ :=
  {m | ∃ w : List Letter, w.length = m ∧ applyWord 5 r w x = y}

private def nearDifferences (n : ℕ) : Set ℂ :=
  {d | ∃ k x y, x ∈ penroseSide k ∧ y ∈ penroseSide k ∧ dist x y ≤ 3 ∧
    starCloud n y - starCloud n x = d}

private theorem finite_nearDifferences (n : ℕ) : (nearDifferences n).Finite := by
  let W (m : ℤ) := {a : Label | weight a = m ∧ ‖proj a‖ ≤ 3 ∧ ‖internal a‖ ≤ 6}
  have hs : (⋃ m ∈ Icc (-3 : ℤ) 3, W m).Finite :=
    (finite_Icc _ _).biUnion fun m _ ↦ finite_window m _ _
  refine (hs.image fun a ↦ chordScale n * internal a).subset ?_
  rintro _ ⟨k, x, y, hx, hy, hd, rfl⟩
  obtain ⟨a, rfl, ha, ha', hi⟩ := exists_label_of_penroseSide hx
  obtain ⟨b, rfl, hb, hb', hj⟩ := exists_label_of_penroseSide hy
  refine ⟨b - a, mem_iUnion₂.mpr ⟨weight (b - a), ?_, rfl, ?_, ?_⟩, ?_⟩
  · rw [mem_Icc, map_sub]
    omega
  · rwa [map_sub, norm_sub_rev, ← dist_eq_norm]
  · rw [internal_sub]
    exact (norm_sub_le ..).trans (by linarith)
  · simp only [starCloud_proj, add_sub_add_left_eq_sub, internal_sub, mul_sub]

private def Carries (n : ℕ) (s ρ : ℝ) (x y : ℂ) (w : List Letter) : Prop :=
  (∀ u, globalWord 5 w (starCloud n x + u) = starCloud n y + u) ∧
    ∀ u : ℂ, ‖u‖ ≤ ρ → WordValid 5 s w (starCloud n x + u) (starCloud n x + u)

private theorem Carries.append {x y z : ℂ} {w v : List Letter}
    (h : Carries n s ρ x y w) (h' : Carries n s ρ y z v) :
    Carries n s ρ x z (w ++ v) := by
  refine ⟨fun u ↦ by rw [globalWord_append, h.1, h'.1], fun u hu ↦ ?_⟩
  rw [wordValid_append_iff, h.1]
  exact ⟨h.2 u hu, h'.2 u hu⟩

private theorem StarCloudWords.short (h : StarCloudWords s ρ n) :
    ∃ B : ℕ, ∀ k, ∀ x ∈ penroseSide k, ∀ y ∈ penroseSide k, dist x y ≤ 3 →
      ∃ w : List Letter, w.length ≤ B ∧ Carries n s ρ x y w := by
  classical
  have H (d : ℂ) (hd : d ∈ nearDifferences n) :
      ∃ w, (∀ z, globalWord 5 w z = z + d) ∧
        ∀ (j : ℕ) (p : ℂ), p ∈ penroseSide j → ∀ u : ℂ, ‖u‖ ≤ ρ →
          WordValid 5 s w (starCloud n p + u) (starCloud n p + u) := by
    obtain ⟨k, x, y, hx, hy, -, rfl⟩ := hd
    exact h.difference hx hy
  choose! w he hv using H
  obtain ⟨B, hB⟩ := ((finite_nearDifferences n).image (fun d ↦ (w d).length)).bddAbove
  refine ⟨B, fun k x hx y hy hd ↦ ?_⟩
  have hm : starCloud n y - starCloud n x ∈ nearDifferences n := ⟨k, x, y, hx, hy, hd, rfl⟩
  refine ⟨w _, hB ⟨_, hm, rfl⟩, fun u ↦ ?_, hv _ hm k x hx⟩
  rw [he _ hm]
  abel

private theorem StarCloudWords.carries (h : StarCloudWords s ρ n) :
    ∃ B : ℕ, ∀ k, ∀ x ∈ penroseSide k, ∀ y ∈ penroseSide k, ∀ N : ℕ, dist x y ≤ N →
      ∃ w : List Letter, w.length ≤ B * N ∧ Carries n s ρ x y w := by
  obtain ⟨B, hB⟩ := h.short
  refine ⟨B, fun k x hx y hy N ↦ ?_⟩
  induction N generalizing x with
  | zero =>
    intro hd
    have : x = y := dist_le_zero.mp (by simpa using hd)
    subst y
    exact ⟨[], Nat.zero_le _, fun _ ↦ rfl, fun _ _ ↦ trivial⟩
  | succ N ih =>
    intro hd
    rw [Nat.cast_succ] at hd
    by_cases hxy : dist x y ≤ 3
    · obtain ⟨w, hw, he⟩ := hB k x hx y hy hxy
      exact ⟨w, hw.trans (Nat.le_mul_of_pos_right B (Nat.succ_pos _)), he⟩
    obtain ⟨p, hp, hp'⟩ := exists_dist_le_le (δ := 2) (ε := (N : ℝ) - 1)
      (x := x) (z := y) (by norm_num) (by linarith) (by linarith)
    obtain ⟨z, hz, hzp⟩ := (penroseSide_cover_iff k 1).mpr
      (by linarith [Real.goldenRatio_lt_two]) p
    rw [← dist_eq_norm] at hzp
    have hxz : dist x z ≤ 3 := by linarith [dist_triangle x p z]
    have hzy : dist z y ≤ N := by linarith [dist_triangle z p y, dist_comm p z]
    obtain ⟨w, hw, he⟩ := hB k x hx z hz hxz
    obtain ⟨v, hv, he'⟩ := ih z hz hzy
    exact ⟨w ++ v, by rw [List.length_append, Nat.mul_succ]; omega, he.append he'⟩

/-- The same word works at every allowed offset and at every larger disk radius. -/
theorem StarCloudWords.upper (h : StarCloudWords s ρ n) :
    ∃ B : ℕ, ∀ k, ∀ x ∈ penroseSide k, ∀ y ∈ penroseSide k, ∃ w : List Letter,
      w.length ≤ B * ⌈‖x - y‖⌉₊ ∧ ∀ r ≥ s, ∀ u : ℂ, ‖u‖ ≤ ρ →
        WordValid 5 r w (starCloud n x + u) (starCloud n x + u) ∧
          applyWord 5 r w (starCloud n x + u) = starCloud n y + u := by
  obtain ⟨B, hB⟩ := h.carries
  refine ⟨B, fun k x hx y hy ↦ ?_⟩
  obtain ⟨w, hw, he, hv⟩ := hB k x hx y hy ⌈‖x - y‖⌉₊ (by rw [dist_eq_norm]; exact Nat.le_ceil _)
  refine ⟨w, hw, fun r hr u hu ↦ ?_⟩
  have ha := (hv u hu).mono hr
  exact ⟨ha, (IntervalWalk.applyWord_eq_globalWord_of_valid ha).trans (he u)⟩

/-- The shortest actual disk-word length between codes grows linearly with physical
distance, uniformly in both one-sided sets and all radii above the test radius. -/
theorem StarCloudWords.metric_bounds (h : StarCloudWords s ρ n) (hρ : 0 ≤ ρ) :
    ∃ B : ℕ, ∀ k, ∀ x ∈ penroseSide k, ∀ y ∈ penroseSide k, ∀ r ≥ s, ∃ m : ℕ,
      IsLeast (diskWordLengths r (starCloud n x) (starCloud n y)) m ∧
        2 * φ ^ n * ‖x - y‖ ≤ m ∧ m ≤ B * ⌈‖x - y‖⌉₊ := by
  obtain ⟨B, hB⟩ := h.upper
  refine ⟨B, fun k x hx y hy r hr ↦ ?_⟩
  obtain ⟨w, hw, hv⟩ := hB k x hx y hy
  have hmem : w.length ∈ diskWordLengths r (starCloud n x) (starCloud n y) :=
    ⟨w, rfl, by simpa using (hv r hr 0 (by simpa using hρ)).2⟩
  let D := diskWordLengths r (starCloud n x) (starCloud n y)
  have hm : IsLeast D (sInf D) :=
    ⟨Nat.sInf_mem ⟨_, hmem⟩, fun _ h' ↦ Nat.sInf_le h'⟩
  refine ⟨sInf D, hm, ?_, (hm.2 hmem).trans hw⟩
  obtain ⟨v, hv, he⟩ := hm.1
  rw [← hv]
  exact starCloud_lower hx hy he

end TDCSG.Five.Label

end

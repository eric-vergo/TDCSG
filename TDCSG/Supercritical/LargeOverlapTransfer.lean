/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Basic
import TDCSG.Supercritical.LargeOverlapGeometry
import TDCSG.Supercritical.Domains
import TDCSG.Supercritical.DescentAngle
import TDCSG.CriticalRadius.StrictOrbit
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Reversing paths to the central ball at radius two

Every seed in the closed union reaches the central ball. For a target in the open union
other than a centre, the same is true using only strictly interior moves. These moves
can be reversed on an orbit closure. The remaining targets follow by closedness.
-/

public section

open Metric Set
open scoped Real

namespace TDCSG.Supercritical

variable {m n k : ℕ} {c d p : ℂ}

/-- A noncentral point of the open disk reaches the open overlap without touching a rim. -/
private theorem strict_turn (hk : 3 ≤ k) (hcd : dist d c = 2)
    (hg : ∀ s, diskPerm k c s ∈ GG m n s s) (hp : p ∈ ball c 2) (hne : p ≠ c) :
    ∃ t < (2 : ℝ), ∃ q ∈ orbit m n t t p, q ∈ ball c 2 ∩ ball d 2 := by
  obtain ⟨i, hi⟩ := exists_nearest_power hk (d - c) (p - c)
  let t := dist p c
  have hm : MapsTo (diskRotation k c t) (orbit m n t t p) (orbit m n t t p) :=
    fun _ hx ↦ apply_mem_orbit (hg t) hx
  have hc : p ∈ closedBall c t := mem_closedBall.mpr le_rfl
  refine ⟨t, mem_ball.mp hp, _, hm.iterate i (mem_orbit_self _ _ _ _ _),
    closedBall_subset_ball (mem_ball.mp hp) ((mapsTo_diskRotation k c t).iterate i hc),
    mem_ball.mpr ?_⟩
  have h₀ := dist_pos.mpr hne
  have h₂ := mem_ball.mp hp
  rw [dist_eq_norm] at hcd h₀ h₂
  rw [iterate_diskRotation_of_mem hc, iterate_rotation, dist_comm, dist_eq_norm, ← sub_sub]
  rw [hcd] at hi
  nlinarith [mul_pos h₀ (sub_pos.mpr h₂)]

private theorem turn_margin (hk : 7 < k) : 1 + 7 / (k : ℝ) < (2 : ℝ) := by
  have hk' : (7 : ℝ) < k := by exact_mod_cast hk
  linarith [(div_lt_one (by linarith : (0 : ℝ) < k)).mpr hk']

private theorem strict_path (hm : 3 ≤ m) (hn : 3 ≤ n) (hk : 7 < min m n)
    (hp : p ∈ openUnion 2) (hne : p ∉ ({leftCenter, rightCenter} : Set ℂ)) :
    ∃ s < (2 : ℝ), ∃ z ∈ orbit m n s s p, ‖z‖ < 10 / (min m n : ℕ) := by
  have hd : dist rightCenter leftCenter = 2 := by
    norm_num [dist_eq_norm, rightCenter, leftCenter, ← two_mul]
  have h : ∃ t < (2 : ℝ), ∃ q ∈ orbit m n t t p,
      q ∈ ball leftCenter 2 ∩ ball rightCenter 2 := by
    rcases hp with hp | hp
    · exact strict_turn hm hd (fun s ↦ permA_mem_GG m n s s) hp (fun he ↦ hne (.inl he))
    · rw [inter_comm]
      exact strict_turn hn ((dist_comm _ _).trans hd) (fun s ↦ permB_mem_GG m n s s) hp
        (fun he ↦ hne (.inr he))
  obtain ⟨t, ht, q, hq, hl, hb⟩ := h
  let s := max (max t (1 + 7 / (min m n : ℕ) : ℝ))
    (max (dist q leftCenter) (dist q rightCenter))
  have hs : s < 2 := max_lt (max_lt ht (turn_margin hk)) (max_lt (mem_ball.mp hl) (mem_ball.mp hb))
  have hts : t ≤ s := le_max_of_le_left (le_max_left _ _)
  refine ⟨s, hs, ?_⟩
  rw [← CriticalRadius.orbit_eq_of_mem (orbit_mono m n hts hts p hq)]
  exact orbit_meets_central_ball hm hn (le_max_of_le_left (le_max_right _ _)) hs.le
    ⟨mem_closedBall.mpr (le_max_of_le_right (le_max_left _ _)),
      mem_closedBall.mpr (le_max_of_le_right (le_max_right _ _))⟩

/-- Local density on the central ball suffices for universal density at radius two.
No divisibility relation between the orders is needed. -/
theorem allDense_two_of_central_ball (hk : 7 < min m n)
    (hK : ∀ x y : ℂ, ‖x‖ < 10 / (min m n : ℕ) → ‖y‖ < 10 / (min m n : ℕ) →
      y ∈ closure (orbit m n 2 2 x)) : AllDense m n 2 (closedUnion 2) := by
  have hm : 3 ≤ m := by omega
  have hn : 3 ≤ n := by omega
  refine ⟨(openUnion_nonempty (by norm_num : (0 : ℝ) < 2)).mono
    (openUnion_subset_closedUnion _), fun p hp ↦ ?_⟩
  obtain ⟨q, hq, hq'⟩ := orbit_meets_overlap hm hn le_rfl hp
  obtain ⟨x, hx, hx'⟩ := orbit_meets_central_ball hm hn (turn_margin hk).le le_rfl hq'
  rw [DenseOrbit, ← CriticalRadius.orbit_eq_of_mem hq, ← CriticalRadius.orbit_eq_of_mem hx]
  apply (denseOrbit_iff_openUnion_subset (by norm_num : (0 : ℝ) < 2)).mpr
  intro y hy
  by_contra hmiss
  have hf : ({leftCenter, rightCenter} : Set ℂ).Finite := (finite_singleton _).insert _
  obtain ⟨z, ⟨hz, hz'⟩, hne⟩ := (hf.countable.dense_compl ℝ).inter_open_nonempty _
    ((isOpen_ball.union isOpen_ball).inter isClosed_closure.isOpen_compl) ⟨y, hy, hmiss⟩
  obtain ⟨s, hs, w, hw, hw'⟩ := strict_path hm hn hk hz hne
  have hsub := orbit_subset_closure_of_lt (by omega) (by omega) hs (hK x w hx' hw')
  rw [CriticalRadius.orbit_eq_of_mem hw] at hsub
  exact hz' (hsub (mem_orbit_self _ _ _ _ _))

end TDCSG.Supercritical

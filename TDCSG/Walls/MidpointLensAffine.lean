/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MidpointLensWord
import all TDCSG.Walls.MidpointLensWalk
import TDCSG.Physics.SingleSeed
import TDCSG.Continuation.Cost

/-!
# One affine word on a whole lens at the fivefold threshold

When the prescribed motion misses the nominal target, the entire lens has
uniform geometric slack at the midpoint. Each descent uses a critical walk and
the midpoint slack. The two descended midpoints are joined by a word near zero.
-/

@[expose] public section

open Complex Metric TDCSG.CriticalRadius TDCSG.Continuation TDCSG.Family TDCSG.Five
open scoped Real

namespace TDCSG.Walls.FiniteCut

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

private theorem midpoint_dist_left (x y : ℂ) : dist ((x + y) / 2) x = dist x y / 2 := by
  rw [dist_eq_norm, dist_eq_norm, show (x + y) / 2 - x = (y - x) / 2 by ring, norm_div,
    Complex.norm_two, norm_sub_rev]

private theorem exists_midpoint_margin {x y : ℂ} {ρ : ℝ} (hne : x ≠ y) (hρ : 0 < ρ) :
    ∃ ε > 0, ∀ z : ℂ, dist z x ≤ ρ → dist z y ≤ ρ → dist z ((x + y) / 2) + ε ≤ ρ := by
  let s := √(ρ ^ 2 - dist x y ^ 2 / 4)
  have hs : s < ρ := (Real.sqrt_lt' hρ).mpr (by nlinarith [sq_pos_of_pos (dist_pos.mpr hne)])
  refine ⟨ρ - s, sub_pos.mpr hs, fun z hx hy ↦ ?_⟩
  have hpar : dist z ((x + y) / 2) ^ 2 =
      (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
    simp only [dist_sq_eq_re_im, add_re, add_im, div_ofNat_re, div_ofNat_im]
    ring
  have hd : dist z ((x + y) / 2) ≤ s := by
    apply Real.le_sqrt_of_sq_le
    rw [hpar]
    linarith [pow_le_pow_left₀ dist_nonneg hx 2, pow_le_pow_left₀ dist_nonneg hy 2]
  linarith

private theorem isometry_globalWord (w : List Letter) : Isometry (globalWord 5 w) := by
  simpa only [run_disks] using (disks 5).isometry_run w

/-- At critical nominal seeds, a represented motion with a nonzero small mismatch
has a single spelling valid at every seed in the lens at radius `R + ρ`. -/
theorem exists_word_on_midpointLens {ρ : ℝ} {x y : ℂ} {g : ℂ → ℂ}
    (hg : ∃ w, globalWord 5 w = g) (hne : g x ≠ y) (hx : T x = R) (hy : T y = R)
    (hd : dist (g x) y < 1 / 5) (hρ : 0 < ρ) :
    ∃ w, globalWord 5 w = g ∧ ∀ z, dist z x ≤ ρ → dist (g z) y ≤ ρ →
      WordValid 5 (R + ρ) w z z := by
  obtain ⟨w, rfl⟩ := hg
  let x' := globalWord 5 (w.reverse.map inverseLetter) y
  have hx' : globalWord 5 w x' = y := by
    apply (isometry_globalWord (w.reverse.map inverseLetter)).injective
    exact globalWord_reverse_inverse 5 w x'
  have hd' (z : ℂ) : dist (globalWord 5 w z) y = dist z x' := by
    rw [← hx', (isometry_globalWord w).dist_eq]
  have hxx' : x ≠ x' := fun h ↦ hne (h ▸ hx')
  obtain ⟨γ, hγ, hgap⟩ := exists_midpoint_margin hxx' hρ
  obtain ⟨ε, hε, hεmax⟩ := exists_between (lt_min hγ (by norm_num : (0 : ℝ) < 1 / 10))
  obtain ⟨hεγ, hεsmall⟩ := lt_min_iff.mp hεmax
  let m := (x + x') / 2
  let t := R + ε
  let δ := ε / 4
  have ht : t ≤ 23 / 10 := by
    unfold t
    linarith [criticalRadius_lt_eleven_fifths]
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδt : δ < t - R := by dsimp [δ, t]; linarith
  have hxx : dist x x' < 1 / 5 := (hd' x) ▸ hd
  have hm : dist x m < 1 / 5 := by
    rw [dist_comm, midpoint_dist_left]
    linarith
  have hm' : dist y (globalWord 5 w m) < 1 / 5 := by
    rw [dist_comm, hd', show m = (x' + x) / 2 by rw [add_comm], midpoint_dist_left, dist_comm]
    linarith
  obtain ⟨u, hu, huvalid⟩ := exists_midpoint_descent_word hx hm ht hδ hδt
  obtain ⟨v, hv, hvvalid⟩ := exists_midpoint_descent_word hy hm' ht hδ hδt
  let q := (u.reverse.map inverseLetter ++ w) ++ v
  have hq (z : ℂ) :
      globalWord 5 q (globalWord 5 u z) = globalWord 5 v (globalWord 5 w z) := by
    simp only [q, globalWord_append, globalWord_reverse_inverse]
  have hqsmall : ‖globalWord 5 q 0‖ ≤ 2 * δ := by
    have hd := dist_triangle (globalWord 5 q 0) (globalWord 5 q (globalWord 5 u m)) 0
    rw [(isometry_globalWord q).dist_eq, hq, dist_zero_left, dist_zero_right,
      dist_zero_right] at hd
    linarith
  obtain ⟨s, hs, hnear⟩ :=
    strict_word_of_near_zero (show 2 * δ < (t - δ) - R by dsimp [t, δ]; linarith)
  obtain ⟨b, hb, hbact⟩ := hnear q hqsmall
  have he (z : ℂ) :
      globalWord 5 b (globalWord 5 u z) = globalWord 5 v (globalWord 5 w z) :=
    (hbact _).trans (hq z)
  refine ⟨(u ++ b) ++ v.reverse.map inverseLetter, funext fun z ↦ by
    rw [globalWord_append, globalWord_append, he, globalWord_reverse_inverse], ?_⟩
  intro z hzx hzy
  have hz := hgap z hzx (hd' z ▸ hzy)
  have hshift : dist z m + t ≤ ρ + R := by
    dsimp [t]
    linarith
  have hu' : ‖globalWord 5 u z‖ ≤ dist z m + δ := by
    have h := dist_triangle (globalWord 5 u z) (globalWord 5 u m) 0
    rw [(isometry_globalWord u).dist_eq, dist_zero_right, dist_zero_right] at h
    linarith
  rw [add_comm R ρ]
  refine (wordValid_append_iff _ _ _).mpr
    ⟨(wordValid_append_iff _ _ _).mpr ⟨huvalid ρ z hzx hshift, ?_⟩, ?_⟩
  · simpa only [zero_add] using
      (wordValid_add (v := globalWord 5 u z) hb).mono (by linarith)
  · rw [globalWord_append, he]
    exact wordValid_reverse_inverse (hvvalid ρ _ hzy (by
      rwa [(isometry_globalWord w).dist_eq]))

end TDCSG.Walls.FiniteCut

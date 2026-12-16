/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.DiskUnion
import Mathlib.Data.Int.Interval

/-! # Counting points in a two-half-turn orbit -/

@[expose] public noncomputable section

open Set Metric Complex

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.GrowthHalf

variable {r : ℝ} {p : ℂ} {n : ℕ}

/-- The unrestricted half turn with center `c`. -/
theorem rotation_two (c z : ℂ) : rotation 2 c z = 2 * c - z := by
  rw [rotation, show 2 * (Real.pi : ℂ) * I / (2 : ℕ) = Real.pi * I by push_cast; ring,
    exp_neg, exp_pi_mul_I, inv_neg, inv_one]
  ring

private def track (p : ℂ) (t : ℤ) : ℂ :=
  if t % 2 = 0 then p - 2 * (t : ℂ) else -(p - 2 * (t : ℂ))

private theorem reflect_left (p : ℂ) (t : ℤ) :
    2 * leftCenter - track p t = track p (if t % 2 = 0 then t - 1 else t + 1) := by
  by_cases ht : t % 2 = 0
  · have ht' : (t - 1) % 2 ≠ 0 := by omega
    simp only [track, ht, ht', ite_true, ite_false, leftCenter, Int.cast_sub, Int.cast_one]
    ring
  · have ht' : (t + 1) % 2 = 0 := by omega
    simp only [track, ht, ht', ite_true, ite_false, leftCenter, Int.cast_add, Int.cast_one]
    ring

private theorem reflect_right (p : ℂ) (t : ℤ) :
    2 * rightCenter - track p t = track p (if t % 2 = 0 then t + 1 else t - 1) := by
  by_cases ht : t % 2 = 0
  · have ht' : (t + 1) % 2 ≠ 0 := by omega
    simp only [track, ht, ht', ite_true, ite_false, rightCenter, Int.cast_add, Int.cast_one]
    ring
  · have ht' : (t - 1) % 2 = 0 := by omega
    simp only [track, ht, ht', ite_true, ite_false, rightCenter, Int.cast_sub, Int.cast_one]
    ring

private theorem orbit_subset_track : orbit 2 2 r r p ⊆ range (track p) := by
  apply orbit_subset (show p ∈ range (track p) from ⟨0, by simp [track]⟩)
  · apply mem_preserving_of_mapsTo (by decide : (2 : ℕ) ≠ 0) (iterate_genA_self (by decide) r)
    rintro _ ⟨t, rfl⟩
    rw [permA_apply, genA, diskRotation]
    split
    · rw [rotation_two, reflect_left]
      exact mem_range_self _
    · exact mem_range_self _
  · apply mem_preserving_of_mapsTo (by decide : (2 : ℕ) ≠ 0) (iterate_genB_self (by decide) r)
    rintro _ ⟨t, rfl⟩
    rw [permB_apply, genB, diskRotation]
    split
    · rw [rotation_two, reflect_right]
      exact mem_range_self _
    · exact mem_range_self _

/-- A real seed has a real orbit. -/
theorem orbit_im_eq_zero (hp : p.im = 0) {z : ℂ} (hz : z ∈ orbit 2 2 r r p) : z.im = 0 := by
  obtain ⟨t, rfl⟩ := orbit_subset_track hz
  unfold track
  split <;> simp [hp]

private theorem abs_re_lt_add_one {z c : ℂ} (hz : z.im ≠ 0) (hc : c.im = 0)
    (hc' : |c.re| = 1) (h : z ∈ closedBall c r) : |z.re| < r + 1 := by
  have h' : |z.re - c.re| < r := by
    rw [mem_closedBall, dist_eq_norm] at h
    have hz' : (z - c).im ≠ 0 := by simpa [hc] using hz
    simpa only [sub_re] using (abs_re_lt_norm.mpr hz').trans_le h
  calc
    |z.re| = |(z.re - c.re) + c.re| := by rw [sub_add_cancel]
    _ ≤ |z.re - c.re| + |c.re| := abs_add_le ..
    _ < r + 1 := by linarith

private theorem track_bound (hp : p.im ≠ 0) {t : ℤ}
    (h : track p t ∈ diskUnion r r) : |p.re - 2 * (t : ℝ)| < r + 1 := by
  have hi : (track p t).im ≠ 0 := by
    unfold track
    split <;> simp [hp]
  have hb : |(track p t).re| < r + 1 := by
    rcases h with h | h
    · exact abs_re_lt_add_one hi (by simp [leftCenter]) (by simp [leftCenter]) h
    · exact abs_re_lt_add_one hi (by simp [rightCenter]) (by simp [rightCenter]) h
  unfold track at hb
  split at hb <;> simpa [abs_sub_comm] using hb

/-- With a nonreal seed, a common radius at most `n - 1` allows at most
`n` distinct sites. -/
theorem encard_le (hn : 0 < n) (hp : p.im ≠ 0) (hr : r ≤ (n : ℝ) - 1) :
    (orbit 2 2 r r p).encard ≤ (n : ℕ∞) := by
  by_cases hpD : p ∈ diskUnion r r
  · let a : ℝ := (p.re - n) / 2
    let lo : ℤ := ⌊a⌋
    let s : Finset ℤ := Finset.Icc (lo + 1) (lo + n)
    have hs : s.card = n := by
      dsimp [s]
      rw [Int.card_Icc, show lo + (n : ℤ) + 1 - (lo + 1) = n by omega]
      simp
    have hsub : orbit 2 2 r r p ⊆ track p '' (s : Set ℤ) := by
      intro z hz
      have hzD : z ∈ diskUnion r r := by
        obtain ⟨g, hg, rfl⟩ := hz
        exact apply_mem_diskUnion hg hpD
      obtain ⟨t, rfl⟩ := orbit_subset_track hz
      have ht := track_bound hp hzD
      have hb : |p.re - 2 * (t : ℝ)| < n := ht.trans_le (by linarith)
      have hl : (lo : ℝ) ≤ a := Int.floor_le a
      have hu : a < (lo : ℝ) + 1 := Int.lt_floor_add_one a
      obtain ⟨h₁, h₂⟩ := abs_lt.mp hb
      have hlt : (lo : ℝ) < t := by dsimp [a] at hl; linarith
      have hgt : (t : ℝ) < ((lo + n + 1 : ℤ) : ℝ) := by
        push_cast
        dsimp [a] at hu
        linarith
      have hlt' : lo < t := by exact_mod_cast hlt
      have hgt' : t < lo + n + 1 := by exact_mod_cast hgt
      exact ⟨t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    calc
      (orbit 2 2 r r p).encard ≤ (track p '' (s : Set ℤ)).encard := encard_mono hsub
      _ ≤ (s : Set ℤ).encard := encard_image_le _ _
      _ = n := by rw [encard_coe_eq_coe_finsetCard, hs]
  · have hsub : orbit 2 2 r r p ⊆ {p} := by
      rintro _ ⟨g, hg, rfl⟩
      simpa using apply_eq_of_notMem_diskUnion hg hpD
    exact (encard_mono hsub).trans (by simpa using ENat.natCast_le_natCast.mpr hn)

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.GrowthHalf

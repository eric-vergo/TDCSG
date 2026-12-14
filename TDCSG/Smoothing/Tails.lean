/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.Growth

/-!
# Decay incompatible with local finiteness

The number of distinct points at a fixed nonzero radius is at least the
reciprocal of the turn magnitude. Linear shell growth forbids a twist
decaying faster than inverse radius, independently of the second tail.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace TDCSG.Smoothing

noncomputable section

variable {f g : ℝ → ℝ} {S : Set ℂ} {c z : ℂ} {r R : ℝ}

@[simp] theorem norm_iterate_twist_sub (c : ℂ) (f : ℝ → ℝ) (z : ℂ) (n : ℕ) :
    ‖(twist c f)^[n] z - c‖ = ‖z - c‖ := by simp [iterate_twist]

namespace FiniteOnBalls

variable (h : FiniteOnBalls S)

/-- Points in a single radial fibre. -/
def fiber (c : ℂ) (r : ℝ) : Finset ℂ := (h.cut c r).filter (fun z ↦ ‖z - c‖ = r)

@[simp] theorem mem_fiber : z ∈ h.fiber c r ↔ z ∈ S ∧ ‖z - c‖ = r := by
  simp only [fiber, mem_filter, mem_cut]
  exact ⟨fun hz ↦ ⟨hz.1.1, hz.2⟩, fun hz ↦ ⟨⟨hz.1, hz.2.le⟩, hz.2⟩⟩

/-- A finite noncentral fibre supplies a return of length bounded by its size. -/
theorem fiber_period (hs : Set.MapsTo (twist c f) S S) (hz : z ∈ S) (hr : 0 < ‖z - c‖) :
    ∃ n : ℕ, 0 < n ∧ n ≤ (h.fiber c ‖z - c‖).card ∧ phase (n * f ‖z - c‖) = 1 := by
  let A := h.fiber c ‖z - c‖
  have hm : Set.MapsTo (fun n : ℕ ↦ (twist c f)^[n] z) ↑(range (A.card + 1)) ↑A := by
    intro n _
    exact (h.mem_fiber).mpr ⟨hs.iterate n hz, norm_iterate_twist_sub _ _ _ _⟩
  obtain ⟨i, hi, j, hj, hne, he⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hm
  have hperiod : ∃ n : ℕ, 0 < n ∧ n ≤ A.card ∧ (twist c f)^[n] z = z := by
    rw [mem_range] at hi hj
    rcases hne.lt_or_gt with hij | hij
    · exact ⟨j - i, by omega, by omega, Function.iterate_cancel (twist_injective c f) he.symm⟩
    · exact ⟨i - j, by omega, by omega, Function.iterate_cancel (twist_injective c f) he⟩
  obtain ⟨n, hn, hle, hfix⟩ := hperiod
  have hu : phase (n * f ‖z - c‖) = 1 := by
    apply mul_right_cancel₀ (norm_pos_iff.mp hr)
    rw [one_mul, eq_sub_iff_add_eq', ← iterate_twist]
    exact hfix
  exact ⟨n, hn, hle, hu⟩

theorem fiber_card_lower (hf : SmallTurns f) (hs : Set.MapsTo (twist c f) S S)
    (hz : z ∈ S) (hr : 0 < ‖z - c‖) :
    1 ≤ ((h.fiber c ‖z - c‖).card : ℝ) * |f ‖z - c‖| := by
  obtain ⟨n, hn, hle, hu⟩ := h.fiber_period hs hz hr
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have ha := one_le_abs_of_phase_eq_one (mul_ne_zero hn' (abs_pos.mp (hf _ hr).1)) hu
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at ha
  exact ha.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (abs_nonneg _))

theorem fiber_card_upper (hlo : R - 1 < r) (hhi : r ≤ R) :
    ((h.fiber 0 r).card : ℝ) ≤ h.pairCount R - h.pairCount (R - 1) := by
  have hsub : h.fiber 0 r ⊆ h.cut 0 R \ h.cut 0 (R - 1) := by
    intro z hz
    obtain ⟨hz, he⟩ := h.mem_fiber.mp hz
    simp only [Finset.mem_sdiff, mem_cut, he]
    exact ⟨⟨hz, hhi⟩, fun h' ↦ hlo.not_ge h'.2⟩
  have hs (c : ℂ) := h.cut_mono c (show R - 1 ≤ R by linarith)
  have hcard := card_le_card hsub
  rw [card_sdiff_of_subset (hs 0)] at hcard
  have hc : ((h.fiber 0 r).card : ℝ) ≤ ((h.cut 0 R).card - (h.cut 0 (R - 1)).card : ℕ) :=
    Nat.cast_le.mpr hcard
  rw [Nat.cast_sub (card_le_card (hs 0))] at hc
  unfold pairCount
  linarith only [hc, Nat.cast_le (α := ℝ) |>.mpr (card_le_card (hs 1))]

include h in
/-- A uniform lower bound for the scaled turn magnitude at large realized radii. -/
theorem scaled_turn_lower (hs : Forward f g S) (hf : SmallTurns f) (hg : SmallTurns g) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ S, 6 ≤ ‖z - 0‖ → 1 ≤ K * (‖z - 0‖ * |f ‖z - 0‖|) := by
  obtain ⟨K, hK, hb⟩ := h.pairCount_growth hs hf hg
  refine ⟨2 * K, by positivity, fun z hz hr ↦ ?_⟩
  let j := ⌈‖z - 0‖⌉₊
  have hj : ‖z - 0‖ ≤ (j : ℝ) := Nat.le_ceil _
  have hj' : (j : ℝ) < ‖z - 0‖ + 1 := Nat.ceil_lt_add_one (norm_nonneg _)
  have h6 : 6 ≤ j := by exact_mod_cast hr.trans hj
  have hc := (h.fiber_card_upper (by linarith) hj).trans (hb j h6).2
  have hu : ((h.fiber 0 ‖z - 0‖).card : ℝ) ≤ 2 * K * ‖z - 0‖ :=
    hc.trans (by
      have ht : (j : ℝ) ≤ 2 * ‖z - 0‖ := by linarith
      linarith only [mul_le_mul_of_nonneg_left ht hK.le])
  rw [← mul_assoc]
  exact (h.fiber_card_lower hf hs.1 hz (by linarith)).trans
    (mul_le_mul_of_nonneg_right hu (abs_nonneg _))

end FiniteOnBalls

/-- Decay faster than inverse radius on one side forces every nonempty
forward-invariant set to meet some bounded ball in infinitely many points. -/
theorem not_finiteOnBalls (hf : SmallTurns f) (hg : SmallTurns g)
    (hs : Forward f g S) (hne : S.Nonempty)
    (ht : Tendsto (fun r : ℝ ↦ r * |f r|) atTop (𝓝 0)) : ¬ FiniteOnBalls S := by
  intro h
  obtain ⟨K, _, hK⟩ := h.scaled_turn_lower hs hf hg
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((ht.const_mul K).eventually_lt_const (by simp : K * 0 < 1))
  apply hs.infinite hf hg hne
  refine (h 0 (max 6 R)).subset fun z hz ↦ ⟨hz, ?_⟩
  by_contra! hgt
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hgt
  exact (hR _ h₂.le).not_ge (hK z hz h₁.le)

theorem not_finiteOnBalls_forwardOrbit (hf : SmallTurns f) (hg : SmallTurns g)
    (ht : Tendsto (fun r : ℝ ↦ r * |f r|) atTop (𝓝 0)) (p : ℂ) :
    ¬ FiniteOnBalls (forwardOrbit f g p) :=
  not_finiteOnBalls hf hg (forward_forwardOrbit _ _ _) (forwardOrbit_nonempty _ _ _) ht

end

end TDCSG.Smoothing

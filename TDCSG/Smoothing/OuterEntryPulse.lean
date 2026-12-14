/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.Escape
public import TDCSG.Walls.PulseDuration

/-!
# Period recovery inside a shadowed prefix

When the hard disk flag has positive clearance, a smooth realization reproduces
every bit in a prefix inside the shadowing radius. The sharp binary duration
then applies to the observed bits and their allowed substitutions.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace TDCSG.Smoothing.OuterEntry

/-- The flag of the closed observation disk. -/
def diskFlag (c : ℂ) (R : ℝ) (z : ℂ) : Bool := decide (dist z c ≤ R)

/-- Displacing a point by less than its radial clearance preserves its flag. -/
theorem diskFlag_eq {c x y : ℂ} {R : ℝ} (h : dist x y < |dist x c - R|) :
    diskFlag c R x = diskFlag c R y := by
  have hxy := (abs_dist_sub_le x y c).trans_lt h
  unfold diskFlag
  by_cases hx : dist x c ≤ R
  · have hy : dist y c ≤ R := by
      rw [abs_of_nonpos (sub_nonpos.mpr hx)] at hxy
      linarith [(neg_lt_of_abs_lt hxy)]
    simp [hx, hy]
  · have hy : ¬ dist y c ≤ R := by
      rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hx))] at hxy
      exact not_le_of_gt (by linarith [lt_of_abs_lt hxy])
    simp [hx, hy]

/-- The hard and smooth flags agree through tick L - 1 if the replay budget
fits inside both the tracking radius and the minimum hard flag clearance. -/
theorem pulse_replay {f : Bool → ℝ → ℝ} {g : ℝ → Bool → ℝ → ℝ} {p c : ℂ}
    {D a R m : ℝ} (hF : (Escape.sites f p).Finite) (hb : Escape.Barrier f g p D)
    (ha : a < D) (hm : 0 < m)
    (hclear : ∀ j : ℕ,
      m ≤ |dist (forwardWord (f false) (f true) (List.replicate j false) p) c - R|) :
    ∃ ρ > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ L : ℕ,
      ((L - 1 : ℕ) : ℝ) * Real.exp (-a / h) < ρ →
      ∀ j < L, diskFlag c R (forwardWord (g h false) (g h true) (List.replicate j false) p) =
        diskFlag c R (forwardWord (f false) (f true) (List.replicate j false) p) := by
  obtain ⟨ρ, hρ, hf⟩ := Escape.replay hF hb ha
  refine ⟨min ρ m, lt_min hρ hm, ?_⟩
  filter_upwards [hf] with h hf L ht j hj
  have hj' : (j : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ L - 1)
  have hj'' := (mul_le_mul_of_nonneg_right hj' (Real.exp_pos _).le).trans_lt ht
  have hw : ((List.replicate j false).length : ℝ) * Real.exp (-a / h) < ρ :=
    by simpa only [List.length_replicate] using hj''.trans_le (min_le_left ρ m)
  have hd := hf (List.replicate j false) hw
  rw [List.length_replicate] at hd
  apply Eq.symm
  apply diskFlag_eq
  rw [dist_comm]
  exact hd.trans_lt (hj''.trans_le ((min_le_right ρ m).trans (hclear j)))

private theorem errors_eq_of_agrees {L : ℕ} {x y z : ℕ → Bool}
    (h : ∀ j < L, x j = y j) :
    Walls.PulseDuration.errors L x z = Walls.PulseDuration.errors L y z := by
  unfold Walls.PulseDuration.errors
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right fun hi ↦ by rw [h i hi]

/-- Two replayed pulses of different periods cannot share a received record within
the substitution budget once the certified prefix reaches the sharp duration. -/
theorem pulse_unique {K t L n m : ℕ} {a b x y z : ℕ → Bool} (hK : 6 ≤ K)
    (hL : Walls.PulseDuration.duration K t ≤ L) (hn : 3 ≤ n) (hnm : n < m) (hm : m ≤ K)
    (ha : Walls.PulseDuration.Pulse n a) (hb : Walls.PulseDuration.Pulse m b)
    (hx : ∀ j < L, x j = a j) (hy : ∀ j < L, y j = b j)
    (hzx : Walls.PulseDuration.errors L x z ≤ t) (hzy : Walls.PulseDuration.errors L y z ≤ t) :
    False :=
  (Walls.PulseDuration.identifies_iff hK).mpr hL hn hnm hm ha hb
    (errors_eq_of_agrees hx ▸ hzx) (errors_eq_of_agrees hy ▸ hzy)

end TDCSG.Smoothing.OuterEntry

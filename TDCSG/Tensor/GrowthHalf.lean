/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tensor.GrowthHalfBank
public import TDCSG.Tensor.CensoredSweepGolden

/-! # The sharp capacity threshold for two half turns -/

@[expose] public noncomputable section

open TDCSG.CriticalRadius

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.GrowthHalf

variable {r : ℝ} {p : ℂ} {k : ℕ}

/-- Carrying a nontrivial code requires strictly more than the limiting radius. -/
theorem radius_lt_of_carries (hk : 2 ≤ k) (h : Carries (orbit 2 2 r r p) k) :
    8 * (k : ℝ) - 2 < r := by
  have hp : p.im ≠ 0 := by
    intro hp
    apply not_carries_on_line (0, 1) ?_ hk h
    intro z hz
    refine ⟨z.re, ?_⟩
    exact Complex.ext (by simp) (by simpa using (orbit_im_eq_zero hp hz).symm)
  by_contra! hr
  have hbound : r ≤ ((8 * k - 1 : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 8 * k)]
    push_cast
    linarith
  obtain ⟨_, hf⟩ := h
  have hc := (hf.sites hk).trans (encard_le (by omega) hp hbound)
  have hc' := ENat.natCast_le_natCast.mp hc
  omega

/-- At the minimum width, the sharp radius bound is sufficient for a suitable seed. -/
theorem fits_iff (hk : 2 ≤ k) :
    (∃ p, Fits (orbit 2 2 r r p) (2 * k) k) ↔ 8 * (k : ℝ) - 2 < r := by
  refine ⟨fun ⟨_, hf⟩ ↦ radius_lt_of_carries hk ⟨_, hf⟩, fun hr ↦ ?_⟩
  have hb : 4 * ((2 * k : ℕ) : ℝ) - 2 < r := by push_cast; linarith
  obtain ⟨p, hp⟩ := bank (by omega) hb
  exact ⟨p, hp.fits (by omega) le_rfl⟩

/-- Allowing arbitrary register width leaves the same open threshold. -/
theorem carries_iff (hk : 2 ≤ k) :
    (∃ p, Carries (orbit 2 2 r r p) k) ↔ 8 * (k : ℝ) - 2 < r :=
  ⟨fun ⟨_, h⟩ ↦ radius_lt_of_carries hk h, fun hr ↦
    let ⟨p, hp⟩ := (fits_iff hk).mpr hr
    ⟨p, _, hp⟩⟩

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.GrowthHalf

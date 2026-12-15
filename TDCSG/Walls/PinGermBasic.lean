/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.EvenMarkersOrbit
public import TDCSG.CriticalRadius.SeedThreshold

/-! # A fivefold target and its critical displacement -/

@[expose] public section

namespace TDCSG.Walls.PinGerm

open Five Five.Cyc Five.GoldenTransfer
open TDCSG.Physics.HiddenLocation.Crop (origin)
open scoped goldenRatio

/-- Convert an unmagnified lattice address to a point in the disk plane. -/
noncomputable def physical (x : Cyc) : ℂ := embed x - embed x.mulZeta

/-- Undo the sixth golden magnification of the prescribed target chart. -/
def targetPoint (z : Cyc) : Cyc := linePt z 13 (-8)

/-- A prescribed vertex in the chart annulus with radii 13 and 22. -/
def pin : Cyc := ⟨-3, 6, 8, 4⟩

/-- The radius at which the pin joins the orbit of zero. -/
noncomputable def R : ℝ := √(14753 - 9114 * φ)

/-- The physical position of the pin. -/
noncomputable def y : ℂ := physical (targetPoint pin)

/-- The displacement from the pulled-back left centre at the critical turn. -/
def displacement : Cyc := ⟨-96, 11, -68, -46⟩

/-- Physical displacement from that centre to the pin. -/
noncomputable def v : ℂ := embed displacement

theorem physical_targetPoint (z : Cyc) : physical (targetPoint z) = EvenMarkers.physical z := by
  rw [physical, embed_mulZeta, targetPoint, EvenMarkers.physical]
  ring

theorem pin_annulus : target pin ∧ inDisk 22 origin pin ∧ ¬inDisk 13 origin pin := by
  simp only [target, Std.Legacy.Range.forIn_eq_forIn_range']
  decide +kernel

theorem norm_v : ‖v‖ = R := by
  have he : displacement.mul displacement.conj = ⟨14753, 0, 9114, 9114⟩ := by decide
  have h := norm_embed_sq (v := displacement) (by rw [he]) (by rw [he])
  rw [he] at h
  change ‖v‖ ^ 2 = ((14753 : ℤ) : ℝ) - (9114 : ℤ) * φ at h
  push_cast at h
  rw [R, ← h, Real.sqrt_sq (norm_nonneg _)]

theorem R_bounds : 249 / 100 ≤ R ∧ R ≤ 1249 / 500 := by
  have hl := nonneg_of_nonnegCheck (a := 147467999) (b := -91140000) (by decide)
  have hu := nonneg_of_nonnegCheck (a := -368669) (b := 227850) (by decide)
  push_cast at hl hu
  unfold R
  rw [Real.le_sqrt (by norm_num) (by linarith), Real.sqrt_le_iff]
  exact ⟨by linarith, by norm_num, by linarith⟩

theorem threshold_bounds {h : ℂ} (hh : ‖h‖ ≤ 1 / 1000) :
    2489 / 1000 ≤ ‖v + h‖ ∧ ‖v + h‖ ≤ 2499 / 1000 := by
  have h₁ := norm_sub_norm_le v (-h)
  rw [norm_neg, sub_neg_eq_add, norm_v] at h₁
  have h₂ := norm_add_le v h
  rw [norm_v] at h₂
  constructor <;> linarith [R_bounds.1, R_bounds.2]

end TDCSG.Walls.PinGerm

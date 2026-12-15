/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.DetunedLoss

/-!
# Rational certificates for the sharp drift bands
-/

@[expose] public section

namespace TDCSG.Smoothing.DriftBands

open DetunedLoss

/-- The two adjacent nominal lengths suffice, by monotonicity of ambiguity. -/
def Boundary (δ : ℝ) (N : ℕ) : Prop := ¬ lost δ N 3 ∧ lost δ (N - 1) 3

private theorem sample {δ : ℝ} {N b a u v d e : ℕ}
    (hb : 0 < b) (hδ : |δ| ≤ 1) (hr : 1 + δ / 8 = a / (25 * (b : ℝ)))
    (hd : d < N - 1) (he : e < N - 1) (hs : separates b a N 3 = true)
    (hc : Walls.PulseDuration.errors (N - 1 - 1) (Walls.DeletedPulse.dropTick d (row 4 b a u))
      (Walls.DeletedPulse.dropTick e (row 8 b a v)) ≤ 2 * 3) : Boundary δ N :=
  ⟨(separates_iff hb (by omega) hδ hr).mp hs, collision hb hδ hr hd he hc⟩

-- Each test scans all pairs of phase cells. The remaining inputs give one last collision.
set_option Elab.async false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Evaluate all phase pairs and both deletion positions in the kernel.
theorem negative_30 : Boundary (-1 / 10) 30 := by
  apply sample (b := 16) (a := 395) (u := 0) (v := 7205) (d := 5) (e := 8)
    (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · decide +kernel
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Evaluate all phase pairs and both deletion positions in the kernel.
theorem negative_33 : Boundary (-2 / 25) 33 := by
  apply sample (b := 4) (a := 99) (u := 0) (v := 1813) (d := 5) (e := 8)
    (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · decide +kernel
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Evaluate all phase pairs and both deletion positions in the kernel.
theorem negative_38 : Boundary (-24 / 875) 38 := by
  apply sample (b := 35) (a := 872) (u := 0) (v := 15745) (d := 5) (e := 8)
    (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · decide +kernel
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Evaluate all phase pairs and both deletion positions in the kernel.
theorem negative_40 : Boundary (-1 / 50) 40 := by
  apply sample (b := 16) (a := 399) (u := 1604) (v := 5577) (d := 7) (e := 10)
    (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · decide +kernel
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Evaluate all phase pairs and both deletion positions in the kernel.
theorem positive_39 : Boundary (1 / 50) 39 := by
  apply sample (b := 16) (a := 401) (u := 1939) (v := 5497) (d := 14) (e := 10)
    (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · decide +kernel
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Evaluate all phase pairs and both deletion positions in the kernel.
theorem positive_39_outer : Boundary (1 / 32) 39 := by
  apply sample (b := 256) (a := 6425) (u := 30883) (v := 87865) (d := 14) (e := 10)
    (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · decide +kernel
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Evaluate all phase pairs and both deletion positions in the kernel.
theorem positive_37 : Boundary (1 / 25) 37 := by
  apply sample (b := 8) (a := 201) (u := 1767) (v := 3935) (d := 4) (e := 7)
    (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · decide +kernel
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Evaluate all phase pairs and both deletion positions in the kernel.
theorem positive_31 : Boundary (2 / 25) 31 := by
  apply sample (b := 4) (a := 101) (u := 396) (v := 1369) (d := 14) (e := 17)
    (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  · decide +kernel
  decide +kernel

end TDCSG.Smoothing.DriftBands

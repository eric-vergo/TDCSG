/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.BlockProjection
public import TDCSG.Walls.StarLowerAffine
public import Mathlib.Data.Set.Card.Arithmetic
import TDCSG.Walls.FiniteErrors

/-!
# Ordered pair orbits split into five fixed displacements
-/

@[expose] public section

open Set TDCSG.CriticalRadius

namespace TDCSG.Five.Label

/-- Ordered pairs reached by one common word of length at most `M`. -/
def pairWordBall (r : ℝ) (p q : ℂ) (M : ℕ) : Set (ℂ × ℂ) :=
  {y | ∃ w : List Letter, w.length ≤ M ∧ applyWord 5 r w p = y.1 ∧ applyWord 5 r w q = y.2}

/-- First coordinates of the ordered orbit with prescribed displacement. -/
def pairSlice (r : ℝ) (p q v : ℂ) (M : ℕ) : Set ℂ :=
  {x | (x, x + v) ∈ pairWordBall r p q M}

variable {r : ℝ} {p q v x y : ℂ} {M : ℕ}

private theorem map_of_slice (hx : x ∈ pairSlice r p q v M) :
    ∃ g : GG 5 5 r r, g.val p = x ∧ g.val q = x + v := by
  obtain ⟨w, -, hw, hw'⟩ := hx
  exact ⟨FiniteErrors.wordPerm _ _ w, by rw [FiniteErrors.wordPerm_apply]; exact hw,
    by rw [FiniteErrors.wordPerm_apply]; exact hw'⟩

theorem norm_le_of_mem_pairSlice (hx : x ∈ pairSlice r p q v M) :
    ‖x‖ ≤ max ‖p‖ (1 + r) := by
  obtain ⟨g, rfl, -⟩ := map_of_slice hx
  exact norm_le_orbit_bound g p

/-- A common unrestricted word yields a single phase controlling both
the orientation of the segment and the affine lift of the first point. -/
theorem SameStabilizer.affine_of_mem_pairWordBall (h : SameStabilizer r p q)
    (hx : (x, y) ∈ pairWordBall r p q M) :
    ∃ d : Fin 5, ∃ a : Label, x = dir d * p + proj a ∧
      ‖internal a‖ ≤ longChord * (M : ℝ) ∧ y = x + dir d * (q - p) := by
  obtain ⟨w, hw, hp, hq⟩ := hx
  obtain ⟨t, ht, hp', hq'⟩ := h.exists_common_globalWord w
  obtain ⟨d, a, _, he, -, ha⟩ := globalWord_affine_bound t
  have hx' : x = dir d * p + proj a := (hp'.trans hp).symm.trans (he _)
  have hy' : y = dir d * q + proj a := (hq'.trans hq).symm.trans (he _)
  refine ⟨d, a, hx', ha.trans ?_, by rw [hx', hy']; ring⟩
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht.trans hw) longChord_pos.le

/-- On each fixed orientation, a single real coordinate controls short distances. -/
theorem SameStabilizer.pairSlice_projection (h : SameStabilizer r p q) (hv : v ≠ 0) :
    ∃ D > (0 : ℝ), ∃ C > (0 : ℝ), ∀ M, ∀ x ∈ pairSlice r p q v M, ∀ y ∈ pairSlice r p q v M,
      ‖x - y‖ < D → ‖x - y‖ ≤ C * |((x - y) / v).im| := by
  obtain ⟨D, hD, C, hC, hproj⟩ := chord_projection r hv
  refine ⟨D, hD, C, hC, fun M x hx y hy ↦ ?_⟩
  obtain ⟨g, hx, hx'⟩ := map_of_slice hx
  obtain ⟨f, hy, hy'⟩ := map_of_slice hy
  have hs := h.map g
  rw [hx, hx'] at hs
  refine hproj x y hs ⟨f * g⁻¹, ?_, ?_⟩
  · change f.val (g.val.symm x) = y
    rw [← hx, Equiv.symm_apply_apply, hy]
  · change f.val (g.val.symm (x + v)) = y + v
    rw [← hx', Equiv.symm_apply_apply, hy']

/-- Five linear bounds on the fixed-displacement slices combine into a
linear bound on the ball of ordered pairs. -/
theorem SameStabilizer.linear_growth_of_slices (h : SameStabilizer r p q)
    (hb : ∀ d : Fin 5, ∃ K : ℕ, ∀ M, (pairSlice r p q (dir d * (q - p)) M).Finite ∧
      (pairSlice r p q (dir d * (q - p)) M).ncard ≤ K * (M + 1)) :
    ∃ K : ℕ, ∀ M, (pairWordBall r p q M).Finite ∧ (pairWordBall r p q M).ncard ≤ K * (M + 1) := by
  choose K hK using hb
  refine ⟨∑ d, K d, fun M ↦ ?_⟩
  let S (d : Fin 5) := (fun x ↦ (x, x + dir d * (q - p))) ''
    pairSlice r p q (dir d * (q - p)) M
  have hsub : pairWordBall r p q M ⊆ ⋃ d, S d := by
    rintro ⟨x, y⟩ hx
    obtain ⟨d, _, -, -, rfl⟩ := h.affine_of_mem_pairWordBall hx
    exact mem_iUnion.mpr ⟨d, x, hx, rfl⟩
  have hf : (⋃ d, S d).Finite := finite_iUnion fun d ↦ (hK d M).1.image _
  refine ⟨hf.subset hsub, (ncard_le_ncard hsub hf).trans ?_⟩
  rw [Finset.sum_mul]
  exact (ncard_iUnion_le_of_fintype S).trans (Finset.sum_le_sum fun d _ ↦
    (ncard_image_le (hK d M).1).trans (hK d M).2)

end TDCSG.Five.Label

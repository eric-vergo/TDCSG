/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PairGeneralRim
import TDCSG.CriticalRadius.QuarticCosets
import TDCSG.CriticalRadius.StrictOrbit

/-!
# A common word on two different branches

Split a pair at the left rim, then apply a fixed sequence of pairs of
turns about opposite centres. The resulting word acts with two different
slopes on neighbourhoods of the two sites, sending both sufficiently
far into the interior.
-/

public section

open Set Filter Metric Equiv TDCSG.CriticalRadius
open scoped Topology

namespace TDCSG.Supercritical.PairFrame

variable {n k : ℕ} {r T : ℝ} {v e : ℂ}

private theorem turn_word (hn : n ≠ 0) (r : ℝ) {c : ℂ}
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) {z : ℂ} (hz : z ^ n = 1) :
    ∃ g : GG n n r r, (∀ x : ℂ, ‖x - c‖ ≤ r → g.val x = c + z * (x - c)) ∧
      ∀ x : ℂ, r < ‖x - c‖ → g.val x = x := by
  let : NeZero n := ⟨hn⟩
  obtain ⟨j, _, rfl⟩ := (isPrimitiveRoot_factor hn).eq_pow_of_pow_eq_one hz
  refine ⟨⟨diskPerm n c r ^ j, pow_mem (diskPerm_mem_GG_of_mem_centers hc) j⟩, ?_, ?_⟩
  · intro x hx
    have hm : x ∈ closedBall c r := mem_closedBall.mpr (by rwa [dist_eq_norm])
    rw [Perm.coe_pow, show ⇑(diskPerm n c r) = diskRotation n c r from rfl,
      iterate_diskRotation_of_mem hm, iterate_rotation]
    rfl
  · intro x hx
    have hm : x ∉ closedBall c r := by rwa [mem_closedBall, dist_eq_norm, not_le]
    rw [Perm.coe_pow, show ⇑(diskPerm n c r) = diskRotation n c r from rfl,
      iterate_diskRotation_of_notMem hm]

private theorem shift_step (hn : n ≠ 0) (r : ℝ) (he : (-e) ^ n = 1) :
    ∃ g : GG n n r r, ∀ x : ℂ, ‖x - 1‖ ≤ r → ‖x - 1 - 2 * e‖ ≤ r →
      g.val x = x - displacement e := by
  obtain ⟨R, hR, _⟩ := turn_word hn r (c := rightCenter) (by simp)
    (show ((-e)⁻¹) ^ n = 1 by rw [inv_pow, he, inv_one])
  obtain ⟨L, hL, _⟩ := turn_word hn r (c := leftCenter) (by simp) he
  have hnorm := Complex.norm_eq_one_of_pow_eq_one he hn
  have h0 : -e ≠ 0 := norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)
  refine ⟨L * R, fun x hx hx' ↦ ?_⟩
  have ht : -e * (R.val x - leftCenter) = x - 1 - 2 * e := by
    rw [hR x hx, leftCenter, rightCenter, mul_sub, mul_add, ← mul_assoc (-e) (-e)⁻¹,
      mul_inv_cancel₀ h0]
    ring
  have hm : ‖R.val x - leftCenter‖ ≤ r := by
    rw [← one_mul ‖_‖, ← hnorm, ← norm_mul, ht]
    exact hx'
  change L.val (R.val x) = _
  rw [hL _ hm, ht, leftCenter, displacement]
  ring

/-- All sites passing the same finite list of tests undergo the same translation. -/
theorem shift_corridor (hn : n ≠ 0) (r T : ℝ) (k : ℕ) (he : (-e) ^ n = 1) :
    ∃ g : GG n n r r, ∀ x, Corridor r T k e x → g.val x = x - k * displacement e := by
  obtain ⟨g, hg⟩ := shift_step hn r he
  refine ⟨g ^ k, fun x hx ↦ ?_⟩
  suffices ∀ j ≤ k, (g ^ j).val x = x - j * displacement e from this k le_rfl
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨h₁, h₂⟩ := hx.1 ⟨j, hj⟩
    rw [pow_succ', Subgroup.coe_mul, Perm.mul_apply, ih (by omega), hg _ h₁.le h₂.le,
      Nat.cast_succ]
    ring

private theorem corridor_near {x : ℂ} (h : Corridor r T k e x) (z : ℂ) :
    ∀ᶠ t in 𝓝 (0 : ℂ), Corridor r T k e (x + z * t) := by
  have hc : Tendsto (fun t : ℂ ↦ x + z * t) (𝓝 0) (𝓝 x) := by
    simpa using (show ContinuousAt (fun t : ℂ ↦ x + z * t) 0 by fun_prop).tendsto
  exact hc.eventually ((isOpen_corridor r T k e).eventually_mem h)

/-- One fixed word splits the two motions throughout an open neighbourhood. -/
theorem exists_pair_general_word (hn : Admissible n n) (hk : 4 * (superRadius n n + 10) ≤ k)
    (hr : 100 * (k + 1 : ℝ) ≤ r) (hv : v ≠ 0) (hd : 2 * ‖v‖ ≤ r + 2) :
    ∃ (u w ζ X Z : ℂ) (g : GG n n r r), u ^ n = 1 ∧ ζ ^ n = 1 ∧ ζ ≠ 1 ∧
      ‖w - 1‖ < r - ‖v‖ ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), ‖X + t‖ < r - (superRadius n n + 1) ∧
        ‖Z + ζ * t‖ < r - (superRadius n n + 1) ∧
        g.val (w + t + u * v) = X + t ∧ g.val (w + t - u * v) = Z + ζ * t := by
  obtain ⟨u, w, ζ, e, hu, hz, hne, he, hw, hx, hy, hx', hz'⟩ :=
    exists_general_rim hn hk hr hv hd
  have hn' : n ≠ 0 := by linarith [hn.left_le]
  obtain ⟨L, hL, hL'⟩ := turn_word hn' r (c := leftCenter) (by simp) hz
  obtain ⟨D, hD⟩ := shift_corridor hn' r (superRadius n n) k he
  let x := w + u * v
  let y := w - u * v
  let z := -1 + ζ * (y + 1)
  let d := (k : ℂ) * displacement e
  have hx₀ : ∀ᶠ t in 𝓝 (0 : ℂ), r < ‖x + t - leftCenter‖ :=
    continuousAt_const.eventually_lt (by fun_prop)
      (by simpa [leftCenter, x] using hx)
  have hy₀ : ∀ᶠ t in 𝓝 (0 : ℂ), ‖y + t - leftCenter‖ < r :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
      (by simpa [leftCenter, y] using hy)
  refine ⟨u, w, ζ, x - d, z - d, D * L, hu, hz, hne, hw, ?_⟩
  filter_upwards [hx₀, hy₀, corridor_near hx' 1, corridor_near hz' ζ] with t htx hty hX hZ
  rw [one_mul] at hX
  have hY : L.val (y + t) = z + ζ * t := by
    rw [hL _ hty.le, leftCenter]
    unfold z
    ring
  rw [add_right_comm w t, add_sub_right_comm w t, sub_add_eq_add_sub x d,
    sub_add_eq_add_sub z d, Subgroup.coe_mul, Perm.mul_apply, Perm.mul_apply,
    hL' _ htx, hY, hD _ hX, hD _ hZ]
  exact ⟨hX.2, hZ.2, rfl, rfl⟩

/-- A split pair and its interior images at an explicit large radius,
uniformly over small common perturbations of its initial midpoint. -/
theorem exists_pair_general (hn : Admissible n n)
    (hr : 100 * ((⌈4 * (superRadius n n + 10)⌉₊ : ℝ) + 1) ≤ r)
    (hv : v ≠ 0) (hd : 2 * ‖v‖ ≤ r + 2) :
    ∃ u w ζ X Z : ℂ, u ^ n = 1 ∧ ζ ^ n = 1 ∧ ζ ≠ 1 ∧ ‖w - 1‖ < r - ‖v‖ ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), ‖X + t‖ < r - (superRadius n n + 1) ∧
        ‖Z + ζ * t‖ < r - (superRadius n n + 1) ∧
        ∃ g : GG n n r r, g.val (w + t + u * v) = X + t ∧ g.val (w + t - u * v) = Z + ζ * t := by
  obtain ⟨u, w, ζ, X, Z, g, hu, hz, hne, hw, he⟩ :=
    exists_pair_general_word hn (Nat.le_ceil _) hr hv hd
  refine ⟨u, w, ζ, X, Z, hu, hz, hne, hw, ?_⟩
  exact he.mono fun _ h ↦ ⟨h.1, h.2.1, g, h.2.2⟩

end TDCSG.Supercritical.PairFrame

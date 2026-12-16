/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.GrowthGridDirections
import TDCSG.Supercritical.Translations
import TDCSG.CriticalRadius.StrictOrbit

/-! # Quadratic growth from the orbit of zero at large common radius -/

public section

open Complex
open scoped Real

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.GrowthGrid

variable {m n N w k : ℕ} {r : ℝ} {u v : ℂ}

/-- Both signs of the step are legal wherever the radial margin is available. -/
private structure Step (m n : ℕ) (r : ℝ) (u : ℂ) : Prop where
  bound : ‖u‖ ≤ 8
  move : ∀ z : ℂ, ‖z‖ + 20 ≤ r →
    z + u ∈ orbit m n r r z ∧ z - u ∈ orbit m n r r z

private theorem Step.neg (h : Step m n r u) : Step m n r (-u) where
  bound := by rw [norm_neg]; exact h.bound
  move z hz := by simpa [sub_eq_add_neg] using (h.move z hz).symm

private theorem Step.orient (h : Step m n r u) :
    ∃ a : ℂ, Step m n r a ∧ 0 ≤ a.re ∧ (a = u ∨ a = -u) := by
  rcases le_total 0 u.re with hu | hu
  · exact ⟨u, h, hu, Or.inl rfl⟩
  · exact ⟨-u, h.neg, by simpa, Or.inr rfl⟩

private theorem Step.repeat_mem (h : Step m n r u) {z : ℂ}
    (hz : z ∈ orbit m n r r 0) (j : ℕ) (hj : ‖z‖ + j * (8 : ℝ) + 20 ≤ r) :
    z + j • u ∈ orbit m n r r 0 := by
  induction j with
  | zero => simpa
  | succ j ih =>
    push_cast at hj
    have hp := ih (by linarith)
    have hb : ‖z + j • u‖ + 20 ≤ r := by
      have hu : ‖j • u‖ ≤ j * (8 : ℝ) := norm_nsmul_le.trans (by gcongr; exact h.bound)
      linarith [norm_add_le z (j • u)]
    rw [succ_nsmul, ← add_assoc]
    exact (CriticalRadius.orbit_eq_of_mem hp) ▸ (h.move _ hb).1

private theorem point_mem (hu : Step m n r u) (hv : Step m n r v)
    (hr : 16 * (N : ℝ) + 20 ≤ r) {p : ℕ × ℕ} (hp : p ∈ box N) :
    point u v p ∈ orbit m n r r 0 := by
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
  have ha' : (p.1 : ℝ) ≤ N := Nat.cast_le.mpr (Finset.mem_Icc.mp ha).2
  have hb' : (p.2 : ℝ) ≤ N := Nat.cast_le.mpr (Finset.mem_Icc.mp hb).2
  have hz : p.1 • u ∈ orbit m n r r 0 := by
    simpa using hu.repeat_mem (mem_orbit_self m n r r 0) p.1 (by rw [norm_zero]; linarith)
  apply hv.repeat_mem hz
  have ht : ‖p.1 • u‖ ≤ p.1 * (8 : ℝ) := norm_nsmul_le.trans (by gcongr; exact hu.bound)
  linarith

private theorem root_nonreal {l : ℕ} (hl : 3 ≤ l) :
    (exp (-(2 * π * I / l))).im ≠ 0 := by
  have hh : (2 : ℝ) < l := by exact_mod_cast (show 2 < l by omega)
  have ht : 0 < (l : ℝ) := by linarith
  have hp := Real.sin_pos_of_pos_of_lt_pi (show 0 < 2 * π / l by positivity)
    ((div_lt_iff₀ ht).mpr (by nlinarith [Real.pi_pos]))
  rw [exp_im]
  refine mul_ne_zero (Real.exp_pos _).ne' ?_
  rw [neg_im, ← ofReal_natCast, div_ofReal_im, mul_I_im, ← ofReal_ofNat, ← ofReal_mul,
    ofReal_re, Real.sin_neg]
  exact neg_ne_zero.mpr hp.ne'

private theorem independent {t : ℂ} (ht : t.im ≠ 0) (hu : u ≠ 0) :
    u.re * (t * u).im - u.im * (t * u).re ≠ 0 := by
  have hd : u.re * (t * u).im - u.im * (t * u).re = t.im * normSq u := by
    rw [mul_re, mul_im, normSq_apply]
    ring
  rw [hd]
  exact mul_ne_zero ht (normSq_pos.mpr hu).ne'

private theorem oriented_bank (hu : Step m n r u) (hv : Step m n r v)
    (hd : u.re * v.im - u.im * v.re ≠ 0) (hr : 16 * (N : ℝ) + 20 ≤ r)
    (hw : 0 < w) (hc : 8 * w ≤ N ^ 2) : Bank (orbit m n r r 0) w := by
  obtain ⟨a, ha, ha', hau⟩ := hu.orient
  obtain ⟨b, hb, hb', hbv⟩ := hv.orient
  refine bank_of_box ha' hb' ?_ (fun p hp ↦ ⟨point_mem ha hb hr hp, ?_⟩) hw hc
  · rcases hau with rfl | rfl <;> rcases hbv with rfl | rfl
    · exact hd
    all_goals
      simp only [neg_re, neg_im]
      intro he
      apply hd
      linarith
  · simpa [point, add_comm] using point_mem ha.neg hb.neg hr hp

/-- A bank chosen before the switch order or the initial mask. -/
theorem bank (hm : 2 ≤ m) (hn : 2 ≤ n) (hl : 3 ≤ m.lcm n)
    (hr : 16 * (N : ℝ) + 20 ≤ r) (hw : 0 < w) (hc : 8 * w ≤ N ^ 2) :
    Bank (orbit m n r r 0) w := by
  obtain ⟨u, hu, hb, hs⟩ := Supercritical.exists_local_translations_of_two_le hm hn
  let t := exp (-(2 * π * I / m.lcm n))
  have h₁ : Step m n r u :=
    ⟨hb, fun _ hz ↦ by simpa only [pow_zero, one_mul] using hs 0 hz⟩
  have h₂ : Step m n r (t * u) := by
    refine ⟨?_, fun _ hz ↦ by simpa only [pow_one] using hs 1 hz⟩
    rw [norm_mul, norm_exp_rotationAngle, one_mul]
    exact hb
  exact oriented_bank h₁ h₂ (independent (root_nonreal hl) hu) hr hw hc

/-- The minimum width suffices with the same origin for every pair of orders except
two half turns. The radius grows linearly in the side of the coefficient square. -/
theorem fits (hm : 2 ≤ m) (hn : 2 ≤ n) (hl : 3 ≤ m.lcm n)
    (hr : 16 * (N : ℝ) + 20 ≤ r) (hk : 2 ≤ k) (hc : 16 * k ≤ N ^ 2) :
    Fits (orbit m n r r 0) (2 * k) k :=
  (bank hm hn hl hr (w := 2 * k) (by omega) (by omega)).fits (by omega) le_rfl

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.GrowthGrid

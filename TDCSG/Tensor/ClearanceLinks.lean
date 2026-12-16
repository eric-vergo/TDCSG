/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.ClearanceGeometry

/-! # Oriented links and angular gaps -/

@[expose] public noncomputable section

open Set TDCSG.Tiling TDCSG.Tiling.Distance
open Real

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Clearance

variable {m k : ℕ} {z : Fin m × Site → ℂ} {S : Set ℂ} {ε : ℝ}

/-- The selected endpoint on each of the two links of a bit. -/
abbrev Selection (m : ℕ) := Fin m × Bool → Bool

def word (p : Selection m) : Word m := fun j ↦ p (j, true) ^^ p (j, false)

def flip (p : Selection m) : Selection m := fun l ↦ !p l

@[simp] theorem word_flip (p : Selection m) : word (flip p) = word p := by
  funext j
  exact (show ∀ a b : Bool, ((!a) ^^ (!b)) = (a ^^ b) by decide) _ _

def point (z : Fin m × Site → ℂ) (p : Selection m) (l : Fin m × Bool) : ℂ :=
  z (l.1, l.2, p l)

/-- The offset is forgotten only after bounding each projected displacement. -/
def Orients (z : Fin m × Site → ℂ) (θ : ℝ) (p : Selection m) (ε : ℝ) : Prop :=
  ∀ l, 2 * ε ≤ proj θ (point z p l - point z (flip p) l)

variable {p q : Selection m} {θ φ : ℝ} {R : ℝ} {c : ℂ}

private theorem Orients.negate (h : Orients z θ p ε)
    (ha : ∀ x, proj φ x = -proj θ x) : Orients z φ (flip p) ε := by
  have he : flip (flip p) = p := by ext; simp [flip]
  intro l
  rw [ha, he, proj_sub]
  have := h l
  rw [proj_sub] at this
  linarith

theorem Orients.half_turn (h : Orients z θ p ε) : Orients z (θ + π) (flip p) ε := by
  apply h.negate
  intro x
  simp only [proj, cos_add_pi, sin_add_pi]
  ring

theorem Witness.selection {h : ℝ} {w b : Word m} (hw : Witness z θ h w b ε) :
    ∃ α ∈ Ico 0 π, ∃ p : Selection m, word p = w ∧ Orients z α p ε := by
  let p : Selection m := fun l ↦ (l.2 && w l.1) ^^ b l.1
  have hp : word p = w := by
    funext j
    simp [word, p]
  have ho : Orients z θ p ε := by
    intro l
    have hy := (hw (l.1, l.2, p l)).1 ((mem_oriented ..).mpr rfl)
    have hx := (hw (l.1, l.2, flip p l)).2 (by rw [mem_oriented]; exact Bool.not_ne_self _)
    rw [proj_sub, point, point]
    linarith
  obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ico (show 0 < 2 * π by positivity) θ 0
  rw [zsmul_eq_mul, zero_add] at hn
  let a := θ - n * (2 * π)
  have ha : Orients z a p ε := by
    intro l
    simpa only [proj, a, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi] using ho l
  by_cases hlt : a < π
  · exact ⟨a, ⟨hn.1, hlt⟩, p, hp, ha⟩
  have hu : a < 2 * π := hn.2
  refine ⟨a - π, ⟨by linarith, by linarith⟩, flip p, by rw [word_flip, hp], ha.negate ?_⟩
  intro x
  simp only [proj, cos_sub_pi, sin_sub_pi]
  ring

private theorem Orients.change (hz : ∀ a, z a ∈ Metric.closedBall c R)
    (he : 0 < ε) (hp : Orients z θ p ε) (hq : Orients z φ q ε)
    (hg : φ - θ ∈ Icc 0 π) {l : Fin m × Bool} (hl : p l ≠ q l) :
    ε ≤ R * sin ((φ - θ) / 2) ∧ (R * sin ((φ - θ) / 2) ≤ ε →
      proj ((φ + θ) / 2 + π / 2) (point z q l - c) = R) := by
  have heq : ∀ a b : Bool, a ≠ b → (!a) = b := by decide
  apply reversed he (hz (l.1, l.2, q l)) (hz (l.1, l.2, p l)) hg
  · simpa only [point, flip, heq _ _ hl] using hp l
  · simpa only [point, flip, heq _ _ hl.symm] using hq l

/-- A gap smaller than twice the target angle is impossible. At equality,
injectivity allows at most one link to change its selected endpoint. -/
theorem gap {δ : ℝ} (hz : ∀ a, z a ∈ Metric.closedBall c R) (hi : Function.Injective z)
    (hR : 0 < R) (he : 0 < ε) (hp : Orients z θ p ε) (hq : Orients z φ q ε)
    (hw : word p ≠ word q) (hg : φ - θ ∈ Icc 0 π)
    (hd : δ ≤ π / 2) (hl : R * sin δ ≤ ε) :
    2 * δ ≤ φ - θ ∧ (2 * δ = φ - θ →
      ∀ i j, p i ≠ q i → p j ≠ q j → i = j) := by
  obtain ⟨l, hne⟩ := Function.ne_iff.mp (show p ≠ q from fun h ↦ hw (congrArg word h))
  constructor
  · by_contra! h
    have hs := sin_lt_sin_of_lt_of_le_pi_div_two
      (show -(π / 2) ≤ (φ - θ) / 2 by linarith [hg.1, pi_pos]) hd (by linarith)
    exact (mul_lt_mul_of_pos_left hs hR).not_ge
      (hl.trans (Orients.change hz he hp hq hg hne).1)
  intro h i j hi' hj'
  have hu : R * sin ((φ - θ) / 2) ≤ ε := by rwa [show (φ - θ) / 2 = δ by linarith]
  have hext := extreme_unique hR (hz _) (hz _)
    ((Orients.change hz he hp hq hg hi').2 hu) ((Orients.change hz he hp hq hg hj').2 hu)
  have hij := hi hext
  exact Prod.ext (Prod.mk.inj hij).1 (Prod.mk.inj (Prod.mk.inj hij).2).1

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Clearance

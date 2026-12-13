/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PairedChordCheck

/-!
# Three words for a controlled return

On the moving sheet the chord itinerary is either 31, 313 or 323.
On the opposite sheet the same list of letters acts as the identity
throughout the closed window, independently of the moving parameter.
-/

@[expose] public section

open Set
open scoped goldenRatio

namespace TDCSG.Five.Label.PairedChord

open Suspension

local notation "R" => criticalRadius 5

private def first : List Letter :=
  [.bInv, .a, .b, .aInv, .aInv, .bInv, .aInv, .bInv]

private def second : List Letter :=
  [.a, .b, .a, .a, .bInv, .aInv, .b, .b]

private def third : List Letter :=
  [.a, .b, .a, .bInv, .aInv, .bInv]

private def wrap (w : List Letter) : List Letter := [.b, .b] ++ w ++ [.bInv, .bInv]

/-- A bound and two exact segment certificates for one branch. -/
private def certified (w : List Letter) (p q a b i j : ℤ) : Bool :=
  decide (w.length ≤ 24) &&
  check (site 1 (p + i) (q + j)) (site 1 (a + i) (b + j)) w (site 1 p q) (site 1 a b) &&
  check (site (-1) (3 + 0) (-2 + 0)) (site (-1) (7 + 0) (-4 + 0)) w
    (site (-1) 3 (-2)) (site (-1) 7 (-4))

private theorem short_check :
    certified (wrap (third ++ first)) 3 (-2) 13 (-8) (-6) 4 = true := by
  decide +kernel

private theorem long_left_check :
    certified (wrap (third ++ first ++ third)) 13 (-8) 5 (-3) (-10) 6 = true := by
  decide +kernel

private theorem long_right_check :
    certified (wrap (third ++ second ++ third)) 5 (-3) 7 (-4) (-10) 6 = true := by
  decide +kernel

/-- One bounded word advances the first coordinate and fixes the full opposite sheet window. -/
def Advances (t t' : ℝ) : Prop :=
  ∃ w : List Letter, w.length ≤ 24 ∧
    (∀ u ∈ Icc (3 - 2 * φ) (7 - 4 * φ), applyWord 5 R w (-sheet 2 u) = -sheet 2 u) ∧
    applyWord 5 R w (sheet 2 t) = sheet 2 t'

private theorem advances_of_certified {w : List Letter} {p q a b i j : ℤ}
    (h : certified w p q a b i j = true)
    (hlt : (p + q * φ : ℝ) < a + b * φ) {t : ℝ} (ht : t ∈ Icc (p + q * φ) (a + b * φ)) :
    Advances t (t + (i + j * φ)) := by
  simp only [certified, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨w, h.1.1, fun u hu ↦ ?_, by simpa using apply_of_check h.1.2 hlt ht⟩
  have he := apply_of_check (i := 0) (j := 0) h.2
    (by push_cast; linarith [Real.goldenRatio_lt_two]) (t := u)
    (by push_cast; constructor <;> linarith [hu.1, hu.2])
  simpa using he

private theorem phi_bounds : 8 / 5 < φ ∧ φ < 5 / 3 := by
  have h := Real.one_lt_goldenRatio
  constructor <;> by_contra! hn
  · nlinarith [Real.goldenRatio_sq, mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ φ + 8 / 5 - 1 by linarith)]
  · nlinarith [Real.goldenRatio_sq, mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ φ + 5 / 3 - 1 by linarith)]

/-- The normalized phase in the return interval. -/
noncomputable def window (x : ℝ) : ℝ := 3 - 2 * φ + (4 - 2 * φ) * x

theorem window_mem {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    window x ∈ Ico (3 - 2 * φ) (7 - 4 * φ) := by
  have h : 0 < 4 - 2 * φ := by linarith [phi_bounds.2]
  unfold window
  exact ⟨le_add_of_nonneg_right (mul_nonneg h.le hx.1),
    by linarith [mul_lt_mul_of_pos_left hx.2 h]⟩

theorem window_chord {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    window x ∈ Ico (-1 : ℝ) 1 := by
  obtain ⟨h, h'⟩ := window_mem hx
  exact ⟨by linarith [phi_bounds.2], by linarith [phi_bounds.1]⟩

/-- On the return interval the normalized rotation number is again `φ - 1`. -/
theorem advances {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    Advances (window x) (window (Int.fract (x + (φ - 1)))) := by
  obtain ⟨hlo, hhi⟩ := window_mem hx
  have hd : window (x + (φ - 1)) = window x + (-6 + 4 * φ) := by
    unfold window
    linear_combination -2 * Real.goldenRatio_sq
  have h := phi_bounds
  rcases lt_or_ge (x + (φ - 1)) 1 with hs | hs
  · rw [Int.fract_eq_self.mpr ⟨by linarith [hx.1, h.1], hs⟩, hd]
    have hu : window x < 13 - 8 * φ := by
      linarith [(window_mem (x := x + (φ - 1)) ⟨by linarith [hx.1, h.1], hs⟩).2]
    have he := advances_of_certified short_check (by push_cast; linarith [h.2])
      (t := window x) (by push_cast; constructor <;> linarith)
    push_cast at he
    exact he
  · have hf : Int.fract (x + (φ - 1)) = x + (φ - 1) - 1 := by
      rw [Int.fract, Int.floor_eq_iff.mpr (show (↑(1 : ℤ) : ℝ) ≤ x + (φ - 1) ∧
        x + (φ - 1) < (↑(1 : ℤ) : ℝ) + 1 by push_cast; exact ⟨hs, by linarith [hx.2, h.2]⟩)]
      simp
    have hw : window (Int.fract (x + (φ - 1))) = window x + (-10 + 6 * φ) := by
      rw [hf]
      unfold window at hd ⊢
      linarith
    have hl : 13 - 8 * φ ≤ window x := by
      linarith [(window_mem ⟨Int.fract_nonneg (x + (φ - 1)), Int.fract_lt_one _⟩).1]
    rw [hw]
    rcases le_or_gt (window x) (5 - 3 * φ) with hu | hu
    · have he := advances_of_certified long_left_check (by push_cast; linarith [h.1])
        (t := window x) (by push_cast; constructor <;> linarith)
      push_cast at he
      exact he
    · have he := advances_of_certified long_right_check (by push_cast; linarith [h.2])
        (t := window x) (by push_cast; constructor <;> linarith)
      push_cast at he
      exact he

end TDCSG.Five.Label.PairedChord

end

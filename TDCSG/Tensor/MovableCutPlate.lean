/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.MovableCutSweep
public import TDCSG.Tensor.FiniteSwitch

/-! # Thirty-two successive exchanges on the finite fivefold orbit -/

@[expose] public section

open TDCSG.Five
open scoped Real goldenRatio

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.FiniteSwitch

/-- Each pair gives indices in `routes`. Negate the second endpoint only. -/
def links : Fin 32 → Fin 35 × Fin 35 :=
  ![(34, 2), (0, 26), (1, 3), (2, 5), (3, 4), (26, 29), (4, 7), (6, 6),
    (5, 8), (7, 9), (8, 28), (27, 27), (28, 10), (9, 11), (10, 12), (11, 16),
    (12, 13), (29, 14), (13, 15), (14, 31), (15, 32), (30, 30), (16, 17), (17, 18),
    (18, 19), (19, 20), (20, 21), (21, 33), (22, 22), (23, 23), (24, 24), (25, 25)]

/-- Triples `(a,b,c)` for the tests `2a Re(z) + b Im(z)/Im(ζ) > c`. -/
def lines : Fin 32 → ℤ × ℤ × ℤ :=
  ![(3, 1, -2), (6, 5, -3), (2, 2, -1), (11, 14, -5), (5, 8, -3), (4, 7, -2),
    (5, 10, -3), (3, 7, -2), (2, 7, -1), (3, 12, -2), (3, 14, -2), (3, 16, -1),
    (3, 19, -1), (2, 15, -2), (1, 9, -1), (1, 15, -3), (1, 47, -8), (-1, 47, -8),
    (-1, 15, -3), (-1, 9, -1), (-2, 15, -2), (-3, 19, -1), (-2, 10, -1),
    (-4, 16, -1), (-3, 10, -1), (-8, 23, -1), (-3, 7, -1), (-4, 8, -1),
    (-3, 5, -1), (-3, 4, 0), (-1, 1, 0), (-3, 2, 0)]

/-- The right-hand or vertical endpoint at one zero-based route index. -/
def representative (i : Fin 35) : Cyc :=
  representatives.get (i.cast (by decide : 35 = representatives.length))

/-- The ordered links in cyclotomic coordinates. -/
def linkSite (x : Fin 32 × Bool) : Cyc :=
  if x.2 then zero - representative (links x.1).2
  else representative (links x.1).1

def lineTest (a b c : ℤ) (x : Cyc) : Bool :=
  positive (a * (2 * x.c0 - x.c1) + b * (x.c1 - x.c2 + x.c3) - c)
    (a * (x.c1 - x.c2 - x.c3) + b * (x.c2 - x.c3))

private def check (k i : Fin 32) :=
  let (a, b, c) := lines k
  lineTest a b c (linkSite (i, decide (i < k))) &&
    lineTest a b (-c) (zero - linkSite (i, !decide (i < k)))

private theorem link_right : ∀ i, rightCheck (linkSite (i, false) - linkSite (i, true)) = true := by
  decide +kernel

private theorem passed : ∀ k i, check k i = true := by
  decide +kernel

local notation "ζ" => zeta

theorem lineTest_sound {a b c : ℤ} {x : Cyc} (hb : 0 < b)
    (ht : lineTest a b c x = true) :
    c * (ζ).im / b < x.embed.im + 2 * a * (ζ).im / b * x.embed.re := by
  have h := positive_sound ht
  push_cast at h
  have hsq : (ζ ^ 2).im = (φ - 1) * (ζ).im := by rw [sq, Complex.mul_im, re_zeta]; ring
  have hr : 2 * x.embed.re = 2 * x.c0 - x.c1 + (x.c1 - x.c2 - x.c3 : ℝ) * φ := by
    simp only [Cyc.embed, Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      zero_mul, sub_zero, re_zeta, re_zeta_sq, re_zeta_pow_three]
    ring
  have hi : x.embed.im =
      (x.c1 - x.c2 + x.c3 + (x.c2 - x.c3 : ℝ) * φ) * (ζ).im := by
    simp only [Cyc.embed, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero, zero_add, ← conj_zeta_sq, Complex.conj_im, hsq]
    ring
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  rw [div_mul_eq_mul_div, div_lt_iff₀ hb', add_mul, div_mul_cancel₀ _ hb'.ne', hi]
  linear_combination mul_pos h zeta_im_pos - a * (ζ).im * hr

/-- Each endpoint is reachable at the switch. -/
theorem linkSite_mem (x : Fin 32 × Bool) :
    (linkSite x).embed ∈ orbit 5 5 radius radius 0 := by
  have h (i : Fin 35) : (representative i).embed ∈ orbit 5 5 radius radius 0 :=
    mem_of_representative (List.get_mem _ _)
  unfold linkSite
  split
  · rw [Cyc.embed_sub, embed_zero, zero_sub]
    exact neg_mem (h _)
  · exact h _

/-- The finite certificate checks every endpoint against every line. -/
theorem sweep : Sweep (Cyc.embed ∘ linkSite)
    (fun k ↦ 2 * (lines k).1 * (ζ).im / (lines k).2.1)
    (fun k ↦ (lines k).2.2 * (ζ).im / (lines k).2.1) where
  right i := by
    have h := right_of_check (link_right i)
    rw [Cyc.embed_sub, Complex.sub_re, sub_pos] at h
    exact h
  split k i := by
    have hb : ∀ j, 0 < (lines j).2.1 := by decide
    obtain ⟨h₁, h₂⟩ := (Bool.and_eq_true _ _).mp (passed k i)
    refine ⟨?_, lineTest_sound (hb k) h₁⟩
    have hn := lineTest_sound (hb k) h₂
    simp only [Cyc.embed_sub, embed_zero, zero_sub, Complex.neg_im, Complex.neg_re,
      Int.cast_neg, neg_mul, neg_div, mul_neg, ← neg_add, neg_lt_neg_iff] at hn
    exact hn

end TDCSG.Tensor.CrossingPower.CutSynthesis.FiniteSwitch

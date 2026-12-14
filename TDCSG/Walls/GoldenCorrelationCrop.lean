/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.GoldenCorrelation

/-!
# Ordered pairs in two Penrose crops

A bounded inflation translation sends the entire displacement bin into the
corresponding enlarged bin, while making a controlled change to crop radius.
-/

@[expose] public section

open Set
open scoped goldenRatio

namespace TDCSG.Five.GoldenCorrelation

open Label GoldenPair

/-- Ordered pairs with both ends in the crop and displacement in a closed bin. -/
def cropPairs (X : Set ℂ) (c : ℂ) (L : ℝ) (h : ℂ) (e : ℝ) : Set (ℂ × ℂ) :=
  {p | p.1 ∈ X ∧ p.2 ∈ X ∧ ‖p.1 - c‖ ≤ L ∧ ‖p.2 - c‖ ≤ L ∧ ‖p.2 - p.1 - h‖ ≤ e}

/-- An inclusion under inflation gives an injection of the crop pair bins. -/
theorem encard_cropPairs_le_of_inflate {X : Set ℂ} {a c : ℂ} {F D : ℝ}
    (hF : 0 < F) (hX : ∀ x ∈ X, a + (F : ℂ) * x ∈ X)
    (hD : ‖a + (F : ℂ) * c - c‖ ≤ D) (L : ℝ) (h : ℂ) (e : ℝ) :
    (cropPairs X c L h e).encard ≤
      (cropPairs X c (F * L + D) ((F : ℂ) * h) (F * e)).encard := by
  let f (p : ℂ × ℂ) := (a + (F : ℂ) * p.1, a + (F : ℂ) * p.2)
  have hnorm : ‖(F : ℂ)‖ = F := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hF]
  have hr {x : ℂ} (hx : ‖x - c‖ ≤ L) : ‖a + (F : ℂ) * x - c‖ ≤ F * L + D := by
    rw [show a + (F : ℂ) * x - c = (F : ℂ) * (x - c) + (a + (F : ℂ) * c - c) by ring]
    exact (norm_add_le ..).trans (by rw [norm_mul, hnorm]; gcongr)
  refine encard_le_encard_of_injOn (f := f) ?_ ?_
  · rintro ⟨x, y⟩ ⟨hx, hy, hxc, hyc, hxy⟩
    refine ⟨hX _ hx, hX _ hy, hr hxc, hr hyc, ?_⟩
    change ‖a + (F : ℂ) * y - (a + (F : ℂ) * x) - (F : ℂ) * h‖ ≤ F * e
    rw [show a + (F : ℂ) * y - (a + (F : ℂ) * x) - (F : ℂ) * h =
      (F : ℂ) * (y - x - h) by ring, norm_mul, hnorm]
    gcongr
  · intro p _ q _ hp
    have hne : (F : ℂ) ≠ 0 := by exact_mod_cast hF.ne'
    exact Prod.ext (mul_left_cancel₀ hne (add_left_cancel (congrArg Prod.fst hp)))
      (mul_left_cancel₀ hne (add_left_cancel (congrArg Prod.snd hp)))

private theorem penrose_crop {X : Set ℂ}
    (hX : ∀ t : ℂ, ∃ a : ℂ, ‖a - t‖ ≤ 9 ∧ ∀ x ∈ X, a + (φ : ℂ) ^ 4 * x ∈ X)
    (c : ℂ) (L : ℝ) (h : ℂ) (e : ℝ) :
    (cropPairs X c L h e).encard ≤
      (cropPairs X c (φ ^ 4 * L + 9) ((φ : ℂ) ^ 4 * h) (φ ^ 4 * e)).encard := by
  obtain ⟨a, ha, hA⟩ := hX ((1 - (φ : ℂ) ^ 4) * c)
  have hF : (0 : ℝ) < φ ^ 4 := pow_pos Real.goldenRatio_pos _
  have hcast : ((φ ^ 4 : ℝ) : ℂ) = (φ : ℂ) ^ 4 := Complex.ofReal_pow _ _
  have hB : ∀ x ∈ X, a + ((φ ^ 4 : ℝ) : ℂ) * x ∈ X := by simpa only [hcast] using hA
  have hD : ‖a + ((φ ^ 4 : ℝ) : ℂ) * c - c‖ ≤ 9 := by
    rw [hcast, show a + (φ : ℂ) ^ 4 * c - c = a - (1 - (φ : ℂ) ^ 4) * c by ring]
    exact ha
  simpa only [hcast] using encard_cropPairs_le_of_inflate hF hB hD L h e

/-- The crop injection holds for every closed four-window shift. -/
theorem encard_cropPairs_penroseWindow (u c : ℂ) (L : ℝ) (h : ℂ) (e : ℝ) :
    (cropPairs (penroseWindow u) c L h e).encard ≤
      (cropPairs (penroseWindow u) c (φ ^ 4 * L + 9) ((φ : ℂ) ^ 4 * h) (φ ^ 4 * e)).encard :=
  penrose_crop (inflate_window u) c L h e

/-- The crop injection also holds with the actual one-sided boundary rule. -/
theorem encard_cropPairs_penroseSide (k : ℕ) (c : ℂ) (L : ℝ) (h : ℂ) (e : ℝ) :
    (cropPairs (penroseSide k) c L h e).encard ≤
      (cropPairs (penroseSide k) c (φ ^ 4 * L + 9) ((φ : ℂ) ^ 4 * h) (φ ^ 4 * e)).encard :=
  penrose_crop (inflate_side k) c L h e

end TDCSG.Five.GoldenCorrelation

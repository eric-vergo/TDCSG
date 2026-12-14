/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.PolygonCutInverse
public import Mathlib.Data.Fin.VecNotation

/-!
# Two overlapping triangular hulls

The origin is the centroid of each triangle. Moving it between the two positive classes
changes an unrestricted pair test and preserves every geometric reading.
-/

@[expose] public section

namespace TDCSG.Tensor.PolygonCut.Triangles

noncomputable section

/-- Integer abscissas of the seven marks. -/
def x : Fin 7 → ℤ := ![0, 1, 0, -1, 2, -3, 1]

/-- Integer ordinates of the seven marks. -/
def y : Fin 7 → ℤ := ![0, 0, 1, -1, 1, 2, -3]

/-- The origin and the two triangles. -/
def z (i : Fin 7) : ℂ := ⟨x i, y i⟩

/-- Only the mark at zero changes class. -/
def assign (c : Bool) : Fin 7 → Bool := ![c, false, false, false, true, true, true]

theorem general : General z := by
  constructor
  · have hinj : ∀ i j, x i = x j → y i = y j → i = j := by decide +kernel
    intro i j he
    have hx := congrArg Complex.re he
    have hy := congrArg Complex.im he
    simp only [z] at hx hy
    exact hinj i j (by exact_mod_cast hx) (by exact_mod_cast hy)
  · have h : ∀ i j k, i ≠ j → k ≠ i → k ≠ j →
        (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i) ≠ 0 := by decide +kernel
    intro i j k hij hki hkj
    simp only [turn, z]
    exact_mod_cast h i j k hij hki hkj

private theorem centroid {s : Set (Fin 7)} {i j k : Fin 7} (hi : i ∈ s) (hj : j ∈ s)
    (hk : k ∈ s) (he : (1 / 3 : ℝ) • z i +
      (2 / 3 : ℝ) • ((1 / 2 : ℝ) • z j + (1 / 2 : ℝ) • z k) = z 0) :
    z 0 ∈ convexHull ℝ (z '' s) := by
  have hm (l : Fin 7) (hl : l ∈ s) := subset_convexHull ℝ (z '' s) ⟨l, hl, rfl⟩
  have hc := convex_convexHull ℝ (z '' s)
  rw [← he]
  exact hc (hm i hi) (hc (hm j hj) (hm k hk) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)

theorem inside (c : Bool) :
    z 0 ∈ convexHull ℝ (z '' {i | assign false i = c ∧ i ≠ 0}) := by
  cases c
  · apply centroid (i := 1) (j := 2) (k := 3) (by decide) (by decide) (by decide)
    apply Complex.ext <;> norm_num [z, x, y]
  · apply centroid (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)
    apply Complex.ext <;> norm_num [z, x, y]

/-- The two different partitions agree on every half-plane, even with unequal weights. -/
theorem ambiguity (w : Bool → ℕ) (hw : 0 < w false) :
    observe z (profile (assign false) w) = observe z (profile (assign true) w) ∧
      diff (profile (assign true) w) ∅ 0 1 < diff (profile (assign false) w) ∅ 0 1 :=
  interior_ambiguity (by decide) (by decide) (fun c _ ↦ inside c) (by decide) (by decide) hw

end

end TDCSG.Tensor.PolygonCut.Triangles

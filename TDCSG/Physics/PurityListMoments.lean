/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Three equal radial nodes

A Newton cubic gives ordered equal-weight nodes for moments near those of
the uniform distribution on a centered interval.
-/

@[expose] public section

namespace TDCSG.Physics.PurityList

/-- Three equal weights realize the specified centered first three moments.
The disjoint root intervals keep the nodes strictly inside the band. -/
theorem exists_three_nodes {v s : ℝ} (hvl : 3 / 10 ≤ v) (hvu : v ≤ 2 / 5)
    (hsl : -(1 / 20) ≤ s) (hsu : s ≤ 1 / 20) :
    ∃ x y z : ℝ, -(7 / 8) < x ∧ x < -(1 / 2) ∧ -(1 / 2) < y ∧ y < 1 / 2 ∧
      1 / 2 < z ∧ z < 7 / 8 ∧ x + y + z = 0 ∧
      (x ^ 2 + y ^ 2 + z ^ 2) / 3 = v ∧ (x ^ 3 + y ^ 3 + z ^ 3) / 3 = s := by
  let f (u : ℝ) := u ^ 3 - (3 / 2) * v * u - s
  have hf : Continuous f := by fun_prop
  have hm : f (-(7 / 8)) < 0 := by dsimp [f]; nlinarith
  have hml : 0 < f (-(1 / 2)) := by dsimp [f]; nlinarith
  have hpl : f (1 / 2) < 0 := by dsimp [f]; nlinarith
  have hp : 0 < f (7 / 8) := by dsimp [f]; nlinarith
  have root {a b : ℝ} (hab : a ≤ b) (ha : f a < 0) (hb : 0 < f b) :
      ∃ u, a < u ∧ u < b ∧ f u = 0 := by
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc hab hf.continuousOn ⟨ha.le, hb.le⟩
    exact ⟨u, hu.1.lt_of_ne (by rintro rfl; linarith),
      hu.2.lt_of_ne (by rintro rfl; linarith), he⟩
  obtain ⟨x, hx1, hx2, hx⟩ := root (by norm_num) hm hml
  obtain ⟨z, hz1, hz2, hz⟩ := root (by norm_num) hpl hp
  obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc' (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)
    hf.continuousOn ⟨hpl.le, hml.le⟩
  have hy1 : -(1 / 2) < y := hy.1.lt_of_ne (by rintro rfl; linarith)
  have hy2 : y < 1 / 2 := hy.2.lt_of_ne (by rintro rfl; linarith)
  have hxy : x ≠ y := (hx2.trans hy1).ne
  have hxz : x ≠ z := ((hx2.trans hy1).trans (hy2.trans hz1)).ne
  have hyz : y ≠ z := (hy2.trans hz1).ne
  have hpair {a b : ℝ} (ha : f a = 0) (hb : f b = 0) (hne : a ≠ b) :
      a ^ 2 + a * b + b ^ 2 = (3 / 2) * v := by
    have he : (a - b) * (a ^ 2 + a * b + b ^ 2 - (3 / 2) * v) = 0 :=
      calc
        _ = f a - f b := by dsimp [f]; ring
        _ = 0 := by rw [ha, hb, sub_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne))
  have hexy := hpair hx hy' hxy
  have hexz := hpair hx hz hxz
  have hfactor : (y - z) * (x + y + z) = 0 := by nlinarith only [hexy, hexz]
  have hsum := (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hyz)
  refine ⟨x, y, z, hx1, hx2, hy1, hy2, hz1, hz2, hsum, ?_, ?_⟩
  · rw [show z = -x - y by linarith]
    nlinarith only [hexy]
  · dsimp [f] at hx hy' hz
    nlinarith only [hx, hy', hz, mul_eq_zero_of_right v hsum]

end TDCSG.Physics.PurityList

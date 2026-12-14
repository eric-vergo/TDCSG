/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RimBounds
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# A uniform contraction for all legal paths
-/

@[expose] public section

open Set
open scoped Real

namespace TDCSG.Smoothing.Horseshoe.Rim

noncomputable section

open scoped NNReal

variable {h : ℝ} {p : Path} {x y : ℤ → ℝ}

theorem target_mem (hh : 0 < h) (hs : h ≤ 1 / 100) (hp : Legal p) (hx : Box x) (j : ℤ) :
    target h p x j ∈ Icc (1 / 4 : ℝ) (7 / 4) := by
  obtain ⟨hl, hu⟩ := angle_bounds hh hs (hx j) (hx (j - 1))
  obtain ⟨hl', hu'⟩ := angle_bounds hh hs (hx j) (hx (j + 1))
  unfold target
  rcases hp j with ⟨e, f, g | g⟩ | ⟨e, f, g | g⟩ | ⟨e, f, g⟩ | ⟨e, f, g⟩ <;>
    rw [e, f, g] <;> norm_num <;> constructor <;> linarith

/-- The radial update, before restriction to the closed cube. -/
def update (h : ℝ) (p : Path) (x : ℤ → ℝ) (j : ℤ) := inverse (target h p x j)

theorem update_box (hh : 0 < h) (hs : h ≤ 1 / 100) (hp : Legal p) (hx : Box x) :
    Box (update h p x) :=
  fun j ↦ inverse_mem (target_mem hh hs hp hx j)

/-- The bound applies in the sup metric, even when two neighbours coincide. -/
theorem update_close (hh : 0 < h) (hs : h ≤ 1 / 100) (hp : Legal p) (hx : Box x)
    (hy : Box y) {d : ℝ} (hd : ∀ i, |x i - y i| ≤ d) (j : ℤ) :
    |update h p x j - update h p y j| ≤ d / 18 := by
  refine (inverse_close (target_mem hh hs hp hx j) (target_mem hh hs hp hy j)).trans ?_
  have close (k i : ℤ) :
      |(p k).1 * angle h (x j) (x i) - (p k).1 * angle h (y j) (y i)| ≤ d / 288 := by
    rw [← mul_sub, abs_mul, (hp k).abs_sign, one_mul]
    exact angle_close hh hs (hx j) (hx i) (hy j) (hy i) (hd j) (hd i)
  have ha := abs_le.mp (close j (j - 1))
  have hb := abs_le.mp (close (j + 1) (j + 1))
  unfold target
  rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 8), abs_le]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

private abbrev Cell := Icc (-3 : ℝ) 3
private abbrev Cube := BoundedContinuousFunction ℤ Cell

private def pack (x : ℤ → ℝ) (hx : Box x) : Cube :=
  BoundedContinuousFunction.mkOfDiscrete (fun j ↦ ⟨x j, abs_le.mp (hx j)⟩) 6 fun i j ↦ by
    change dist (x i) (x j) ≤ 6
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith [hx i, hx j])

private def unpack (x : Cube) : ℤ → ℝ := fun j ↦ x j

private theorem unpack_box (x : Cube) : Box (unpack x) :=
  fun j ↦ abs_le.mpr (x j).property

/-- A contraction on the closed cube of radial sequences in the sup metric. -/
theorem unique_fixed {f : (ℤ → ℝ) → ℤ → ℝ} (hb : ∀ x, Box x → Box (f x))
    (hc : ∀ x y, Box x → Box y → ∀ d, (∀ i, |x i - y i| ≤ d) →
      ∀ j, |f x j - f y j| ≤ d / 18) : ∃! x, Box x ∧ f x = x := by
  let : Nonempty Cube := ⟨pack (fun _ ↦ 0) (fun _ ↦ by norm_num)⟩
  let F := fun x : Cube ↦ pack (f (unpack x)) (hb _ (unpack_box x))
  have hF : ContractingWith (1 / 18 : ℝ≥0) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
    intro j
    change dist (f (unpack x) j) (f (unpack y) j) ≤ _
    rw [Real.dist_eq]
    have he (k : ℤ) : |unpack x k - unpack y k| ≤ dist x y := by
      rw [← Real.dist_eq]
      exact BoundedContinuousFunction.dist_coe_le_dist (f := x) (g := y) k
    refine (hc _ _ (unpack_box x) (unpack_box y) _ he j).trans ?_
    norm_num
    exact le_of_eq (by ring)
  let a := hF.fixedPoint F
  refine ⟨unpack a, ⟨unpack_box a, congrArg unpack hF.fixedPoint_isFixedPt.eq⟩, ?_⟩
  rintro y ⟨hy, he⟩
  have hf : Function.IsFixedPt F (pack y hy) := by
    ext j
    exact congrFun he j
  exact congrArg unpack (hF.fixedPoint_unique hf)

/-- Every legal path has exactly one sequence of scaled squared radii. -/
theorem unique_radii (hh : 0 < h) (hs : h ≤ 1 / 100) (hp : Legal p) :
    ∃! x, Box x ∧ ∀ j, turn (x j) = target h p x j := by
  obtain ⟨x, ⟨hx, he⟩, hu⟩ := unique_fixed (f := update h p)
    (fun _ ↦ update_box hh hs hp) (fun _ _ hx hy _ ↦ update_close hh hs hp hx hy)
  refine ⟨x, ⟨hx, fun j ↦ ?_⟩, ?_⟩
  · calc
      turn (x j) = turn (update h p x j) := congrArg turn (congrFun he.symm j)
      _ = _ := turn_inverse (target_mem hh hs hp hx j)
  · rintro y ⟨hy, he'⟩
    exact hu y ⟨hy, funext fun j ↦ by rw [update, ← he', inverse_turn]⟩

end

end TDCSG.Smoothing.Horseshoe.Rim

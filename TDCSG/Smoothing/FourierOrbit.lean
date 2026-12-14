/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.FourierOrbitProfile

/-!
# Exact finite orbits of the two-harmonic logistic profile

Rational coordinate tables certify the finite orbits. The second coordinate is
scaled by `√3` for triangles and left unscaled for squares. The computed edges
are the genuine radial twists at the stated logistic parameters.
-/

@[expose] public section

namespace TDCSG.Smoothing.FourierOrbit

open Set
open scoped Real

/-- A finite orbit specified in rational coordinates with a shared vertical scale.
The active turn is a quarter turn for squares and a third turn otherwise. -/
structure Chart (k : ℕ) where
  /-- True for a quarter turn and false for a third turn. -/
  quarter : Bool
  /-- Squared radius at which the polygon rotates. -/
  active : ℚ
  /-- Squared radius of the fixed circle. -/
  fixed : ℚ
  /-- The horizontal coordinate and unscaled vertical coordinate of each site. -/
  site : Fin k → ℚ × ℚ

namespace Chart

/-- The square of the vertical coordinate scale. -/
def weight (quarter : Bool) : ℚ := if quarter then 1 else 3
/-- The horizontal coordinate of the selected center. -/
def coordinate (right : Bool) : ℚ := if right then 1 else 0

/-- Exact squared distance of a site from the selected center. -/
def radiusSq {k : ℕ} (C : Chart k) (right : Bool) (p : ℚ × ℚ) : ℚ :=
  (p.1 - coordinate right) ^ 2 + weight C.quarter * p.2 ^ 2

/-- The selected complex center. -/
def center (right : Bool) : ℂ := if right then 1 else 0

/-- Convert the chart coordinates into points in the actual complex plane. -/
noncomputable def point {k : ℕ} (C : Chart k) (p : ℚ × ℚ) : ℂ :=
  ⟨p.1, (p.2 : ℝ) * Real.sqrt (weight C.quarter)⟩

/-- The actual complex coordinates of the indexed sites. -/
noncomputable def vertex {k : ℕ} (C : Chart k) (i : Fin k) : ℂ := C.point (C.site i)

/-- The finite set of complex sites specified by a chart. -/
noncomputable def carrier {k : ℕ} (C : Chart k) : Set ℂ := Set.range C.vertex

/-- The rational coordinate calculation for a signed rotation, or a fixed step. -/
def step {k : ℕ} (C : Chart k) (right positive : Bool) (p : ℚ × ℚ) : ℚ × ℚ :=
  if C.radiusSq right p = C.active then
    let cx := coordinate right
    let x := p.1 - cx
    let y := p.2
    let s : ℚ := if positive then 1 else -1
    if C.quarter then (cx - s * y, s * x) else (cx - x / 2 - s * 3 * y / 2, s * x / 2 - y / 2)
  else p

/-- The index reached by a signed step from a site. -/
def next {k : ℕ} (C : Chart k) (right positive : Bool) (i : Fin k) : Fin k :=
  ((List.finRange k).find? fun j ↦ C.site j == C.step right positive (C.site i)).getD i

/-- The sites reached in at most the stated number of steps. -/
def endpoints {k : ℕ} (C : Chart k) (left right : Bool) (i : Fin k) : ℕ → List (Fin k)
  | 0 => [i]
  | m + 1 =>
    let prev := C.endpoints left right i m
    prev ++ prev.map (C.next false left) ++ prev.map (C.next true right)

theorem point_injective {k : ℕ} (C : Chart k) : Function.Injective C.point := by
  intro x y h
  have hw : (0 : ℝ) < weight C.quarter := by cases C.quarter <;> norm_num [weight]
  apply Prod.ext
  · have hr := congrArg Complex.re h
    change (x.1 : ℝ) = (y.1 : ℝ) at hr
    exact_mod_cast hr
  · have hi := congrArg Complex.im h
    change (x.2 : ℝ) * Real.sqrt (weight C.quarter) =
      (y.2 : ℝ) * Real.sqrt (weight C.quarter) at hi
    exact_mod_cast mul_right_cancel₀ (Real.sqrt_pos.2 hw).ne' hi

private theorem norm_point_sub_center {k : ℕ} (C : Chart k) (right : Bool) (p : ℚ × ℚ) :
    ‖C.point p - center right‖ ^ 2 = (C.radiusSq right p : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hw : (0 : ℝ) ≤ weight C.quarter := by cases C.quarter <;> norm_num [weight]
  have hs := Real.sq_sqrt hw
  have hl : (center right).re = coordinate right := by cases right <;> norm_num [center, coordinate]
  have hi : (center right).im = 0 := by cases right <;> norm_num [center]
  simp only [Complex.sub_re, Complex.sub_im, hl, hi, sub_zero, point, radiusSq,
    Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow]
  calc
    _ = ((p.1 : ℝ) - coordinate right) ^ 2 + (p.2 : ℝ) ^ 2 * Real.sqrt (weight C.quarter) ^ 2 :=
      by ring
    _ = _ := by rw [hs]; ring

private theorem phase_re (t : ℝ) : (phase t).re = Real.cos (2 * π * t) := by
  simp [phase, Circle.coe_exp, Complex.exp_re]

private theorem phase_im (t : ℝ) : (phase t).im = Real.sin (2 * π * t) := by
  simp [phase, Circle.coe_exp, Complex.exp_im]

private theorem phase_third_re (positive : Bool) :
    (phase ((if positive then 1 else -1) / 3)).re = -1 / 2 := by
  have hc : Real.cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  rw [phase_re]
  cases positive
  · rw [show 2 * π * ((if false then 1 else -1) / 3) = -(2 * π / 3) by simp; ring,
      Real.cos_neg, hc]
  · rw [show 2 * π * ((if true then 1 else -1) / 3) = 2 * π / 3 by simp; ring, hc]

private theorem phase_third_im (positive : Bool) :
    (phase ((if positive then 1 else -1) / 3)).im =
      (if positive then 1 else -1) * Real.sqrt 3 / 2 := by
  have hs : Real.sin (2 * π / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [phase_im]
  cases positive
  · rw [show 2 * π * ((if false then 1 else -1) / 3) = -(2 * π / 3) by simp; ring,
      Real.sin_neg, hs]
    simp [neg_div]
  · rw [show 2 * π * ((if true then 1 else -1) / 3) = 2 * π / 3 by simp; ring, hs]
    simp

private theorem phase_quarter_re (positive : Bool) :
    (phase ((if positive then 1 else -1) / 4)).re = 0 := by
  rw [phase_re]
  cases positive
  · rw [show 2 * π * ((if false then 1 else -1) / 4) = -(π / 2) by simp; ring,
      Real.cos_neg, Real.cos_pi_div_two]
  · rw [show 2 * π * ((if true then 1 else -1) / 4) = π / 2 by simp; ring,
      Real.cos_pi_div_two]

private theorem phase_quarter_im (positive : Bool) :
    (phase ((if positive then 1 else -1) / 4)).im = (if positive then 1 else -1) := by
  rw [phase_im]
  cases positive
  · rw [show 2 * π * ((if false then 1 else -1) / 4) = -(π / 2) by simp; ring,
      Real.sin_neg, Real.sin_pi_div_two]
    rfl
  · rw [show 2 * π * ((if true then 1 else -1) / 4) = π / 2 by simp; ring,
      Real.sin_pi_div_two]
    rfl

private theorem step_eq_twist {k : ℕ} (C : Chart k) {a h : ℝ} {n : ℕ}
    (hn : 3 ≤ n) (hh : h ≠ 0) (right positive : Bool) (p : ℚ × ℚ)
    (hsite : C.radiusSq right p = 0 ∨ C.radiusSq right p = C.active ∨
      C.radiusSq right p = C.fixed)
    (hactive : activation (logisticCoordinate a h C.active) = n / (if C.quarter then 4 else 3))
    (hfixed : (C.fixed : ℝ) = a + h * endpointLogOdds) :
    C.point (C.step right positive p) =
      twist (center right) (turns a h n positive) (C.point p) := by
  have hr := C.norm_point_sub_center right p
  by_cases he : C.radiusSq right p = C.active
  · have hn₀ : (n : ℝ) ≠ 0 := by positivity
    have hphase : turns a h n positive ‖C.point p - center right‖ =
        (if positive then 1 else -1) / (if C.quarter then 4 else 3) := by
      rw [turns, hr, he, hactive]
      cases C.quarter <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> field_simp
    have hc : (center right).re = coordinate right :=
      by cases right <;> norm_num [center, coordinate]
    have hci : (center right).im = 0 := by cases right <;> norm_num [center]
    rw [step, ite_eq_left he, twist, hphase]
    rcases C with ⟨quarter, active, fixed, site⟩
    cases quarter
    · have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply Complex.ext <;>
        simp only [point, weight, Bool.false_eq_true, ↓reduceIte, Complex.add_re,
          Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          phase_third_re, phase_third_im, hc, hci, sub_zero, zero_add, Rat.cast_sub,
          Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]
      all_goals cases positive <;> simp <;> ring_nf <;> rw [hs] <;> ring
    · simp only [↓reduceIte]
      apply Complex.ext <;>
        simp only [point, weight, ↓reduceIte, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.sub_re, Complex.sub_im, phase_quarter_re, phase_quarter_im,
          hc, hci, sub_zero, zero_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_one, Real.sqrt_one]
      all_goals cases positive <;> simp
      ring
  · rw [step, ite_eq_right he, eq_comm, twist_eq_self_iff hn hh, hr]
    rcases hsite with h | h | h
    · left
      rw [h, Rat.cast_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hr
      exact hr
    · exact (he h).elim
    · exact Or.inr (by rw [h, hfixed])

private theorem reach_of_mem_endpoints {k : ℕ} (C : Chart k) {a h : ℝ} {n : ℕ}
    {left right : Bool} (hedge : ∀ (side : Bool) (i : Fin k),
      C.vertex (C.next side (if side then right else left) i) =
        twist (center side) (turns a h n (if side then right else left)) (C.vertex i))
    (i : Fin k) (m : ℕ) {j : Fin k} (hj : j ∈ C.endpoints left right i m) :
    C.vertex j ∈ forwardOrbit (turns a h n left) (turns a h n right) (C.vertex i) := by
  induction m generalizing j with
  | zero =>
    have he : j = i := by simpa [endpoints] using hj
    subst j
    exact Reachable.seed
  | succ m ih =>
    simp only [endpoints, List.mem_append, List.mem_map] at hj
    rcases hj with (hj | ⟨i', hi', rfl⟩) | ⟨i', hi', rfl⟩
    · exact ih hj
    · have he := hedge false i'
      simp only [Bool.false_eq_true, ↓reduceIte, center] at he
      rw [he]
      exact Reachable.left (ih hi')
    · have he := hedge true i'
      simp only [↓reduceIte, center] at he
      rw [he]
      exact Reachable.right (ih hi')

/-- A closed and connected exact chart gives the entire forward orbit from each of its sites. -/
theorem forwardOrbit_eq_carrier {k : ℕ} (C : Chart k) {a h : ℝ} {n : ℕ}
    (hn : 3 ≤ n) (hh : h ≠ 0)
    (hactive : activation (logisticCoordinate a h C.active) = n / (if C.quarter then 4 else 3))
    (hfixed : (C.fixed : ℝ) = a + h * endpointLogOdds)
    (hsite : ∀ (side : Bool) (i : Fin k), C.radiusSq side (C.site i) = 0 ∨
      C.radiusSq side (C.site i) = C.active ∨ C.radiusSq side (C.site i) = C.fixed)
    (hclosed : ∀ (side positive : Bool) (i : Fin k),
      C.site (C.next side positive i) = C.step side positive (C.site i))
    (left right : Bool)
    (hconn : ∀ i j : Fin k, j ∈ C.endpoints left right i k)
    (i : Fin k) :
    forwardOrbit (turns a h n left) (turns a h n right) (C.vertex i) = C.carrier := by
  have hedge (side : Bool) (j : Fin k) :
      C.vertex (C.next side (if side then right else left) j) =
        twist (center side) (turns a h n (if side then right else left)) (C.vertex j) := by
    rw [vertex, hclosed]
    exact C.step_eq_twist hn hh side _ _ (hsite side j) hactive hfixed
  have hForward : Forward (turns a h n left) (turns a h n right) C.carrier := by
    constructor
    · rintro _ ⟨j, rfl⟩
      exact ⟨C.next false left j, hedge false j⟩
    · rintro _ ⟨j, rfl⟩
      exact ⟨C.next true right j, hedge true j⟩
  apply Subset.antisymm (hForward.forwardOrbit_subset ⟨i, rfl⟩)
  rintro _ ⟨j, rfl⟩
  exact C.reach_of_mem_endpoints hedge i k (hconn i j)

theorem ncard_carrier {k : ℕ} (C : Chart k) (h : Function.Injective C.site) :
    C.carrier.ncard = k := by
  have hv : Function.Injective C.vertex := C.point_injective.comp h
  rw [carrier, Set.ncard_range_of_injective hv, Nat.card_fin]

end Chart

/-- The unit equilateral triangle through the opposite center, with an optional center exchange. -/
def triangleAtCenter (exchange : Bool) : Chart 3 where
  quarter := false
  active := 1
  fixed := 3
  site i :=
    let p := (![ (1, 0), (-1 / 2, 1 / 2), (-1 / 2, -1 / 2)] : Fin 3 → ℚ × ℚ) i
    if exchange then (1 - p.1, -p.2) else p

/-- The two equilateral triangles sharing an edge, with four sites. -/
def trianglesAtEdge : Chart 4 where
  quarter := false
  active := 1
  fixed := 4
  site := ![(-1, 0), (1 / 2, -1 / 2), (1 / 2, 1 / 2), (2, 0)]

/-- The two equilateral triangles sharing one vertex, with five sites. -/
def trianglesAtVertex : Chart 5 where
  quarter := false
  active := 1 / 4
  fixed := 7 / 4
  site := ![(1 / 2, 0), (-1 / 4, 1 / 4), (-1 / 4, -1 / 4), (5 / 4, 1 / 4), (5 / 4, -1 / 4)]

/-- The adjacent squares sharing an edge, with six sites. -/
def squaresAtEdge : Chart 6 where
  quarter := true
  active := 1 / 2
  fixed := 5 / 2
  site := ![(1 / 2, -1 / 2), (1 / 2, 1 / 2), (-1 / 2, 1 / 2), (-1 / 2, -1 / 2),
    (3 / 2, -1 / 2), (3 / 2, 1 / 2)]

private theorem chart_triangle {k : ℕ} (C : Chart k) {a h : ℝ}
    (hq : C.quarter = false) (hh : h ≠ 0)
    (ha : (C.active : ℝ) = a - h * endpointLogOdds)
    (hf : (C.fixed : ℝ) = a + h * endpointLogOdds)
    (hsite : ∀ (side : Bool) (i : Fin k), C.radiusSq side (C.site i) = 0 ∨
      C.radiusSq side (C.site i) = C.active ∨ C.radiusSq side (C.site i) = C.fixed)
    (hc : ∀ (side positive : Bool) (i : Fin k),
      C.site (C.next side positive i) = C.step side positive (C.site i))
    (left right : Bool) (hconn : ∀ i j : Fin k, j ∈ C.endpoints left right i k) (i : Fin k) :
    forwardOrbit (turns a h 3 left) (turns a h 3 right) (C.vertex i) = C.carrier := by
  refine C.forwardOrbit_eq_carrier (by decide) hh ?_ hf hsite hc left right hconn i
  norm_num [hq]
  exact (activation_logistic_eq_one_iff hh).mpr ha

/-- The three-site orbit, for either side and each choice of generator signs. -/
theorem orbit_triangleAtCenter {h : ℝ} (hw : h * endpointLogOdds = 1)
    (exchange left right : Bool) (i : Fin 3) :
    forwardOrbit (turns 2 h 3 left) (turns 2 h 3 right) ((triangleAtCenter exchange).vertex i) =
      (triangleAtCenter exchange).carrier := by
  have hh : h ≠ 0 := by rintro rfl; simp at hw
  cases exchange <;>
    refine chart_triangle _ rfl hh ?_ ?_ (by decide +kernel) (by decide +kernel) left right ?_ i
  · norm_num [triangleAtCenter, hw]
  · norm_num [triangleAtCenter, hw]
  · cases left <;> cases right <;> decide +kernel
  · norm_num [triangleAtCenter, hw]
  · norm_num [triangleAtCenter, hw]
  · cases left <;> cases right <;> decide +kernel

/-- The four-site orbit of two equilateral triangles sharing an edge. -/
theorem orbit_trianglesAtEdge {h : ℝ} (hw : h * endpointLogOdds = 3 / 2)
    (left right : Bool) (i : Fin 4) :
    forwardOrbit (turns (5 / 2) h 3 left) (turns (5 / 2) h 3 right) (trianglesAtEdge.vertex i) =
      trianglesAtEdge.carrier := by
  have hh : h ≠ 0 := by rintro rfl; norm_num at hw
  refine chart_triangle _ rfl hh ?_ ?_ (by decide +kernel) (by decide +kernel) left right ?_ i
  · norm_num [trianglesAtEdge, hw]
  · norm_num [trianglesAtEdge, hw]
  · cases left <;> cases right <;> decide +kernel

/-- The five-site orbit of two equilateral triangles sharing one vertex. -/
theorem orbit_trianglesAtVertex {h : ℝ} (hw : h * endpointLogOdds = 3 / 4)
    (left right : Bool) (i : Fin 5) :
    forwardOrbit (turns 1 h 3 left) (turns 1 h 3 right) (trianglesAtVertex.vertex i) =
      trianglesAtVertex.carrier := by
  have hh : h ≠ 0 := by rintro rfl; norm_num at hw
  refine chart_triangle _ rfl hh ?_ ?_ (by decide +kernel) (by decide +kernel) left right ?_ i
  · norm_num [trianglesAtVertex, hw]
  · norm_num [trianglesAtVertex, hw]
  · cases left <;> cases right <;> decide +kernel

private theorem orbit_squaresAtEdge {a h : ℝ} {n : ℕ} (hn : 3 ≤ n) (hh : h ≠ 0)
    (ha : activation (logisticCoordinate a h (1 / 2)) = n / 4)
    (hf : (5 / 2 : ℝ) = a + h * endpointLogOdds) (left right : Bool) (i : Fin 6) :
    forwardOrbit (turns a h n left) (turns a h n right) (squaresAtEdge.vertex i) =
      squaresAtEdge.carrier := by
  refine squaresAtEdge.forwardOrbit_eq_carrier hn hh ?_ ?_ (by decide +kernel)
    (by decide +kernel) left right ?_ i
  · simpa [squaresAtEdge] using ha
  · simpa [squaresAtEdge] using hf
  · cases left <;> cases right <;> decide +kernel

/-- The square chart gives the exact signed turns, including the zeros at the other sites. -/
theorem turns_squaresAtEdge {a h : ℝ} {n : ℕ} (hn : 3 ≤ n) (hh : h ≠ 0)
    (ha : activation (logisticCoordinate a h (1 / 2)) = n / 4)
    (hf : (5 / 2 : ℝ) = a + h * endpointLogOdds) (right positive : Bool) (i : Fin 6) :
    turns a h n positive ‖squaresAtEdge.vertex i - Chart.center right‖ =
      if squaresAtEdge.radiusSq right (squaresAtEdge.site i) = squaresAtEdge.active then
        (if positive then 1 else -1) / 4 else 0 := by
  have hRadius : ∀ (side : Bool) (j : Fin 6),
      squaresAtEdge.radiusSq side (squaresAtEdge.site j) = squaresAtEdge.active ∨
        squaresAtEdge.radiusSq side (squaresAtEdge.site j) = squaresAtEdge.fixed := by
    decide +kernel
  have hn₀ : (n : ℝ) ≠ 0 := by positivity
  rw [turns, Chart.vertex, squaresAtEdge.norm_point_sub_center]
  by_cases he : squaresAtEdge.radiusSq right (squaresAtEdge.site i) = squaresAtEdge.active
  · rw [ite_eq_left he, he]
    norm_num [squaresAtEdge, ha]
    field_simp
    cases positive <;> simp <;> ring
  · rw [ite_eq_right he, (hRadius right i).resolve_left he]
    have hz := (activation_logistic_eq_zero_iff hh (a := a) (d := (5 / 2 : ℝ))).mpr hf
    norm_num [squaresAtEdge, hz]

/-- The square chart gives the exact labeled endpoints of the actual smooth generators. -/
theorem twist_squaresAtEdge {a h : ℝ} {n : ℕ} (hn : 3 ≤ n) (hh : h ≠ 0)
    (ha : activation (logisticCoordinate a h (1 / 2)) = n / 4)
    (hf : (5 / 2 : ℝ) = a + h * endpointLogOdds) (right positive : Bool) (i : Fin 6) :
    twist (Chart.center right) (turns a h n positive) (squaresAtEdge.vertex i) =
      squaresAtEdge.vertex (squaresAtEdge.next right positive i) := by
  have hsite : ∀ (side : Bool) (j : Fin 6),
      squaresAtEdge.radiusSq side (squaresAtEdge.site j) = 0 ∨
        squaresAtEdge.radiusSq side (squaresAtEdge.site j) = squaresAtEdge.active ∨
        squaresAtEdge.radiusSq side (squaresAtEdge.site j) = squaresAtEdge.fixed := by
    decide +kernel
  have hclosed : ∀ (side sign : Bool) (j : Fin 6),
      squaresAtEdge.site (squaresAtEdge.next side sign j) =
        squaresAtEdge.step side sign (squaresAtEdge.site j) := by
    decide +kernel
  rw [Chart.vertex, Chart.vertex, hclosed]
  exact (squaresAtEdge.step_eq_twist hn hh right positive _ (hsite right i)
    (by simpa [squaresAtEdge] using ha) (by simpa [squaresAtEdge] using hf)).symm

/-- The six-site orbit at order four. -/
theorem orbit_squaresAtEdge_orderFour {h : ℝ} (hw : h * endpointLogOdds = 1)
    (left right : Bool) (i : Fin 6) :
    forwardOrbit (turns (3 / 2) h 4 left) (turns (3 / 2) h 4 right) (squaresAtEdge.vertex i) =
      squaresAtEdge.carrier := by
  have hh : h ≠ 0 := by rintro rfl; simp at hw
  refine orbit_squaresAtEdge (by decide) hh ?_ (by linarith) left right i
  norm_num
  exact (activation_logistic_eq_one_iff hh).mpr (by linarith)

/-- The six-site orbit at order three, at the unique finite log odds for level three quarters. -/
theorem orbit_squaresAtEdge_orderThree {h : ℝ}
    (hw : h * (endpointLogOdds + threeQuarterLogOdds) = 2) (left right : Bool) (i : Fin 6) :
    let a := 1 / 2 + h * threeQuarterLogOdds
    forwardOrbit (turns a h 3 left) (turns a h 3 right) (squaresAtEdge.vertex i) =
      squaresAtEdge.carrier := by
  have hh : h ≠ 0 := by rintro rfl; simp at hw
  dsimp
  rw [mul_add] at hw
  refine orbit_squaresAtEdge (n := 3) (by decide) hh ?_ (by linarith) left right i
  have he : (1 / 2 : ℝ) + h * threeQuarterLogOdds - h * threeQuarterLogOdds = 1 / 2 := by ring
  simpa only [he, Nat.cast_ofNat, logisticCoordinate_logOdds _ hh] using
    (show activation (logisticCoordinate (1 / 2 + h * threeQuarterLogOdds) h
      (1 / 2 + h * threeQuarterLogOdds - h * threeQuarterLogOdds)) = 3 / 4 by
        rw [logisticCoordinate_logOdds _ hh, activation_threeQuarterLogOdds])

@[simp] theorem ncard_triangleAtCenter (exchange : Bool) :
    (triangleAtCenter exchange).carrier.ncard = 3 := by
  apply Chart.ncard_carrier
  cases exchange <;> change ∀ i j : Fin 3, _ → i = j <;> decide +kernel

@[simp] theorem ncard_trianglesAtEdge : trianglesAtEdge.carrier.ncard = 4 := by
  apply Chart.ncard_carrier
  change ∀ i j : Fin 4, _ → i = j
  decide +kernel

@[simp] theorem ncard_trianglesAtVertex : trianglesAtVertex.carrier.ncard = 5 := by
  apply Chart.ncard_carrier
  change ∀ i j : Fin 5, _ → i = j
  decide +kernel

@[simp] theorem ncard_squaresAtEdge : squaresAtEdge.carrier.ncard = 6 := by
  apply Chart.ncard_carrier
  change ∀ i j : Fin 6, _ → i = j
  decide +kernel

end TDCSG.Smoothing.FourierOrbit

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude
-/
module

public import TDCSG.Basic

/-!
# Mirror symmetries of simple generators, and the half step

A simple generator turns the left disk counterclockwise and then the right disk clockwise. The two
angles are arbitrary: a turn is given by its factor, a complex number of norm one. An orbit is drawn
in two colours, one for the points placed by each disk. This file proves the symmetries of the two
coloured images, and that for equal angles the generator is the square of a simpler map.

## Main definitions

* `TDCSG.HalfStep.turn c u r`: multiplication by `u` about `c` on the closed disk of radius `r`.
* `TDCSG.HalfStep.step u v r`: the simple generator, `u` on the left and then `conj v` on the right.
* `TDCSG.HalfStep.tilt u r`: the left turn followed by the reflection in the real axis.
* `TDCSG.HalfStep.half u r`: the left turn followed by the reflection in the imaginary axis.
* `TDCSG.HalfStep.leftImage`, `TDCSG.HalfStep.rightImage`: the points placed by each disk.

## Main statements

* `TDCSG.HalfStep.step_tilt_step_tilt`: `tilt` conjugates the generator to its inverse.
* `TDCSG.HalfStep.reflect_mem_leftImage`, `TDCSG.HalfStep.reflect_mem_rightImage`: the tilted mirror
  lines of the two images.
* `TDCSG.HalfStep.conj_mem_union`: the mirror line of the picture of both disks.
* `TDCSG.HalfStep.half_half`: for equal angles the generator is the square of `half`.
* `TDCSG.HalfStep.disjoint_images`: on an infinite orbit the left image and the mirrored right image
  are disjoint.
* `TDCSG.HalfStep.iterate_half_of_odd_code`: a point whose code has an odd period `q` is fixed by
  the `q`-th iterate of the generator.
-/

@[expose] public section

open Complex Metric Set
open scoped ComplexConjugate Real

namespace TDCSG.HalfStep

/-! ### Turns -/

open scoped Classical in
/-- Multiplication by `u` about `c` on the closed disk of radius `r` about `c`; points outside that
disk are fixed. -/
noncomputable def turn (c u : ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  if z ∈ closedBall c r then c + u * (z - c) else z

variable {c u v z p : ℂ} {r : ℝ}

theorem turn_of_mem (hz : z ∈ closedBall c r) : turn c u r z = c + u * (z - c) := by
  simp only [turn, ite_eq_left hz]

theorem turn_of_notMem (hz : z ∉ closedBall c r) : turn c u r z = z := by
  simp only [turn, ite_eq_right hz]

/-- The generator `genA` is a turn. -/
theorem turn_eq_genA (n : ℕ) (r : ℝ) : turn (-1) (exp (-(2 * π * I / n))) r = genA n r := rfl

/-- The generator `genB` is a turn. -/
theorem turn_eq_genB (n : ℕ) (r : ℝ) : turn 1 (exp (-(2 * π * I / n))) r = genB n r := rfl

/-- A turn keeps its disk and the complement of its disk. -/
theorem turn_mem_iff (hu : ‖u‖ = 1) : turn c u r z ∈ closedBall c r ↔ z ∈ closedBall c r := by
  by_cases hz : z ∈ closedBall c r
  · refine iff_of_true ?_ hz
    rw [turn_of_mem hz, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, hu, one_mul,
      ← dist_eq_norm]
    exact hz
  · simp [turn_of_notMem hz, hz]

theorem turn_turn (hv : ‖v‖ = 1) : turn c u r (turn c v r z) = turn c (u * v) r z := by
  by_cases hz : z ∈ closedBall c r
  · rw [turn_of_mem ((turn_mem_iff hv).2 hz), turn_of_mem hz, turn_of_mem hz]
    ring
  · rw [turn_of_notMem hz, turn_of_notMem hz, turn_of_notMem hz]

theorem turn_one : turn c 1 r z = z := by
  by_cases hz : z ∈ closedBall c r
  · rw [turn_of_mem hz]
    ring
  · exact turn_of_notMem hz

/-- Iterates of a turn multiply by powers of its factor. -/
theorem iterate_turn (hu : ‖u‖ = 1) (k : ℕ) : (turn c u r)^[k] z = turn c (u ^ k) r z := by
  induction k with
  | zero => simp [turn_one]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, turn_turn (by simp [hu]), pow_succ']

theorem conj_mul_self (hu : ‖u‖ = 1) : conj u * u = 1 := by
  rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, hu]
  norm_num

theorem mul_conj_self (hu : ‖u‖ = 1) : u * conj u = 1 := by
  rw [mul_comm, conj_mul_self hu]

theorem turn_conj_turn (hu : ‖u‖ = 1) : turn c (conj u) r (turn c u r z) = z := by
  rw [turn_turn hu, conj_mul_self hu, turn_one]

theorem turn_turn_conj (hu : ‖u‖ = 1) : turn c u r (turn c (conj u) r z) = z := by
  rw [turn_turn (by simpa using hu), mul_conj_self hu, turn_one]

theorem conj_mem_closedBall (hc : conj c = c) : conj z ∈ closedBall c r ↔ z ∈ closedBall c r := by
  rw [mem_closedBall, mem_closedBall, dist_eq_norm, dist_eq_norm, ← norm_conj (z - c), map_sub, hc]

/-- The reflection in the real axis reverses a turn about a real center. -/
theorem conj_turn (hc : conj c = c) : conj (turn c u r z) = turn c (conj u) r (conj z) := by
  by_cases hz : z ∈ closedBall c r
  · rw [turn_of_mem hz, turn_of_mem ((conj_mem_closedBall hc).2 hz)]
    simp [hc]
  · rw [turn_of_notMem hz, turn_of_notMem (mt (conj_mem_closedBall hc).1 hz)]

theorem neg_mem_closedBall : -z ∈ closedBall (-c) r ↔ z ∈ closedBall c r := by
  rw [mem_closedBall, mem_closedBall, dist_neg_neg]

theorem neg_turn : -turn c u r z = turn (-c) u r (-z) := by
  by_cases hz : z ∈ closedBall c r
  · rw [turn_of_mem hz, turn_of_mem (neg_mem_closedBall.2 hz)]
    ring
  · rw [turn_of_notMem hz, turn_of_notMem (mt neg_mem_closedBall.1 hz)]

/-! ### The simple generator and its reversal -/

/-- The simple generator: multiplication by `u` in the left disk, then by `conj v` in the right. -/
noncomputable def step (u v : ℂ) (r : ℝ) (z : ℂ) : ℂ := turn 1 (conj v) r (turn (-1) u r z)

/-- The left turn followed by the reflection in the real axis. In the left disk this is the
reflection in a line through the center `-1`, tilted by minus half the angle of `u`. -/
noncomputable def tilt (u : ℂ) (r : ℝ) (z : ℂ) : ℂ := conj (turn (-1) u r z)

/-- The left turn followed by the reflection in the imaginary axis, which exchanges the disks. -/
noncomputable def half (u : ℂ) (r : ℝ) (z : ℂ) : ℂ := -conj (turn (-1) u r z)

/-- The half step is `tilt` followed by the half turn about the midpoint `0`. -/
theorem half_eq_neg_tilt : half u r z = -tilt u r z := rfl

theorem tilt_tilt (hu : ‖u‖ = 1) : tilt u r (tilt u r z) = z := by
  rw [tilt, tilt, conj_turn (by simp), conj_conj, turn_conj_turn hu]

theorem turn_tilt (hu : ‖u‖ = 1) : turn (-1) u r (tilt u r z) = conj z := by
  rw [tilt, conj_turn (by simp), turn_turn_conj hu]

/-- The generator followed by its reversal by `tilt` is the identity, so `tilt` conjugates the
generator to its inverse. -/
theorem step_tilt_step_tilt (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    step u v r (tilt u r (step u v r (tilt u r z))) = z := by
  have key (w : ℂ) : step u v r (tilt u r w) = turn 1 (conj v) r (conj w) := by
    rw [step, turn_tilt hu]
  rw [key, key, conj_turn (by simp), conj_conj, conj_conj, turn_conj_turn hv]

/-- The generator as a permutation of the plane. -/
noncomputable def stepPerm (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (r : ℝ) : Equiv.Perm ℂ where
  toFun := step u v r
  invFun z := turn (-1) (conj u) r (turn 1 v r z)
  left_inv z := by
    change turn (-1) (conj u) r (turn 1 v r (turn 1 (conj v) r (turn (-1) u r z))) = z
    rw [turn_turn_conj hv, turn_conj_turn hu]
  right_inv z := by
    change turn 1 (conj v) r (turn (-1) u r (turn (-1) (conj u) r (turn 1 v r z))) = z
    rw [turn_turn_conj hu, turn_conj_turn hv]

@[simp]
theorem stepPerm_apply (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : stepPerm hu hv r z = step u v r z := rfl

/-- The two-sided orbit of a point under a permutation of the plane. -/
def orb (f : Equiv.Perm ℂ) (p : ℂ) : Set ℂ := range fun k : ℤ ↦ (f ^ k) p

theorem apply_mem_orb {f : Equiv.Perm ℂ} (hz : z ∈ orb f p) : f z ∈ orb f p := by
  obtain ⟨k, rfl⟩ := hz
  exact ⟨1 + k, by simp [zpow_add]⟩

/-- `tilt` as a permutation of the plane. -/
noncomputable def tiltPerm (hu : ‖u‖ = 1) (r : ℝ) : Equiv.Perm ℂ where
  toFun := tilt u r
  invFun := tilt u r
  left_inv _ := tilt_tilt hu
  right_inv _ := tilt_tilt hu

theorem tilt_zpow (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (k : ℤ) :
    tilt u r ((stepPerm hu hv r ^ k) z) = (stepPerm hu hv r ^ (-k)) (tilt u r z) := by
  set f := stepPerm hu hv r
  set t := tiltPerm hu r
  have ht : t⁻¹ = t := rfl
  have h : t * f * t⁻¹ = f⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ht]
    have h1 : f * (t * f * t) = 1 := by
      ext1 w
      exact step_tilt_step_tilt hu hv
    exact mul_eq_one_comm.1 h1
  have h2 : t * f ^ k = f ^ (-k) * t := by
    rw [zpow_neg, ← inv_zpow, ← h, conj_zpow, inv_mul_cancel_right]
  exact congrArg (fun s : Equiv.Perm ℂ ↦ s z) h2

/-- An orbit is symmetric under `tilt` as soon as `tilt` sends one of its points into it. -/
theorem tilt_mem_orb (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hp : tilt u r p ∈ orb (stepPerm hu hv r) p)
    (hz : z ∈ orb (stepPerm hu hv r) p) : tilt u r z ∈ orb (stepPerm hu hv r) p := by
  obtain ⟨k, rfl⟩ := hz
  obtain ⟨m, hm⟩ := hp
  refine ⟨-k + m, ?_⟩
  simp only at hm ⊢
  rw [tilt_zpow, ← hm, zpow_add, Equiv.Perm.mul_apply]

/-- The orbit of the left center is symmetric under `tilt`. -/
theorem tilt_leftCenter_mem (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    tilt u r (-1) ∈ orb (stepPerm hu hv r) (-1) := by
  refine ⟨0, ?_⟩
  by_cases h : (-1 : ℂ) ∈ closedBall (-1 : ℂ) r
  · simp [tilt, turn_of_mem h]
  · simp [tilt, turn_of_notMem h]

/-- The orbit of the right center is symmetric under `tilt`. -/
theorem tilt_rightCenter_mem (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    tilt u r 1 ∈ orb (stepPerm hu hv r) 1 := by
  refine ⟨-1, ?_⟩
  simp only [zpow_neg, zpow_one]
  rw [Equiv.Perm.inv_eq_iff_eq, stepPerm_apply, step, turn_tilt hu]
  by_cases h : (1 : ℂ) ∈ closedBall (1 : ℂ) r
  · simp [turn_of_mem h]
  · simp [turn_of_notMem h]

/-- The orbit of a real point outside the left disk is symmetric under `tilt`. -/
theorem tilt_mem_of_real (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hp : conj p = p)
    (hL : p ∉ closedBall (-1 : ℂ) r) : tilt u r p ∈ orb (stepPerm hu hv r) p :=
  ⟨0, by simp [tilt, turn_of_notMem hL, hp]⟩

/-! ### The two coloured images -/

/-- The points that the left disk places while the generator runs along the set `O`. -/
noncomputable def leftImage (u : ℂ) (r : ℝ) (O : Set ℂ) : Set ℂ :=
  turn (-1) u r '' (O ∩ closedBall (-1) r)

/-- The points that the right disk places while the generator runs along the set `O`. -/
noncomputable def rightImage (u v : ℂ) (r : ℝ) (O : Set ℂ) : Set ℂ :=
  turn 1 (conj v) r '' (turn (-1) u r '' O ∩ closedBall 1 r)

/-- On an orbit, the points placed by the right disk are the points of the orbit in that disk. -/
theorem mem_rightImage (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    z ∈ rightImage u v r (orb (stepPerm hu hv r) p) ↔
      z ∈ orb (stepPerm hu hv r) p ∧ z ∈ closedBall 1 r := by
  have hv' : ‖conj v‖ = 1 := by simpa using hv
  constructor
  · rintro ⟨_, ⟨⟨w, hw, rfl⟩, hR⟩, rfl⟩
    exact ⟨apply_mem_orb hw, (turn_mem_iff hv').2 hR⟩
  · rintro ⟨⟨k, rfl⟩, hR⟩
    have e : (stepPerm hu hv r ^ k) p =
        turn 1 (conj v) r (turn (-1) u r ((stepPerm hu hv r ^ (k - 1)) p)) := by
      change _ = stepPerm hu hv r _
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel]
    simp only at hR ⊢
    rw [e] at hR ⊢
    exact ⟨_, ⟨⟨_, ⟨k - 1, rfl⟩, rfl⟩, (turn_mem_iff hv').1 hR⟩, rfl⟩

section Symmetric

variable (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hp : tilt u r p ∈ orb (stepPerm hu hv r) p)

include hp

/-- **The tilted mirror line of the left image.** It passes through the left center, and its
direction has half the angle of `u`. -/
theorem reflect_mem_leftImage (hz : z ∈ leftImage u r (orb (stepPerm hu hv r) p)) :
    -1 + u * conj (z - -1) ∈ leftImage u r (orb (stepPerm hu hv r) p) := by
  obtain ⟨w, ⟨hw, hL⟩, rfl⟩ := hz
  have hL' : tilt u r w ∈ closedBall (-1 : ℂ) r :=
    (conj_mem_closedBall (by simp)).2 ((turn_mem_iff hu).2 hL)
  refine ⟨tilt u r w, ⟨tilt_mem_orb hu hv hp hw, hL'⟩, ?_⟩
  rw [turn_of_mem hL', tilt]
  simp

/-- **The tilted mirror line of the right image.** It passes through the right center, and its
direction has minus half the angle of `v`. -/
theorem reflect_mem_rightImage (hz : z ∈ rightImage u v r (orb (stepPerm hu hv r) p)) :
    1 + conj v * conj (z - 1) ∈ rightImage u v r (orb (stepPerm hu hv r) p) := by
  obtain ⟨hz, hR⟩ := (mem_rightImage hu hv).1 hz
  have hR' : conj z ∈ closedBall (1 : ℂ) r := (conj_mem_closedBall (by simp)).2 hR
  refine ⟨conj z, ⟨⟨tilt u r z, tilt_mem_orb hu hv hp hz, turn_tilt hu⟩, hR'⟩, ?_⟩
  rw [turn_of_mem hR']
  simp

/-- In the overlap the reflection in the real axis sends the left image into the right image. -/
theorem conj_mem_rightImage (hz : z ∈ leftImage u r (orb (stepPerm hu hv r) p))
    (hR : z ∈ closedBall 1 r) : conj z ∈ rightImage u v r (orb (stepPerm hu hv r) p) := by
  obtain ⟨w, ⟨hw, -⟩, rfl⟩ := hz
  exact (mem_rightImage hu hv).2
    ⟨tilt_mem_orb hu hv hp hw, (conj_mem_closedBall (by simp)).2 hR⟩

/-- In the overlap the reflection in the real axis sends the right image into the left image. -/
theorem conj_mem_leftImage (hz : z ∈ rightImage u v r (orb (stepPerm hu hv r) p))
    (hL : z ∈ closedBall (-1) r) : conj z ∈ leftImage u r (orb (stepPerm hu hv r) p) :=
  ⟨tilt u r z, ⟨tilt_mem_orb hu hv hp ((mem_rightImage hu hv).1 hz).1,
    (conj_mem_closedBall (by simp)).2 ((turn_mem_iff hu).2 hL)⟩, turn_tilt hu⟩

/-- **The mirror line of the picture of both disks** is the real axis. -/
theorem conj_mem_union
    (hz : z ∈ leftImage u r (orb (stepPerm hu hv r) p) ∪
      rightImage u v r (orb (stepPerm hu hv r) p)) :
    conj z ∈ leftImage u r (orb (stepPerm hu hv r) p) ∪
      rightImage u v r (orb (stepPerm hu hv r) p) := by
  rcases hz with hz | hz
  · by_cases hR : z ∈ closedBall (1 : ℂ) r
    · exact Or.inr (conj_mem_rightImage hu hv hp hz hR)
    · obtain ⟨w, ⟨hw, hL⟩, rfl⟩ := hz
      have h := apply_mem_orb hw
      rw [stepPerm_apply, step, turn_of_notMem hR] at h
      exact Or.inl ⟨_, ⟨tilt_mem_orb hu hv hp h, (conj_mem_closedBall (by simp)).2
        ((turn_mem_iff hu).2 ((turn_mem_iff hu).2 hL))⟩, turn_tilt hu⟩
  · by_cases hL : z ∈ closedBall (-1 : ℂ) r
    · exact Or.inl (conj_mem_leftImage hu hv hp hz hL)
    · obtain ⟨hO, hR⟩ := (mem_rightImage hu hv).1 hz
      have h := tilt_mem_orb hu hv hp hO
      rw [tilt, turn_of_notMem hL] at h
      exact Or.inr ((mem_rightImage hu hv).2 ⟨h, (conj_mem_closedBall (by simp)).2 hR⟩)

end Symmetric

/-! ### Equal angles: the half step -/

/-- **For equal angles the generator is the square of the half step.** -/
theorem half_half : half u r (half u r z) = step u u r z := by
  rw [half, half, conj_turn (by simp), neg_turn]
  simp [step]

/-- The half turn about the midpoint conjugates the half step to its inverse. -/
theorem half_neg_half (hu : ‖u‖ = 1) : half u r (-half u r z) = -z := by
  rw [half_eq_neg_tilt, half_eq_neg_tilt, neg_neg, tilt_tilt hu]

/-- The half step as a permutation of the plane. -/
noncomputable def halfPerm (hu : ‖u‖ = 1) (r : ℝ) : Equiv.Perm ℂ where
  toFun := half u r
  invFun z := -half u r (-z)
  left_inv z := by
    change -half u r (-half u r z) = z
    rw [half_neg_half hu, neg_neg]
  right_inv z := by
    change half u r (-half u r (-z)) = z
    rw [half_neg_half hu, neg_neg]

@[simp]
theorem halfPerm_apply (hu : ‖u‖ = 1) : halfPerm hu r z = half u r z := rfl

theorem halfPerm_sq (hu : ‖u‖ = 1) : halfPerm hu r ^ 2 = stepPerm hu hu r := by
  ext1 z
  simp [sq, half_half]

theorem stepPerm_zpow (hu : ‖u‖ = 1) (k : ℤ) : stepPerm hu hu r ^ k = halfPerm hu r ^ (2 * k) := by
  rw [← halfPerm_sq hu, zpow_mul]
  rfl

/-- On the orbit of the midpoint, `tilt` exchanges the even and the odd half steps. -/
theorem half_tilt_zero (hu : ‖u‖ = 1) : half u r (tilt u r 0) = 0 := by
  rw [half_eq_neg_tilt, tilt_tilt hu, neg_zero]

/-- The mirrored right image: the right image reflected in the line through the two points where the
boundary circles meet. -/
noncomputable def mirroredRightImage (u : ℂ) (r : ℝ) (O : Set ℂ) : Set ℂ :=
  (fun z ↦ -conj z) '' rightImage u u r O

/-- **A common point makes an odd number of half steps close up.** -/
theorem exists_odd_period (hu : ‖u‖ = 1) (hl : z ∈ leftImage u r (orb (stepPerm hu hu r) p))
    (hr : z ∈ mirroredRightImage u r (orb (stepPerm hu hu r) p)) :
    ∃ k : ℤ, (halfPerm hu r ^ (2 * k + 1)) p = p := by
  obtain ⟨_, ⟨⟨i, rfl⟩, -⟩, rfl⟩ := hl
  obtain ⟨y, hy, hyz⟩ := hr
  obtain ⟨⟨j, rfl⟩, -⟩ := (mem_rightImage hu hu).1 hy
  simp only at hyz
  have h : halfPerm hu r ((stepPerm hu hu r ^ i) p) = (stepPerm hu hu r ^ j) p := by
    rw [halfPerm_apply, half, ← hyz]
    simp
  rw [stepPerm_zpow, stepPerm_zpow, ← Equiv.Perm.mul_apply, ← zpow_one_add] at h
  refine ⟨i - j, ?_⟩
  rw [show 2 * (i - j) + 1 = -(2 * j) + (1 + 2 * i) by ring, zpow_add, Equiv.Perm.mul_apply, h,
    ← Equiv.Perm.mul_apply, ← zpow_add]
  simp

/-- **The two colours never meet on an infinite orbit.** -/
theorem disjoint_images (hu : ‖u‖ = 1) (hinf : (orb (stepPerm hu hu r) p).Infinite) :
    Disjoint (leftImage u r (orb (stepPerm hu hu r) p))
      (mirroredRightImage u r (orb (stepPerm hu hu r) p)) := by
  rw [Set.disjoint_left]
  intro z hl hr
  obtain ⟨k, hk⟩ := exists_odd_period hu hl hr
  refine hinf ?_
  set m : ℤ := 2 * k + 1
  have hm : m ≠ 0 := by omega
  have hfix (j : ℤ) : (halfPerm hu r ^ (m * j)) p = p := by
    rw [zpow_mul]
    exact Function.IsFixedPt.perm_zpow hk j
  refine ((Set.finite_Ico (0 : ℤ) |m|).image fun j ↦ (halfPerm hu r ^ j) p).subset ?_
  rintro _ ⟨j, rfl⟩
  refine ⟨2 * j % m, ⟨Int.emod_nonneg _ hm, Int.emod_lt_abs _ hm⟩, ?_⟩
  simp only
  rw [stepPerm_zpow]
  conv_rhs => rw [← Int.emod_add_mul_ediv (2 * j) m, zpow_add, Equiv.Perm.mul_apply, hfix]

/-- If an odd number of half steps closes up, the two images are the same set. -/
theorem leftImage_eq_mirroredRightImage (hu : ‖u‖ = 1) {k : ℤ}
    (hk : (halfPerm hu r ^ (2 * k + 1)) p = p) :
    leftImage u r (orb (stepPerm hu hu r) p) =
      mirroredRightImage u r (orb (stepPerm hu hu r) p) := by
  have hball (w : ℂ) : -conj w ∈ closedBall (1 : ℂ) r ↔ w ∈ closedBall (-1 : ℂ) r := by
    rw [← conj_mem_closedBall (c := -1) (by simp), ← neg_mem_closedBall, neg_neg]
  ext z
  constructor
  · rintro ⟨_, ⟨⟨i, rfl⟩, hL⟩, rfl⟩
    refine ⟨half u r ((stepPerm hu hu r ^ i) p), (mem_rightImage hu hu).2 ⟨⟨i - k, ?_⟩,
      (hball _).2 ((turn_mem_iff hu).2 hL)⟩, by simp [half]⟩
    simp only
    rw [stepPerm_zpow, stepPerm_zpow, ← halfPerm_apply hu, ← Equiv.Perm.mul_apply, ← zpow_one_add]
    nth_rw 1 [← hk]
    rw [← Equiv.Perm.mul_apply, ← zpow_add]
    congr 2
    ring
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨⟨j, rfl⟩, hR⟩ := (mem_rightImage hu hu).1 hy
    have e : half u r ((stepPerm hu hu r ^ (j + k)) p) = (stepPerm hu hu r ^ j) p := by
      rw [stepPerm_zpow, stepPerm_zpow, ← halfPerm_apply hu, ← Equiv.Perm.mul_apply, ← zpow_one_add]
      nth_rw 2 [← hk]
      rw [← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2
      ring
    simp only at hR ⊢
    rw [← e] at hR ⊢
    exact ⟨_, ⟨⟨j + k, rfl⟩, (turn_mem_iff hu).1 ((hball _).1 hR)⟩, by simp [half]⟩

/-! ### Odd codes -/

/-- Along a fixed code, `n` half steps are one isometry, which reverses orientation for odd `n`. -/
theorem exists_isometry_of_code (hu : ‖u‖ = 1) (p : ℂ) (n : ℕ) :
    ∃ t w : ℂ, ‖w‖ = 1 ∧ ∀ y : ℂ,
      (∀ i < n, ((half u r)^[i] y ∈ closedBall (-1 : ℂ) r ↔
        (half u r)^[i] p ∈ closedBall (-1 : ℂ) r)) →
      (half u r)^[n] y = t + w * if Even n then y else conj y := by
  induction n with
  | zero => exact ⟨0, 1, by simp, fun y _ ↦ by simp⟩
  | succ n ih =>
    obtain ⟨t, w, hw, h⟩ := ih
    have hc (y : ℂ) : conj (if Even n then y else conj y) = if Even (n + 1) then y else conj y := by
      by_cases hn : Even n <;> simp [hn, Nat.even_add_one]
    by_cases hp : (half u r)^[n] p ∈ closedBall (-1 : ℂ) r
    · refine ⟨1 - conj u * (conj t + 1), -(conj u * conj w), by simp [hu, hw], fun y hy ↦ ?_⟩
      have hyL := (hy n n.lt_succ_self).2 hp
      rw [Function.iterate_succ_apply', half, turn_of_mem hyL,
        h y fun i hi ↦ hy i (hi.trans n.lt_succ_self), ← hc]
      simp only [map_add, map_mul, map_sub, map_neg, map_one]
      ring
    · refine ⟨-conj t, -conj w, by simp [hw], fun y hy ↦ ?_⟩
      have hyL := mt (hy n n.lt_succ_self).1 hp
      rw [Function.iterate_succ_apply', half, turn_of_notMem hyL,
        h y fun i hi ↦ hy i (hi.trans n.lt_succ_self), ← hc]
      simp only [map_add, map_mul]
      ring

theorem norm_iterate_half_le (hu : ‖u‖ = 1) (p : ℂ) (n : ℕ) :
    ‖(half u r)^[n] p‖ ≤ max ‖p‖ (r + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', half, norm_neg, norm_conj]
    by_cases h : (half u r)^[n] p ∈ closedBall (-1 : ℂ) r
    · have h' := (turn_mem_iff hu).2 h
      rw [mem_closedBall, dist_eq_norm] at h'
      refine le_max_of_le_right ?_
      calc ‖turn (-1) u r ((half u r)^[n] p)‖
          = ‖(turn (-1) u r ((half u r)^[n] p) - -1) + -1‖ := by rw [sub_add_cancel]
        _ ≤ ‖turn (-1) u r ((half u r)^[n] p) - -1‖ + ‖(-1 : ℂ)‖ := norm_add_le _ _
        _ ≤ r + 1 := by simpa using h'
    · rwa [turn_of_notMem h]

/-- **Odd codes.** The code of `p` records at which half steps the point is in the left disk. If the
code has an odd period `q`, then `q` steps of the generator, which are `2 q` half steps, bring `p`
back. -/
theorem iterate_half_of_odd_code (hu : ‖u‖ = 1) {q : ℕ} (hq : Odd q)
    (hcode : ∀ i, ((half u r)^[i + q] p ∈ closedBall (-1 : ℂ) r ↔
      (half u r)^[i] p ∈ closedBall (-1 : ℂ) r)) :
    (half u r)^[2 * q] p = p := by
  obtain ⟨t, w, hw, h⟩ := exists_isometry_of_code (r := r) hu p q
  have hper (m i : ℕ) : (half u r)^[i] ((half u r)^[m * q] p) ∈ closedBall (-1 : ℂ) r ↔
      (half u r)^[i] p ∈ closedBall (-1 : ℂ) r := by
    rw [← Function.iterate_add_apply]
    induction m with
    | zero => simp
    | succ m ih => rw [← ih, ← hcode (i + m * q), show i + m * q + q = i + (m + 1) * q by ring]
  have hnext (m : ℕ) : (half u r)^[(m + 1) * q] p = t + w * conj ((half u r)^[m * q] p) := by
    rw [show (m + 1) * q = q + m * q by ring, Function.iterate_add_apply,
      h _ fun i _ ↦ hper m i, ite_eq_right (Nat.not_even_iff_odd.2 hq)]
  set s : ℂ := t + w * conj t
  have htwo (m : ℕ) : (half u r)^[(2 * m) * q] p = p + m * s := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, hnext, hnext, ih]
      have hww := mul_conj_self hw
      simp only [map_add, map_mul, conj_conj, map_natCast, Nat.cast_add, Nat.cast_one, s]
      linear_combination (p + m * (t + w * conj t)) * hww
  have hs : s = 0 := by
    by_contra hs
    obtain ⟨m, hm⟩ := exists_nat_gt ((max ‖p‖ (r + 1) + ‖p‖) / ‖s‖)
    rw [div_lt_iff₀ (norm_pos_iff.2 hs)] at hm
    have h1 := norm_iterate_half_le (r := r) hu p (2 * m * q)
    rw [htwo] at h1
    have h2 : (m : ℝ) * ‖s‖ ≤ ‖p + m * s‖ + ‖p‖ := by
      calc (m : ℝ) * ‖s‖ = ‖(p + m * s) - p‖ := by simp
        _ ≤ _ := norm_sub_le _ _
    linarith
  simpa [hs] using htwo 1

end TDCSG.HalfStep

end

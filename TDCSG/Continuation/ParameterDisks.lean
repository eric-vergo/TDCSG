/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.Parameter
public import TDCSG.Family.SpinPath

/-!
# Moving centres, radii and spin parameters

Fixed integer orders require no phase branch. Away from zero the spin
parameter provides both the radius and a continuous choice of half-angle.
-/

@[expose] public section

open TDCSG.Family TDCSG.Letter Complex Metric

namespace TDCSG.Continuation.DiskFamily

noncomputable section

variable {I T : Type*} [TopologicalSpace T]

/-- Data for the two disks in left, right order. -/
abbrev PairData := (ℂ × ℝ) × (ℂ × ℝ)

/-- The order selected by each oriented letter. -/
def order (m n : ℕ) : Letter → ℕ
  | a | aInv => m
  | b | bInv => n

/-- Arbitrary positions and independent real radii at fixed orders. -/
def pair (m n : ℕ) : DiskFamily Letter PairData where
  center l p := match l with
    | a | aInv => p.1.1
    | b | bInv => p.2.1
  radius l p := match l with
    | a | aInv => p.1.2
    | b | bInv => p.2.2
  phase l _ := l.factor (order m n l)
  center_cont i := by cases i <;> dsimp <;> fun_prop
  radius_cont i := by cases i <;> dsimp <;> fun_prop
  phase_cont _ := continuous_const
  unit i _ := norm_factor _ _

/-- The normalized pair with equal radii. -/
def standard (r : ℝ) : PairData := ((-1, r), (1, r))

private theorem standard_step (n : ℕ) (r : ℝ) (l : Letter) (z : ℂ) :
    (pair n n).step l (standard r) z = l.glob n z := by cases l <;> rfl

theorem pair_eval (n : ℕ) (r : ℝ) (w : List Letter) :
    (pair n n).eval w (standard r) = globalWord n w := by
  induction w with
  | nil => rfl
  | cons i w ih => funext z; rw [eval, standard_step, ih, globalWord]

theorem pair_weak (n : ℕ) (r : ℝ) (w : List Letter) (z : ℂ) :
    (pair n n).tests (· ≤ ·) w (standard r) z ↔ WordValid n r w z z := by
  induction w generalizing z with
  | nil => rfl
  | cons i w ih =>
    rw [tests, standard_step, ih, WordValid, mem_closedBall, and_self_left]
    cases i <;> rfl

/-- At the left centre the two-turn test detects the opposite radius crossing
the centre separation. The first rotation fixes the seed for every order. -/
theorem pair_crossing (m n : ℕ) (x y : ℂ) (r s : ℝ) (R : ℝ → ℝ → Prop) :
    (pair m n).tests R [a, b] ((x, r), (y, s)) x ↔ R 0 r ∧ R (dist x y) s := by
  simp [tests, step, pair]

/-- Mixed order example. The second turn disappears below radius two and
becomes strict only above it. -/
theorem mixed_crossing (s : ℝ) :
    (pair 3 5).tests (· ≤ ·) [a, b] ((-1, 1), (1, s)) (-1) ↔ 2 ≤ s := by
  rw [pair_crossing]
  norm_num [dist_eq_norm, ← neg_add', ← two_mul]

/-- Spin coordinates away from vanishing radius. -/
def spin (c u : I → T → ℂ) (hc : ∀ i, Continuous (c i)) (hu : ∀ i, Continuous (u i))
    (hne : ∀ i t, u i t ≠ 0) : DiskFamily I T where
  center := c
  radius i t := ‖u i t‖ ^ 2
  phase i t := Family.phase (u i t) ^ 2
  center_cont := hc
  radius_cont i := (hu i).norm.pow _
  phase_cont i := by
    simp only [Family.phase, ite_eq_right (hne i _)]
    exact ((hu i).div (continuous_ofReal.comp (hu i).norm)
      fun t ↦ ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne i t))).pow _
  unit i t := by simp [norm_pow]

/-- The active formula agrees with the actual spin permutation. -/
theorem spin_step {c u : I → T → ℂ} (hc : ∀ i, Continuous (c i)) (hu : ∀ i, Continuous (u i))
    (hne : ∀ i t, u i t ≠ 0) (i : I) (t : T) {x : ℂ}
    (h : x ∈ closedBall (c i t) (‖u i t‖ ^ 2)) :
    (spin c u hc hu hne).step i t x = spinPerm (c i t) (u i t) x :=
  (spinPerm_apply_of_mem h).symm

/-- A zero spin gives an identity permutation and no strict disk, even though
the normalized phase has no preferred limiting direction. -/
theorem zero_spin (c : ℂ) : spinPerm c 0 = 1 ∧ ball c (‖(0 : ℂ)‖ ^ 2) = ∅ := by
  constructor
  · ext x
    by_cases h : x ∈ closedBall c (‖(0 : ℂ)‖ ^ 2)
    · rw [spinPerm_apply_of_mem h]
      simp [Family.phase]
    · exact spinPerm_apply_of_notMem h
  · simp

/-- One physical revolution with a specified continuous half-angle lift. -/
def revolution (c : ℂ) : DiskFamily Unit ℝ :=
  spin (fun _ _ ↦ c) (fun _ ↦ clockwiseSpinPhase) (fun _ ↦ continuous_const)
    (fun _ ↦ continuous_clockwiseSpinPhase) (fun _ _ ↦ exp_ne_zero _)

theorem norm_clockwise (t : ℝ) : ‖clockwiseSpinPhase t‖ = 1 := by
  simp [clockwiseSpinPhase, norm_exp]

theorem revolution_phase (c : ℂ) (t : ℝ) :
    (revolution c).phase () t = clockwiseSpinPhase t ^ 2 := by
  change Family.phase (clockwiseSpinPhase t) ^ 2 = _
  have hn : clockwiseSpinPhase t ≠ 0 := exp_ne_zero _
  simp [Family.phase, hn, norm_clockwise]

theorem revolution_strict (c x : ℂ) (hx : dist x c < 1) (t : ℝ) :
    (revolution c).tests (· < ·) [()] t x := by
  simp [tests, revolution, spin, norm_clockwise, hx]

theorem clockwise_pi : clockwiseSpinPhase Real.pi = -1 := by
  rw [clockwiseSpinPhase, exp_neg, exp_pi_mul_I]
  simp

/-- The disk, motion and inverse return, while the continuous spin lift ends
at negative identity for every choice of centre. -/
theorem revolution_loop (c : ℂ) :
    (revolution c).eval [()] 0 = (revolution c).eval [()] Real.pi ∧
    (revolution c).back [()] 0 = (revolution c).back [()] Real.pi ∧
    (revolution c).tests (· < ·) [()] 0 = (revolution c).tests (· < ·) [()] Real.pi ∧
    spinPhaseMatrix c (clockwiseSpinPhase 0) = 1 ∧
    spinPhaseMatrix c (clockwiseSpinPhase Real.pi) = -1 := by
  have h := (revolution c).return_of_data (s := 0) (t := Real.pi) (fun _ ↦ rfl)
    (by intro i; simp [revolution, spin, norm_clockwise])
    (by intro i; cases i; simp [revolution_phase, clockwise_pi]) [()] (· < ·)
  exact ⟨h.1, h.2.1, h.2.2, by simp, by simp [clockwise_pi]⟩

end

end TDCSG.Continuation.DiskFamily

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
module

public import TDCSG.Walls.EvenMarkers

/-! # Signed interior words for the separating port -/

@[expose] public section

namespace TDCSG.Five.EvenMarkers

open GoldenAdditions
open Metric
open scoped goldenRatio
open TDCSG.Physics.HiddenLocation.Crop (origin)

noncomputable section

/-- The closed disk radius of the frozen photograph. -/
def radius : ℝ := √(3 + φ + 1 / 100)

/-- Convert a point from the magnified crop to physical coordinates. -/
def physical (q : Cyc) : ℂ := (1 - zeta) * Cyc.embed (Cyc.linePt q 13 (-8))

/-- The coordinate conversion inverts the fixed magnification of the crop. -/
theorem physical_chart (q : Cyc) :
    ((φ ^ 6 : ℝ) : ℂ) * physical q = (1 - zeta) * Cyc.embed q := by
  have hpow : φ ^ 6 = 5 + 8 * φ := by
    rw [show φ ^ 6 = (φ ^ 2) ^ 3 by ring, Real.goldenRatio_sq]
    linear_combination (φ + 4) * Real.goldenRatio_sq
  have hφ : φ ^ 6 * (13 - 8 * φ) = 1 := by
    rw [hpow]
    linear_combination -64 * Real.goldenRatio_sq
  have h : ((φ ^ 6 : ℝ) : ℂ) * ((13 - 8 * φ : ℝ) : ℂ) = 1 := by
    exact_mod_cast hφ
  rw [physical, Cyc.embed_linePt]
  push_cast at h ⊢
  linear_combination ((1 - zeta) * Cyc.embed q) * h

/-- The signed word visits only strict disk interiors, using the disk of
the letter about to be applied at each step. -/
def StrictlyActive : List Letter → ℂ → Prop
  | [], _ => True
  | l :: w, x => x ∈ ball l.center radius ∧ StrictlyActive w (l.glob 5 x)

/-- Reach the site from zero, with every letter active and the specified
budget on the length of the signed word. -/
def Reached (depth : ℕ) (q : Cyc) : Prop :=
  ∃ w : List Letter, w.length ≤ depth ∧ StrictlyActive w 0 ∧
    applyWord 5 radius w 0 = physical q

end

private noncomputable def normalized (q : Cyc) : ℂ := (1 - zeta) * Cyc.embed q

private def move (l : Letter) (q : Cyc) : Cyc :=
  match l with
  | .a | .b => (q - Cyc.center l).mulZetaInv
  | .aInv | .bInv => q.mulZeta + Cyc.center l

private def active (l : Letter) (q : Cyc) : Bool :=
  Cyc.memCheckAt 30099 10000 origin ((100 : ℤ) • (q - q.mulZeta - Cyc.center l))

private def route : List Letter → Cyc → Cyc
  | [], q => q
  | l :: w, q => route w (move l q)

private def legal : List Letter → Cyc → Bool
  | [], _ => true
  | l :: w, q => active l q && legal w (move l q)

private theorem normalized_move (l : Letter) (q : Cyc) :
    normalized (move l q) = l.glob 5 (normalized q) := by
  have hl : Cyc.embed Cyc.left = (-1 : ℂ) := by simp [Cyc.embed, Cyc.left]
  have hr : Cyc.embed Cyc.right = (1 : ℂ) := by simp [Cyc.embed, Cyc.right]
  cases l <;>
    simp only [normalized, move, Cyc.center, Cyc.embed_sub, Cyc.embed_add, Cyc.embed_mulZeta,
      Cyc.embed_mulZetaInv, hl, hr, Letter.glob, Letter.center, Letter.factor, leftCenter,
      rightCenter, Nat.cast_ofNat, exp_rotationAngle_five, exp_two_pi_I_div_five]
  · linear_combination -zeta_pow_five
  · ring
  · linear_combination zeta_pow_five
  · ring

private theorem active_sound {l : Letter} {q : Cyc} (h : active l q) :
    normalized q ∈ ball l.center radius := by
  have h₀ : Cyc.embed origin = 0 := by simp [origin, Cyc.embed]
  have hb := Cyc.mem_closedBall_of_memCheckAt h le_rfl
  rw [mem_closedBall, h₀, dist_zero_right, Cyc.embed_smul, Cyc.embed_sub, Cyc.embed_sub,
    Cyc.embed_mulZeta, Cyc.embed_center, norm_mul] at hb
  have hscale : √((30099 : ℤ) + (10000 : ℤ) * φ) < 100 * radius := by
    unfold radius
    push_cast
    have he : 100 * √(3 + φ + 1 / 100) = √(30100 + 10000 * φ) := by
      rw [show (30100 : ℝ) + 10000 * φ = 10000 * (3 + φ + 1 / 100) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 10000),
        show √(10000 : ℝ) = 100 by
          rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [he]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  rw [show ((100 : ℤ) : ℂ) = 100 by norm_num,
    show ‖(100 : ℂ)‖ = (100 : ℝ) by norm_num,
    show Cyc.embed q - zeta * Cyc.embed q - l.center = normalized q - l.center by
      unfold normalized
      ring] at hb
  rw [mem_ball, dist_eq_norm]
  linarith

private theorem legal_sound {w : List Letter} {q : Cyc} (h : legal w q) :
    StrictlyActive w (normalized q) ∧
    applyWord 5 radius w (normalized q) = normalized (route w q) := by
  induction w generalizing q with
  | nil => exact ⟨trivial, rfl⟩
  | cons l w ih =>
    obtain ⟨ha, hw⟩ := Bool.and_eq_true_iff.mp h
    have hm := active_sound ha
    specialize ih hw
    have hg := Letter.perm_apply_of_mem (n := 5) (ball_subset_closedBall hm)
    exact ⟨⟨hm, by simpa only [normalized_move] using ih.1⟩,
      by simpa only [applyWord, hg, route, normalized_move] using ih.2⟩

private theorem reached_of_route (w : List Letter) (q : Cyc) (d : ℕ)
    (hd : w.length ≤ d) (hw : legal w origin) (he : route w origin = Cyc.linePt q 13 (-8)) :
    Reached d q := by
  have h := legal_sound hw
  have hz : normalized origin = 0 := by simp [normalized, Cyc.embed, origin]
  rw [hz, he] at h
  exact ⟨w, hd, h.1, h.2⟩

private def spell (s : String) : List Letter :=
  s.toList.map fun c ↦
    match c with
    | 'a' => .a
    | 'A' => .aInv
    | 'b' => .b
    | _ => .bInv

/-- All four sites of the separating comparison are reachable in the
single interior orbit used at training depth. -/
theorem training_witness :
    Reached 67 inside ∧ Reached 67 outside ∧
    Reached 67 (inside + offset) ∧ Reached 67 (outside + offset) := by
  refine ⟨reached_of_route
    (spell "ABAbabaababABAbabABABBABAbabABAbabABABBABAABABBABAABABabaabaBABABAB")
      _ _ ?_ ?_ ?_,
    reached_of_route (spell "BABabababa") _ _ ?_ ?_ ?_,
    reached_of_route (spell "ABAbabaababABAbabABABBABAbabABAbabABABabaBABabaBABAABABaba")
      _ _ ?_ ?_ ?_,
    reached_of_route (spell "babABABBABAbabABAbabaababbabaBAB") _ _ ?_ ?_ ?_⟩ <;>
    decide +kernel

end TDCSG.Five.EvenMarkers

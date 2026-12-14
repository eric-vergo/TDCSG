/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.SpinSelectorFinite
public import TDCSG.Walls.SpinSelectorReference
public import TDCSG.Family.SpinReturnFive
public import TDCSG.Physics.SpinHolonomy

/-!
# Fivefold and tenfold test words

The critical chord itineraries provide phase predictions in the prescribed
frames. Closed returns at the fivefold chord endpoint have only signs. A
tenfold center loop gives a phase visible even on an unreferenced doublet.
-/

public noncomputable section

open Complex Metric Set
open TDCSG.Family TDCSG.Five TDCSG.Five.Cyc TDCSG.Physics TDCSG.Suspension
  TDCSG.CriticalRadius.IntervalWalk

namespace TDCSG.SpinSelector

variable {n : ℕ} {r : ℝ}

private theorem wordLift_replicate_a (k : ℕ) :
    (wordLift n r (List.replicate k .a)).val = spinLiftGenerator n r leftCenter ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, wordLift, Subgroup.coe_mul, ih, pow_succ]
    rfl

open Classical in
/-- The literal full left turn reads the left closed disk, including its rim. -/
theorem full_left_turn (hn : n ≠ 0) (hr : 0 < r) (z : ℂ) :
    applyWord n r (List.replicate n .a) z = z ∧
      pathPhase n r (List.replicate n .a) z =
        if z ∈ closedBall leftCenter r then -1 else 1 := by
  classical
  have h := (wordLift_replicate_a (n := n) (r := r) n).trans (spinLiftGenerator_pow hn hr _)
  constructor
  · rw [← wordLift_fst hr.le, h]
    rfl
  · rw [pathPhase, h, spinLiftPhase, signPerm_apply]
    split <;> rfl

/-- At radius two the right center is on the left rim, while site four is
outside the left disk. This applies at orders five and ten. -/
theorem full_left_turn_radius_two (hn : n ≠ 0) :
    pathPhase n 2 (List.replicate n .a) rightCenter = -1 ∧
      pathPhase n 2 (List.replicate n .a) 4 = 1 := by
  classical
  have hin : rightCenter ∈ closedBall leftCenter (2 : ℝ) := by
    change dist (1 : ℂ) (-1) ≤ 2
    rw [dist_eq_norm, show (1 : ℂ) - -1 = 2 by ring, Complex.norm_ofNat]
  have hout : (4 : ℂ) ∉ closedBall leftCenter (2 : ℝ) := by
    change ¬ dist (4 : ℂ) (-1) ≤ 2
    rw [dist_eq_norm, show (4 : ℂ) - -1 = 5 by ring, Complex.norm_ofNat]
    norm_num
  exact ⟨(full_left_turn hn (by norm_num) _).2.trans (ite_eq_left hin),
    (full_left_turn hn (by norm_num) _).2.trans (ite_eq_right hout)⟩

/-- Return signs of the actual fivefold critical chord itinerary in its
prescribed moving frames. The itinerary need not return to its initial site. -/
theorem five_chord_phase {x : ℝ} (hx : x ∈ Ico 0 1) (k : ℕ) :
    pathPhase 5 (criticalRadius 5) (fiveChord.path (fiveChord.phase x) k)
      (fiveChord.point (fiveChord.phase x)) = fiveSign (⌊x + k * alpha⌋, k) := by
  exact (pathPhase_of_valid fiveChord.radius_pos
    (fiveChord.path_valid (fiveChord.phase_mem hx) k)).trans (five_phase hx k)

/-- The specified tenfold chord itinerary has phase one in its moving frames. -/
theorem ten_chord_phase {x : ℝ} (hx : x ∈ Ico 0 1) (k : ℕ) :
    pathPhase 10 (criticalRadius 10) (tenChord.path (tenChord.phase x) k)
      (tenChord.point (tenChord.phase x)) = 1 := by
  exact (pathPhase_of_valid tenChord.radius_pos
    (tenChord.path_valid (tenChord.phase_mem hx) k)).trans (ten_phase _ k)

/-- The two signs are the exact phases of literal loops at the negative
fivefold chord endpoint. -/
theorem five_chord_endpoint_loop_iff (s : ℂ) :
    (∃ w, applyWord 5 (criticalRadius 5) w (-embed pointE) = -embed pointE ∧
      pathPhase 5 (criticalRadius 5) w (-embed pointE) = s) ↔ s = 1 ∨ s = -1 := by
  rw [← five_neg_pointE_exactSpinReturn_iff]
  constructor
  · rintro ⟨w, hw, hs⟩
    exact ⟨_, (wordLift 5 _ w).property,
      (wordLift_fst fiveChord.radius_pos.le w _).trans hw, hs⟩
  · rintro ⟨G, hG, hfix, hs⟩
    obtain ⟨w, hw⟩ := wordLift_surjective 5 (criticalRadius 5) ⟨G, hG⟩
    have he : (wordLift 5 (criticalRadius 5) w).val = G := congrArg Subtype.val hw
    exact ⟨w, by rw [← wordLift_fst fiveChord.radius_pos.le, he, hfix], by rwa [pathPhase, he]⟩

private theorem center_word (hr : 0 < r) :
    applyWord n r [.a] leftCenter = leftCenter ∧
      pathPhase n r [.a] leftCenter = Family.phase (encode n r) := by
  have hc : leftCenter ∈ closedBall Letter.a.center r := mem_closedBall_self hr.le
  constructor
  · rw [applyWord, applyWord, Letter.perm_apply_of_mem hc]
    change leftCenter + Letter.a.factor n * (leftCenter - leftCenter) = leftCenter
    simp
  · have hw : WordValid n r [.a] leftCenter leftCenter := ⟨hc, hc, trivial⟩
    rw [pathPhase_of_valid hr hw]
    simp [turns, turn]

/-- One clockwise tenfold turn about the seed leaves its site fixed and changes
even its squared phase. This loop is detectable without a path comparison
when both moving-frame polarizations are accessible. -/
theorem ten_center_loop (hr : 0 < r) :
    applyWord 10 r [.a] leftCenter = leftCenter ∧
      pathPhase 10 r [.a] leftCenter ^ 2 ≠ 1 := by
  refine ⟨(center_word hr).1, ?_⟩
  rw [(center_word hr).2]
  have hpow : Family.phase (encode 10 r) ^ 10 = -1 := by
    rw [phase_encode _ hr, ← exp_nat_mul, mul_neg,
      mul_div_cancel₀ _ (by norm_num), exp_neg_pi_mul_I]
  intro h
  rw [show (10 : ℕ) = 2 * 5 by decide, pow_mul, h, one_pow] at hpow
  norm_num at hpow

end TDCSG.SpinSelector

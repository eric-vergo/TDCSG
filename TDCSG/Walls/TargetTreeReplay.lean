/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PinGerm

/-! # Checking signed paths between fivefold targets -/

@[expose] public section

namespace TDCSG.Walls.PinGerm

open Five Five.Cyc CriticalRadius Metric
open TDCSG.Physics.HiddenLocation.Crop (origin)

/-- One signed turn in the unmagnified chart. -/
def targetMove (l : Letter) (q : Cyc) : Cyc :=
  match l with
  | .a | .b => (q - center l).mulZetaInv
  | .aInv | .bInv => q.mulZeta + center l

/-- The closed disk test for a signed turn at radius `R`. -/
def targetActive (l : Letter) (q : Cyc) : Bool :=
  memCheckAt 14753 (-9114) origin (q - q.mulZeta - center l)

/-- In physical coordinates the chart step is the unrestricted signed rotation. -/
theorem physical_targetMove (l : Letter) (q : Cyc) :
    physical (targetMove l q) = l.glob 5 (physical q) := by
  have hl : embed left = (-1 : ℂ) := by simp [embed, left]
  have hr : embed right = (1 : ℂ) := by simp [embed, right]
  cases l <;>
    simp only [physical, targetMove, center, embed_sub, embed_add, embed_mulZeta,
      embed_mulZetaInv, hl, hr, Letter.glob, Letter.center, Letter.factor, leftCenter,
      rightCenter, Nat.cast_ofNat, exp_rotationAngle_five, exp_two_pi_I_div_five]
  · linear_combination -zeta_pow_five
  · ring
  · linear_combination zeta_pow_five
  · ring

/-- Passing the chart test puts the physical point in the closed disk. -/
theorem targetActive_sound {l : Letter} {q : Cyc} (h : targetActive l q) :
    physical q ∈ closedBall l.center R := by
  have h₀ : embed origin = 0 := by simp [origin, embed]
  have hm := mem_closedBall_of_memCheckAt h le_rfl
  rw [embed_sub, embed_sub, embed_center, h₀, mem_closedBall, dist_zero_right,
    ← dist_eq_norm] at hm
  simpa [R, physical, sub_eq_add_neg] using hm

/-- Replay a signed path, failing on the first inactive turn. -/
def targetTrace : List Letter → Cyc → Option Cyc
  | [], q => some q
  | l :: w, q => if targetActive l q then targetTrace w (targetMove l q) else none

private theorem applyWord_of_targetTrace {w : List Letter} {q p : Cyc}
    (h : targetTrace w q = some p) : applyWord 5 R w (physical q) = physical p := by
  induction w generalizing q with
  | nil =>
    have hqp : q = p := Option.some.inj h
    rw [hqp, applyWord]
  | cons l w ih =>
    by_cases ha : targetActive l q
    · have ht := ih (by simpa only [targetTrace, ha, ite_true] using h)
      rw [applyWord, Letter.perm_apply_of_mem (targetActive_sound ha), ← physical_targetMove]
      exact ht
    · simp [targetTrace, ha] at h

/-- A link of the rooted target tree. The parent index counts backwards through the
previous links, with the origin after all previous targets. Lowercase letters turn
clockwise and uppercase letters their inverse, with `a` and `b` choosing the disk. -/
structure TargetLink where
  parent : ℕ
  target : Cyc
  word : String
  deriving BEq, DecidableEq, Repr

/-- Decode the signed chronological path of a link. -/
def targetSpell (word : String) : List Letter :=
  word.toList.map fun c ↦
    match c with
    | 'a' => .a
    | 'A' => .aInv
    | 'b' => .b
    | _ => .bInv

/-- Check the parent index, the active disk tests and the exact endpoint of each link. -/
def checkTargetLinks : List Cyc → List TargetLink → Bool
  | _, [] => true
  | seen, link :: links =>
    match seen[link.parent]? with
    | none => false
    | some q =>
      let p := targetPoint link.target
      targetTrace (targetSpell link.word) q == some p && checkTargetLinks (p :: seen) links

/-- A checked list joins every listed target to the orbit containing its starting sites. -/
theorem mem_orbit_of_checkTargetLinks {x : ℂ} {seen : List Cyc} {links : List TargetLink}
    (h : checkTargetLinks seen links) (hs : ∀ q ∈ seen, physical q ∈ orbit 5 5 R R x) :
    ∀ z ∈ links.map TargetLink.target, physical (targetPoint z) ∈ orbit 5 5 R R x := by
  induction links generalizing seen with
  | nil => simp
  | cons link links ih =>
    cases he : seen[link.parent]? with
    | none => simp [checkTargetLinks, he] at h
    | some q =>
      simp only [checkTargetLinks, he, Bool.and_eq_true, beq_iff_eq] at h
      have hp : physical (targetPoint link.target) ∈ orbit 5 5 R R x := by
        rw [← applyWord_of_targetTrace h.1]
        exact applyWord_mem_orbit _ (hs q (List.mem_of_getElem? he))
      intro z hz
      simp only [List.map_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hp
      · refine ih h.2 (fun p hp' ↦ ?_) z hz
        rcases List.mem_cons.mp hp' with rfl | hp'
        · exact hp
        · exact hs _ hp'

end TDCSG.Walls.PinGerm

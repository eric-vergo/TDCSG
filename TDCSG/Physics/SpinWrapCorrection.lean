/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MixedSpelling

/-!
# Correcting a displacement after a common suffix

The access translation, one conditional left turn and the common suffix
are undone literally. On the strict branches the returning spin frame is unchanged.
-/

@[expose] public noncomputable section

open Metric Set Filter Topology Equiv
open TDCSG.Family TDCSG.Physics.SpinMask TDCSG.Walls.MixedSpelling TDCSG.Supercritical

namespace TDCSG.Physics.SpinWrap

variable {m n : ℕ} {r t : ℝ} {x y d a : ℂ} {s : Word}

/-- Unrestricted translations with trivial lift. -/
def translations (m n : ℕ) : AddSubgroup ℂ where
  carrier := {d | ∃ w : Word, character m n (turns w) = 1 ∧ ∀ z, point m n w z = z + d}
  zero_mem' := ⟨[], by simp [character, turns], by simp [point]⟩
  add_mem' := by
    rintro a b ⟨u, hu, ha⟩ ⟨v, hv, hb⟩
    refine ⟨v ++ u, ?_, by simp [hb, ha, add_assoc]⟩
    have hn (l : ℕ) : halfPhase l ≠ 0 := Complex.exp_ne_zero _
    rw [turns_append, character, Pi.add_apply, Pi.add_apply, zpow_add₀ (hn _),
      zpow_add₀ (hn _), mul_mul_mul_comm]
    exact (congrArg₂ (· * ·) hv hu).trans (one_mul _)
  neg_mem' := by
    rintro a ⟨u, hu, ha⟩
    refine ⟨undo u, ?_, fun z ↦ ?_⟩
    · simpa only [turns_undo, character, Pi.neg_apply, zpow_neg, mul_inv, inv_one] using
        congrArg Inv.inv hu
    · have h := undo_point (m := m) (n := n) u z
      rw [ha] at h
      exact (eq_sub_of_add_eq h).trans (sub_eq_add_neg _ _)

/-- Affine slope of the common unrestricted suffix. -/
def slope (m n : ℕ) (s : Word) : ℂ := character m n (turns s) ^ 2

/-- The suffix preserves lengths. -/
theorem slope_norm (m n : ℕ) (s : Word) : ‖slope m n s‖ = 1 := by
  have h := point_dist (m := m) (n := n) s 1 0
  rwa [dist_eq_norm, point_sub, sub_zero, mul_one, dist_zero_right, norm_one] at h

/-- Conjugation supplies the rotated shift without introducing a spin phase. -/
theorem slope_mem (hd : d ∈ translations m n) (s : Word) :
    slope m n s * d ∈ translations m n := by
  obtain ⟨w, hw, hp⟩ := hd
  refine ⟨s ++ w ++ undo s, by simp [hw], fun z ↦ ?_⟩
  rw [point_append, point_append, hp]
  have h := point_sub (m := m) (n := n) s (point m n (undo s) z + d) (point m n (undo s) z)
  rw [undo_point, add_sub_cancel_left] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

/-- A strict common suffix with room to replay a short translation. -/
def room (m n : ℕ) (r : ℝ) (s : Word) : Set ℂ :=
  {z | (∃ t < r, Active m n t s z) ∧ ‖point m n s z‖ < r - 25}

/-- Strict clearance persists under small changes of the starting point. -/
theorem room_open : IsOpen (room m n r s) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨⟨t, ht, ha⟩, hz⟩
  filter_upwards [ball_mem_nhds z (sub_pos.mpr ht),
    ball_mem_nhds z (sub_pos.mpr hz)] with y hy hy'
  rw [mem_ball] at hy hy'
  refine ⟨⟨_, by linarith, ha.shift y⟩, ?_⟩
  have h := dist_triangle (point m n s y) (point m n s z) 0
  rw [point_dist, dist_zero_right, dist_zero_right] at h
  linarith

/-- Both possible entries to the suffix at the cut have clearance. -/
def window (m n : ℕ) (r : ℝ) (s : Word) : Set ℂ :=
  room m n r s ∩ rot m n false 1 ⁻¹' room m n r s

/-- Both entries stay admissible on a neighbourhood. -/
theorem window_open : IsOpen (window m n r s) :=
  room_open.inter (room_open.preimage (by unfold rot; fun_prop))

/-- A left rim point accessible through the right disk, with one common suffix. -/
def Cut (m n : ℕ) (r : ℝ) (s : Word) (z : ℂ) : Prop :=
  dist z leftCenter = r ∧ dist z rightCenter < r ∧ z ∈ window m n r s

/-- The inverse of the conditional turn multiplies pre-suffix displacements by this factor. -/
def gain (m : ℕ) (b : Bool) : ℂ := if b then (root m)⁻¹ else 1

/-- A strict placement with specified answer to the one conditional test. -/
def branch (m n : ℕ) (r t : ℝ) (s : Word) (a : ℂ) (b : Bool) : Set ℂ :=
  {z | ‖z‖ < r - t ∧ z + a ∈ window m n r s ∧
    if b then dist (z + a) leftCenter < r else r < dist (z + a) leftCenter}

/-- The strict domain of each conditional branch is open. -/
theorem branch_open (b : Bool) : IsOpen (branch m n r t s a b) := by
  have h : IsOpen {z | z + a ∈ window m n r s} :=
    window_open.preimage (continuous_id.add continuous_const)
  have h' : Continuous fun z : ℂ ↦ dist (z + a) leftCenter := by fun_prop
  cases b
  · exact (isOpen_lt continuous_norm continuous_const).inter
      (h.inter (isOpen_lt continuous_const h'))
  · exact (isOpen_lt continuous_norm continuous_const).inter
      (h.inter (isOpen_lt h' continuous_const))

private theorem access (hm : 3 ≤ m) (hn : 3 ≤ n) (ht : 25 ≤ t) (hr : t < r)
    (ha : a ∈ translations m n) (hc : a ∈ closedUnion t) :
    ∃ u : Word, ∀ z : ℂ, ‖z‖ < r - t → ∀ v,
      (eval m n r u).2 (frame z v) = frame (z + a) v := by
  obtain ⟨w, hw, hp⟩ := ha
  have hz : (0 : ℂ) ∈ closedUnion t := Or.inl (mem_closedBall.mpr (by
    norm_num [dist_eq_norm, leftCenter]; linarith))
  obtain ⟨u, hu, he, h, _⟩ := signed_closed (w := w) hm hn ht hz (by simpa [hp] using hc)
  refine ⟨u, fun z hzz v ↦ ?_⟩
  have h' := hu.shift z
  rw [dist_zero_right] at h'
  rw [h'.eval_frame (by linarith) (by linarith), he, hw, scale_one, h, hp]

private theorem idle (hr : 0 < r) (h : r < dist x leftCenter) (v : SpinFiber) :
    (gate m n r false).2 (frame x v) = frame x v := by
  have hnot : x ∉ closedBall leftCenter r := mem_closedBall.not.mpr h.not_ge
  simp only [gate_false, frame, spinLiftGenerator, spinBundlePerm_apply, spinPerm_encode _ _ hr.le]
  rw [diskPerm_apply, diskRotation_of_notMem hnot,
    spinMatrix_of_notMem (by rwa [norm_encode_sq m hr.le]), Matrix.one_mulVec]

private def start (m n : ℕ) (b : Bool) (x : ℂ) :=
  if b then rot m n false 1 x else x

private theorem start_shift (b : Bool) :
    start m n b (x + gain m b * d + a) = start m n b (x + a) + d := by
  cases b
  · simp [gain, start, add_right_comm]
  · simp only [start, gain, rot, order, Bool.false_eq_true, ite_true, ite_false, zpow_one]
    field_simp [root_ne m]
    ring

private theorem forward {u : Word} (hr : 0 < r)
    (hu : ∀ z : ℂ, ‖z‖ < r - t → ∀ v, (eval m n r u).2 (frame z v) = frame (z + a) v)
    {b : Bool} (hx : x ∈ branch m n r t s a b) (v : SpinFiber) :
    (eval m n r (s ++ [(false, 1)] ++ u)).2 (frame x v) =
      frame (point m n s (start m n b (x + a)))
        (scale (character m n (turns s)) (if b then scale (halfPhase m) v else v)) := by
  rw [eval_append, eval_append, Prod.snd_mul, Perm.mul_apply, hu x hx.1,
    Prod.snd_mul, Perm.mul_apply, eval_single]
  cases b
  · obtain ⟨t', ht', h⟩ := hx.2.1.1.1
    rw [zpow_one, idle hr hx.2.2, h.eval_frame hr ht'.le]
    rfl
  · obtain ⟨t', ht', h⟩ := hx.2.1.2.1
    have hd : dist (x + a) leftCenter < r := hx.2.2
    rw [power (b := false) hr hd.le, zpow_one, h.eval_frame hr ht'.le]
    rfl

/-- One actual word corrects every site with strict clearance at both inputs of the
conjugation. The middle translation is by the suffix slope times the requested shift. -/
theorem correction (hm : 3 ≤ m) (hn : 3 ≤ n) (ht : 25 ≤ t) (hr : t < r)
    (ha : a ∈ translations m n) (hc : a ∈ closedUnion t)
    (hd : d ∈ translations m n) (hs : ‖d‖ ≤ 1) (s : Word) :
    ∃ w : Word, ∀ (b : Bool) (x : ℂ), x ∈ branch m n r t s a b →
      x + gain m b * d ∈ branch m n r t s a b → ∀ v,
        (eval m n r w).2 (frame x v) = frame (x + (gain m b - 1) * d) v := by
  obtain ⟨u, hu⟩ := access hm hn ht hr ha hc
  have hsmall {y : ℂ} (h : ‖y‖ ≤ 1) : y ∈ closedUnion 25 :=
    Or.inl (mem_closedBall.mpr ((dist_center_le y false).trans (by linarith)))
  obtain ⟨p, hp⟩ := access hm hn (le_refl 25) (ht.trans_lt hr) (slope_mem hd s)
    (hsmall (by rw [norm_mul, slope_norm, one_mul]; exact hs))
  obtain ⟨q, hq⟩ := access hm hn (le_refl 25) (ht.trans_lt hr) ((translations m n).neg_mem hd)
    (hsmall (by rwa [norm_neg]))
  let g := s ++ [(false, 1)] ++ u
  refine ⟨q ++ (undo g ++ (p ++ g)), fun b x hx hy v ↦ ?_⟩
  have h := forward (by linarith : 0 < r) hu hy v
  have he := point_sub (m := m) (n := n) s (start m n b (x + a) + d) (start m n b (x + a))
  rw [add_sub_cancel_left] at he
  rw [start_shift, (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)] at h
  have hroom : ‖point m n s (start m n b (x + a))‖ < r - 25 := by
    cases b
    · exact hx.2.1.1.2
    · exact hx.2.1.2.2
  simp only [eval_append, eval_undo, Prod.snd_mul, Prod.snd_inv, Perm.mul_apply]
  change (eval m n r q).2 ((eval m n r g).2⁻¹
    ((eval m n r p).2 ((eval m n r g).2 (frame x v)))) = _
  rw [forward (by linarith) hu hx, hp _ hroom, slope, ← h, Perm.inv_def, symm_apply_apply,
    hq _ (by linarith [hy.1]), show x + gain m b * d + -d = x + (gain m b - 1) * d by ring]

end TDCSG.Physics.SpinWrap

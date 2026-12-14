/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MixedSpellingCore

/-!
# Literal spin lifts for mixed-order endpoint matching

The path-selected half phase depends on both signed exponent sums. The matching
word preserves these sums exactly. The moving-frame calculation below uses the
actual mixed-order disk permutations, including inverse powers and active rims.
-/

@[expose] public noncomputable section

open Complex Metric TDCSG.Physics.SpinMask TDCSG.Supercritical
open scoped Real ComplexConjugate

namespace TDCSG.Walls.MixedSpelling

variable {m n : ℕ} {s : ℝ} {x y : ℂ} {u w : Word}

open TDCSG.Family Matrix Equiv

/-- Path-selected clockwise half phase. -/
def halfPhase (m : ℕ) := exp (-(π * I / m))

theorem halfPhase_sq (m : ℕ) : halfPhase m ^ 2 = root m := by
  rw [halfPhase, sq, ← exp_add, root]
  congr 1
  ring

/-- A full turn negates the fibre, including at a fixed centre. -/
theorem halfPhase_order (hm : m ≠ 0) : halfPhase m ^ m = -1 := by
  rw [halfPhase, ← exp_nat_mul, mul_neg, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm),
    exp_neg_pi_mul_I]

/-- Product of both path phases with literal signed multiplicities. -/
def character (m n : ℕ) (t : Bool → ℤ) :=
  halfPhase m ^ t false * halfPhase n ^ t true

theorem character_cons (b : Bool) (k : ℤ) (w : Word) :
    character m n (turns ((b, k) :: w)) =
      halfPhase (order m n b) ^ k * character m n (turns w) := by
  have h (l : ℕ) : halfPhase l ≠ 0 := exp_ne_zero _
  cases b <;> simp [character, turns, order, zpow_add₀ (h _), mul_assoc, mul_left_comm]

/-- Unrestricted words have slope the square of the retained character. -/
theorem point_sub (w : Word) (x y : ℂ) :
    point m n w x - point m n w y = character m n (turns w) ^ 2 * (x - y) := by
  induction w with
  | nil => simp [point, character, turns]
  | cons p w ih =>
    obtain ⟨b, k⟩ := p
    rw [character_cons, mul_pow, ← zpow_natCast (halfPhase _ ^ k), ← zpow_mul,
      mul_comm k, zpow_mul, zpow_natCast, halfPhase_sq, mul_assoc, ← ih]
    simp only [point, rot]
    ring

/-- Coordinates of an arbitrary spinor in the moving frame. -/
def frame (x : ℂ) (v : SpinFiber) : SpinBundle := (x, affineFrame x *ᵥ v)

/-- Diagonal action on moving-frame coordinates. -/
def scale (p : ℂ) (v : SpinFiber) := spinPhaseMatrix 0 p *ᵥ v

@[simp] theorem scale_one (v : SpinFiber) : scale 1 v = v := by simp [scale]

theorem scale_mul (p q : ℂ) (v : SpinFiber) :
    scale p (scale q v) = scale (p * q) v := by
  rw [scale, scale, mulVec_mulVec, spinPhaseMatrix_mul, scale]

private theorem single {b : Bool} (hs : 0 < s) (hx : dist x (center b) ≤ s)
    (v : SpinFiber) :
    (gate m n s b).2 (frame x v) =
      frame (rot m n b 1 x) (scale (halfPhase (order m n b)) v) := by
  let w := encode (order m n b) s
  have hd : x ∈ closedBall (center b) (‖w‖ ^ 2) := by
    rwa [mem_closedBall, show ‖w‖ ^ 2 = s from norm_encode_sq _ hs.le]
  have hp : phase w = halfPhase (order m n b) := phase_encode _ hs
  have hr : spinPerm (center b) w x = rot m n b 1 x := by
    rw [spinPerm_apply_of_mem hd, hp, halfPhase_sq, rot, zpow_one]
  change spinBundlePerm (center b) w (x, affineFrame x *ᵥ v) = _
  rw [spinBundlePerm_apply, mulVec_mulVec, spinMatrix_mul_affineFrame, hr,
    spinGatePhase, ite_eq_left hd, hp]
  have he (p : ℂ) : diagonal ![p, conj p] = spinPhaseMatrix 0 p := by
    simp [diagonal_vec2, spinPhaseMatrix]
  rw [he, frame, scale, mulVec_mulVec]

private theorem positive {b : Bool} (hs : 0 < s) (hx : dist x (center b) ≤ s)
    (k : ℕ) (v : SpinFiber) :
    ((gate m n s b).2 ^ k) (frame x v) =
      frame (rot m n b k x) (scale (halfPhase (order m n b) ^ k) v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht : dist (rot m n b k x) (center b) ≤ s := by rwa [rot_dist]
    rw [pow_succ', Perm.mul_apply, ih, single hs ht, scale_mul, rot_add,
      Nat.cast_succ, add_comm (1 : ℤ), pow_succ']

/-- A signed power on the actual disk acts by the unrestricted phase on every spinor. -/
theorem power {b : Bool} (hs : 0 < s) (hx : dist x (center b) ≤ s)
    (k : ℤ) (v : SpinFiber) :
    (gate m n s b ^ k).2 (frame x v) =
      frame (rot m n b k x) (scale (halfPhase (order m n b) ^ k) v) := by
  rw [gate_zpow_snd]
  cases k with
  | ofNat k => simpa using positive (m := m) (n := n) hs hx k v
  | negSucc k =>
    have he : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
    rw [he, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    apply ((gate m n s b).2 ^ (k + 1)).injective
    have ht : dist (rot m n b (-((k + 1 : ℕ) : ℤ)) x) (center b) ≤ s := by rwa [rot_dist]
    have hn : halfPhase (order m n b) ≠ 0 := exp_ne_zero _
    rw [Perm.inv_def, Equiv.apply_symm_apply, positive hs ht, rot_add, add_neg_cancel,
      rot_zero, scale_mul, mul_inv_cancel₀ (pow_ne_zero _ hn), scale_one]

/-- An active word spells the expected affine endpoint and phase at every larger radius. -/
theorem Active.eval_frame {r : ℝ} (hw : Active m n s w x) (hr : 0 < r) (hs : s ≤ r)
    (v : SpinFiber) :
    (eval m n r w).2 (frame x v) =
      frame (point m n w x) (scale (character m n (turns w)) v) := by
  induction w with
  | nil => simp [point, character, turns]
  | cons p w ih =>
    obtain ⟨b, k⟩ := p
    rw [Active] at hw
    rw [eval, Prod.snd_mul, Perm.mul_apply, ih hw.1, power hr (hw.2.trans hs), point,
      character_cons, scale_mul]

/-- Exact unrestricted spin transport of an arbitrary input in fixed coordinates. -/
def transport (m n : ℕ) (w : Word) (x : ℂ) (v : SpinFiber) :=
  frame (point m n w x) (scale (character m n (turns w)) (affineFrame (-x) *ᵥ v))

/-- Match the affine map everywhere on the unrestricted branch and the actual spin lift
on the specified fibre. The actual disk word has no inactive blocks. -/
theorem realization {r : ℝ} (hr : 0 < r) (hs : s ≤ r)
    (h : Spells m n s x (point m n w x) (turns w)) :
    ∃ u, Active m n s u x ∧ turns u = turns w ∧ point m n u = point m n w ∧
      ∀ v, (eval m n r u).2 (x, v) = transport m n w x v := by
  obtain ⟨u, hu, hp, ht⟩ := h
  refine ⟨u, hu, ht, ?_, fun v ↦ ?_⟩
  · funext y
    have he := point_sub (m := m) (n := n) u y x
    rw [hp, ht, ← point_sub] at he
    exact sub_left_inj.mp he
  have he : frame x (affineFrame (-x) *ᵥ v) = (x, v) := by
    have hid : affineFrame x * affineFrame (-x) = 1 := by simp [affineFrame, one_fin_two]
    rw [frame, mulVec_mulVec, hid, one_mulVec]
  simpa only [he, hp, ht, transport] using hu.eval_frame hr hs (affineFrame (-x) *ᵥ v)

/-- Every compatible single-site signed frame between closed endpoints is attainable. -/
theorem signed_closed (hm : 3 ≤ m) (hn : 3 ≤ n) (hs : 25 ≤ s)
    (hx : x ∈ closedUnion s) (hy : point m n w x ∈ closedUnion s) :
    ∃ u, Active m n s u x ∧ turns u = turns w ∧ point m n u = point m n w ∧
      ∀ v, (eval m n s u).2 (x, v) = transport m n w x v :=
  realization (by linarith) le_rfl (closed hm hn hs hx hy)

/-- Open endpoints allow strict active tests, evaluated at the original radius. -/
theorem signed_strict (hm : 3 ≤ m) (hn : 3 ≤ n) (hs : 25 < s)
    (hx : x ∈ openUnion s) (hy : point m n w x ∈ openUnion s) :
    ∃ t < s, ∃ u, Active m n t u x ∧ turns u = turns w ∧ point m n u = point m n w ∧
      ∀ v, (eval m n s u).2 (x, v) = transport m n w x v := by
  obtain ⟨t, ht, h⟩ := strict hm hn hs hx hy
  exact ⟨t, ht, realization (by linarith) ht.le h⟩

/-- Unrestricted prefixes preserve Euclidean distance, regardless of the active tests. -/
theorem point_dist (w : Word) (x y : ℂ) : dist (point m n w x) (point m n w y) = dist x y := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨b, k⟩ := p
    rw [point, point, rot, rot, dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub,
      norm_mul, norm_zpow, norm_root, one_zpow, one_mul, sub_sub_sub_cancel_right,
      ← dist_eq_norm, ih]

/-- One active spelling works on a surrounding ball after increasing the test radius. -/
theorem Active.shift (h : Active m n s w x) (y : ℂ) :
    Active m n (s + dist y x) w y := by
  induction w with
  | nil => trivial
  | cons p w ih =>
    obtain ⟨b, k⟩ := p
    rw [Active] at h ⊢
    refine ⟨ih h.1, ?_⟩
    have ht := dist_triangle (point m n w y) (point m n w x) (center b)
    rw [point_dist] at ht
    linarith [h.2]

/-- Uniform strict replay of a represented translation with trivial phase.
The same word covers the whole open ball, with no assumption of admissibility. -/
theorem replay (hm : 3 ≤ m) (hn : 3 ≤ n) (hs : 25 < s)
    (hy : point m n w 0 ∈ closedUnion 25) (hp : character m n (turns w) = 1) :
    ∃ u, turns u = turns w ∧ ∀ x : ℂ, ‖x‖ < s - 25 →
      Active m n (25 + ‖x‖) u x ∧ ∀ v, (eval m n s u).2 (frame x v) =
        frame (x + point m n w 0) v := by
  have hx : (0 : ℂ) ∈ closedUnion 25 := Or.inl (mem_closedBall.mpr (by
    norm_num [dist_eq_norm, leftCenter]))
  obtain ⟨u, hu, ht, he, _⟩ := signed_closed hm hn (le_refl _) hx hy
  refine ⟨u, ht, fun x h ↦ ?_⟩
  have ha := hu.shift x
  rw [dist_zero_right] at ha
  refine ⟨ha, fun v ↦ ?_⟩
  have hf := point_sub (m := m) (n := n) w x 0
  rw [hp, one_pow, one_mul, sub_zero] at hf
  rw [ha.eval_frame (by linarith) (by linarith), ht, hp, scale_one, he, sub_eq_iff_eq_add.mp hf]

end TDCSG.Walls.MixedSpelling

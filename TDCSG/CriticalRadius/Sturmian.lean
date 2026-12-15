/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.SturmianWord
public import TDCSG.CriticalRadius.MixedFrameGapRay
public import TDCSG.Physics.Fibonacci
import TDCSG.CriticalRadius.IntervalOrbit

/-!
# Raw Sturmian turns versus coded returns

The two unit-slope complex affine actions of a bounded walk must commute.
For rotations with distinct centers and nonidentity slopes this is impossible.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.Sturmian

open Complex Metric ProjectionHeight

noncomputable section

variable {m n : ℕ} {s : ℕ → Bool} {p : ℂ} {r : ℝ}

private theorem affine_isometry {u : ℂ} (hu : ‖u‖ = 1) (b : ℂ) :
    Isometry (fun z : ℂ ↦ u * z + b) := by
  apply Isometry.of_dist_eq
  intro x y
  simp only [dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub, norm_mul, hu, one_mul]

/-- For two direct plane isometries the interchange displacement is independent
of the site. Boundedness therefore forces commutation on the entire plane. -/
theorem Flippable.commute (f : Flippable s) {A : Bool → ℂ → ℂ}
    (aff : ∀ b, ∃ u v : ℂ, ‖u‖ = 1 ∧ ∀ z, A b z = u * z + v)
    (z : ℕ → ℂ) (step : ∀ i, z (i + 1) = A (s i) (z i))
    (bound : ∀ i, ‖z i‖ ≤ r) : Function.Commute (A false) (A true) := by
  have hi (b) : Isometry (A b) := by
    obtain ⟨u, v, hu, he⟩ := aff b
    rw [funext he]
    exact affine_isometry hu v
  intro w
  by_contra h
  apply f.no_walk (B := r ^ 2) (c := fun _ ↦ 0) hi (dist_pos.mpr h) _ z step
  · simpa using fun i ↦ pow_le_pow_left₀ (norm_nonneg _) (bound i) 2
  · obtain ⟨u, v, _, ha⟩ := aff false
    obtain ⟨u', v', _, hb⟩ := aff true
    intro x
    apply le_of_eq
    simp only [dist_eq_norm, ha, hb]
    congr 1
    ring

private theorem affine_word (n : ℕ) (w : List Letter) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ∀ z, globalWord n w z = u * z + v := by
  induction w with
  | nil => exact ⟨1, 0, norm_one, by simp [globalWord]⟩
  | cons l w ih =>
    obtain ⟨u, v, hu, h⟩ := ih
    refine ⟨u * l.factor n, u * (l.center - l.factor n * l.center) + v,
      by rw [norm_mul, hu, Letter.norm_factor, one_mul], fun z ↦ ?_⟩
    rw [globalWord, h, Letter.glob]
    ring

/-- Two fixed valid words, read in the order of a flippable sequence, must
commute as global motions. Validity supplies the bound on the starting sites. -/
theorem Flippable.words (f : Flippable s) (w : Bool → List Letter) (z : ℕ → ℂ)
    (valid : ∀ i, WordValid n r (w (s i)) (z i) (z i))
    (step : ∀ i, z (i + 1) = applyWord n r (w (s i)) (z i)) :
    Function.Commute (globalWord n (w false)) (globalWord n (w true)) := by
  by_cases hf : w false = []
  · intro x
    simp [hf, globalWord]
  by_cases ht : w true = []
  · intro x
    simp [ht, globalWord]
  refine f.commute (A := fun b ↦ globalWord n (w b)) (r := r + 1)
    (fun _ ↦ affine_word _ _) z (fun i ↦ (step i).trans ?_) (fun i ↦ ?_)
  · exact IntervalWalk.applyWord_eq_globalWord_of_valid (valid i)
  · have h := valid i
    have ne : w (s i) ≠ [] := by cases s i <;> assumption
    cases hw : w (s i) with
    | nil => exact (ne hw).elim
    | cons l v =>
      rw [hw, WordValid] at h
      have H := mem_closedBall.mp h.1
      have hc : ‖l.center‖ = 1 := by cases l <;> simp [Letter.center, leftCenter, rightCenter]
      rw [← dist_zero_right]
      exact (dist_triangle _ l.center _).trans (add_le_add H (by simpa using hc.le))

/-- Encoding `false` by the left center and `true` by the right center. -/
def center (b : Bool) : ℂ := if b then rightCenter else leftCenter

/-- A positive or inverse power can be specified by its residue modulo the order. -/
def turn (u : Bool → ℂ) (b : Bool) (z : ℂ) := center b + u b * (z - center b)

/-- Exact displacement of the two orders of composition in normalized coordinates. -/
theorem gap (u : Bool → ℂ) (z : ℂ) :
    dist (turn u false (turn u true z)) (turn u true (turn u false z)) =
      2 * ‖1 - u false‖ * ‖1 - u true‖ := by
  rw [dist_eq_norm]
  have H : turn u false (turn u true z) - turn u true (turn u false z) =
      -2 * (1 - u false) * (1 - u true) := by
    simp [turn, center, leftCenter, rightCenter]
    ring
  rw [H, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat]

/-- No injectivity or minimality assumption. The budget and the two
reference points are arbitrary, covering unequal disks and plain bounded walks. -/
theorem Flippable.no_turns (f : Flippable s) {u : Bool → ℂ}
    (hu : ∀ b, ‖u b‖ = 1) (hne : ∀ b, u b ≠ 1) (z : ℕ → ℂ)
    (step : ∀ i, z (i + 1) = turn u (s i) (z i)) {c : Bool → ℂ}
    (bound : ∀ i, dist (z i) (c (s i)) ≤ r) : False := by
  have hi (b) : Isometry (turn u b) := by
    have e : turn u b = fun z ↦ u b * z + (center b - u b * center b) := by
      funext z
      unfold turn
      ring
    rw [e]
    exact affine_isometry (hu b) _
  have H (b) := norm_pos_iff.mpr (sub_ne_zero.mpr (hne b).symm)
  exact f.no_walk hi (mul_pos (mul_pos zero_lt_two (H false)) (H true))
    (fun x ↦ (gap u x).ge) z step (B := r ^ 2) (c := c)
    (fun i ↦ pow_le_pow_left₀ dist_nonneg (bound i) _)

/-- Mixed orders with arbitrary fixed nontrivial powers of the two generators. -/
theorem Flippable.no_powers (f : Flippable s) (order power : Bool → ℕ)
    (ho : ∀ b, order b ≠ 0) (hp : ∀ b, ¬order b ∣ power b) (z : ℕ → ℂ)
    (step : ∀ i, z (i + 1) =
      turn (fun b ↦ Letter.factor (order b) .a ^ power b) (s i) (z i))
    {c : Bool → ℂ} (bound : ∀ i, dist (z i) (c (s i)) ≤ r) : False :=
  f.no_turns (fun b ↦ by rw [norm_pow, Letter.norm_factor, one_pow])
    (fun b h ↦ hp b (((isPrimitiveRoot_factor (ho b)).pow_eq_one_iff_dvd _).mp h)) z step bound

/-- The actual center sequence of an active mixed-order ray cannot be flippable. -/
theorem Flippable.no_ray (f : Flippable s) (hm : 1 < m) (hn : 1 < n)
    (R : ActiveFrameRay m n p r) (hs : ∀ i, R.center i = center (s i)) : False := by
  let z := fun i ↦ (R.frame i).1 * p + (R.frame i).2
  let o := fun b : Bool ↦ if b then n else m
  have ho (b) : 1 < o b := by cases b <;> simp [o, hm, hn]
  refine f.no_turns (u := fun b ↦ Letter.factor (o b) .a)
    (fun _ ↦ Letter.norm_factor _ _) (fun b ↦
      (isPrimitiveRoot_factor (by have := ho b; omega)).ne_one (ho b))
    z (fun i ↦ ?_) (c := center) (r := r) (fun i ↦ ?_)
  · have he : R.order i = o (s i) := by
      have H := R.turn i
      rw [hs] at H
      cases e : s i <;> norm_num [e, Turn, o, center, leftCenter, rightCenter] at H ⊢ <;>
        exact H
    unfold z turn
    rw [R.step, hs, he]
    dsimp only
    ring
  · have hu := norm_eq_one_of_pow_eq_one (R.pow_eq_one i)
      (Nat.lcm_ne_zero (by omega) (by omega))
    rw [← hs, dist_affine_eq_dist_pullback hu, dist_comm]
    exact mem_closedBall.mp (R.active i)

/-- No raw lower Sturmian itinerary at any radius. -/
theorem no_ray (hm : 1 < m) (hn : 1 < n) (R : ActiveFrameRay m n p r)
    {a : ℝ} (ha : Irrational a) (hp : 0 < a) (ho : a < 1) (x : ℝ) :
    ¬ ∀ i, R.center i = center (bit a x i) :=
  (flippable_bit ha hp ho x).no_ray hm hn R

/-- The actual fivefold return-length record has the interchange property.
Consequently it cannot serve as a raw center sequence, even at a different order. -/
theorem flippable_record {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    Flippable (Physics.Fibonacci.record x) := by
  have e : Physics.Fibonacci.record x = bit Suspension.alpha x := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [Physics.Fibonacci.record_eq hx, Physics.Fibonacci.lower, bit, decide_eq_true_eq]
    push_cast
    rfl
  rw [e]
  exact flippable_bit Suspension.alpha_irrational Suspension.alpha_mem_Ioo.1
    Suspension.alpha_mem_Ioo.2 _

end

end TDCSG.CriticalRadius.Sturmian

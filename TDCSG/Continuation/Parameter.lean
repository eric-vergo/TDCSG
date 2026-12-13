/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.Cost

/-!
# Continuous families of disk motions

A letter selects a centre, radius and unit multiplier, all varying continuously.
Parameters may coincide, radii may vanish, and angles need no choice of argument.
The unrestricted formula is global. Its strict and closed tests are separate data.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped ComplexConjugate

namespace TDCSG.Continuation

noncomputable section

/-- Continuously varying disk rotations, indexed by oriented letters. -/
structure DiskFamily (I T : Type*) [TopologicalSpace T] where
  center : I → T → ℂ
  radius : I → T → ℝ
  phase : I → T → ℂ
  center_cont : ∀ i, Continuous (center i)
  radius_cont : ∀ i, Continuous (radius i)
  phase_cont : ∀ i, Continuous (phase i)
  unit : ∀ i t, ‖phase i t‖ = 1

namespace DiskFamily

variable {I T : Type*} [TopologicalSpace T] (F : DiskFamily I T)

/-- The unrestricted rotation of one letter. -/
def step (i : I) (t : T) (x : ℂ) : ℂ :=
  F.center i t + F.phase i t * (x - F.center i t)

/-- The unrestricted motion, applied in list order. -/
def eval : List I → T → ℂ → ℂ
  | [], _, x => x
  | i :: w, t, x => eval w t (F.step i t x)

/-- The linear coefficient. -/
def slope : List I → T → ℂ
  | [], _ => 1
  | i :: w, t => slope w t * F.phase i t

/-- All disk tests for a chosen comparison, usually strict or weak inequality. -/
def tests (R : ℝ → ℝ → Prop) : List I → T → ℂ → Prop
  | [], _, _ => True
  | i :: w, t, x => R (dist x (F.center i t)) (F.radius i t) ∧ tests R w t (F.step i t x)

theorem eval_append (u v : List I) (t : T) (x : ℂ) :
    F.eval (u ++ v) t x = F.eval v t (F.eval u t x) := by
  induction u generalizing x <;> simp_all [eval]

theorem affine (w : List I) (t : T) (x : ℂ) :
    F.eval w t x = F.slope w t * x + F.eval w t 0 := by
  induction w generalizing x with
  | nil => simp [eval, slope]
  | cons i w ih =>
    rw [eval, eval, ih (F.step i t x), ih (F.step i t 0), slope, step, step]
    ring

theorem norm_slope (w : List I) (t : T) : ‖F.slope w t‖ = 1 := by
  induction w <;> simp_all [slope, F.unit]

theorem isometry_eval (w : List I) (t : T) : Isometry (F.eval w t) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, F.affine w t x, F.affine w t y, add_sub_add_right_eq_sub,
    ← mul_sub, norm_mul, F.norm_slope, one_mul, dist_eq_norm]

/-- The globally defined inverse formula. -/
def back (w : List I) (t : T) (y : ℂ) : ℂ := conj (F.slope w t) * (y - F.eval w t 0)

theorem eval_back (w : List I) (t : T) (y : ℂ) : F.eval w t (F.back w t y) = y := by
  rw [F.affine, back, ← mul_assoc, Complex.mul_conj', F.norm_slope]
  simp

theorem back_eval (w : List I) (t : T) (x : ℂ) : F.back w t (F.eval w t x) = x :=
  (F.isometry_eval w t).injective (F.eval_back w t _)

/-- A test after a prefix is a disk test in source coordinates. -/
theorem tests_iff (R : ℝ → ℝ → Prop) (w : List I) (t : T) (x : ℂ) :
    F.tests R w t x ↔ ∀ u i v, w = u ++ i :: v →
      R (dist x (F.back u t (F.center i t))) (F.radius i t) := by
  have hdist (u : List I) (i : I) (y : ℂ) :
      dist y (F.back u t (F.center i t)) = dist (F.eval u t y) (F.center i t) := by
    rw [← (F.isometry_eval u t).dist_eq y, F.eval_back]
  simp only [hdist]
  induction w generalizing x with
  | nil => simp [tests]
  | cons i w ih =>
    rw [tests]
    constructor
    · rintro ⟨h, hw⟩ (_ | ⟨j, u⟩) k v he
      · simp only [List.nil_append, List.cons.injEq] at he
        rw [← he.1]
        exact h
      · simp only [List.cons_append, List.cons.injEq] at he
        rw [← he.1]
        exact (ih _).mp hw u k v he.2
    · exact fun h ↦ ⟨h [] i w rfl, (ih _).mpr fun u k v he ↦ h (i :: u) k v (by simp [he])⟩

theorem continuous_step (i : I) : Continuous fun p : T × ℂ ↦ F.step i p.1 p.2 :=
  ((F.center_cont i).comp continuous_fst).add (((F.phase_cont i).comp continuous_fst).mul
    (continuous_snd.sub ((F.center_cont i).comp continuous_fst)))

theorem continuous_eval (w : List I) : Continuous fun p : T × ℂ ↦ F.eval w p.1 p.2 := by
  induction w with
  | nil => exact continuous_snd
  | cons i w ih => exact ih.comp (continuous_fst.prodMk (F.continuous_step i))

theorem continuous_slope (w : List I) : Continuous (F.slope w) := by
  induction w with
  | nil => exact continuous_const
  | cons i w ih => exact ih.mul (F.phase_cont i)

theorem continuous_back (w : List I) : Continuous fun p : T × ℂ ↦ F.back w p.1 p.2 :=
  (Complex.continuous_conj.comp ((F.continuous_slope w).comp continuous_fst)).mul
    (continuous_snd.sub ((F.continuous_eval w).comp (continuous_fst.prodMk continuous_const)))

theorem isOpen_strict (w : List I) :
    IsOpen {p : T × ℂ | F.tests (· < ·) w p.1 p.2} := by
  induction w with
  | nil => simp [tests]
  | cons i w ih =>
    exact (isOpen_lt (continuous_snd.dist ((F.center_cont i).comp continuous_fst))
      ((F.radius_cont i).comp continuous_fst)).inter
        (ih.preimage (continuous_fst.prodMk (F.continuous_step i)))

theorem isClosed_weak (w : List I) :
    IsClosed {p : T × ℂ | F.tests (· ≤ ·) w p.1 p.2} := by
  induction w with
  | nil => simp [tests]
  | cons i w ih =>
    exact (isClosed_le (continuous_snd.dist ((F.center_cont i).comp continuous_fst))
      ((F.radius_cont i).comp continuous_fst)).inter
        (ih.preimage (continuous_fst.prodMk (F.continuous_step i)))

/-- Every boundary point of a word domain has at least one exact contact. -/
theorem frontier_contact {w : List I} {p : T × ℂ}
    (hp : p ∈ frontier {q : T × ℂ | F.tests (· < ·) w q.1 q.2}) :
    F.tests (· ≤ ·) w p.1 p.2 ∧ ∃ u i v, w = u ++ i :: v ∧
      dist p.2 (F.back u p.1 (F.center i p.1)) = F.radius i p.1 := by
  have hs : {q : T × ℂ | F.tests (· < ·) w q.1 q.2} ⊆
      {q : T × ℂ | F.tests (· ≤ ·) w q.1 q.2} := by
    intro q h
    exact (F.tests_iff _ _ _ _).mpr fun u i v he ↦
      ((F.tests_iff _ _ _ _).mp h u i v he).le
  have hw := closure_minimal hs (F.isClosed_weak w) hp.1
  refine ⟨hw, ?_⟩
  have hn := hp.2
  rw [(F.isOpen_strict w).interior_eq, mem_ofPred, F.tests_iff] at hn
  push Not at hn
  obtain ⟨u, i, v, he, h⟩ := hn
  exact ⟨u, i, v, he, le_antisymm ((F.tests_iff _ _ _ _).mp hw u i v he) h⟩

/-- A compact parameter path admitting a common strict seed admits a whole
neighborhood of that seed uniformly, also for nearby parameter values. -/
theorem tube {w : List I} {K : Set T} (hK : IsCompact K) {x : ℂ}
    (h : ∀ t ∈ K, F.tests (· < ·) w t x) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ K ⊆ U ∧ x ∈ V ∧
      ∀ t ∈ U, ∀ y ∈ V, F.tests (· < ·) w t y := by
  obtain ⟨U, V, ho, ho', hU, hV, ht⟩ :=
    generalized_tube_lemma hK (isCompact_singleton (x := x)) (F.isOpen_strict w)
      (by rintro ⟨t, y⟩ ⟨ht, hy⟩; change y = x at hy; subst y; exact h t ht)
  exact ⟨U, V, ho, ho', hU, hV rfl, fun t ht' y hy ↦ ht (a := (t, y)) ⟨ht', hy⟩⟩

/-- Equality of endpoint disk data suffices for return of every word, even
if the parameter itself is a lift whose endpoints differ. -/
theorem return_of_data {s t : T} (hc : ∀ i, F.center i s = F.center i t)
    (hr : ∀ i, F.radius i s = F.radius i t) (hu : ∀ i, F.phase i s = F.phase i t)
    (w : List I) (R : ℝ → ℝ → Prop) :
    F.eval w s = F.eval w t ∧ F.back w s = F.back w t ∧ F.tests R w s = F.tests R w t := by
  have aux : F.eval w s = F.eval w t ∧ F.slope w s = F.slope w t ∧
      F.tests R w s = F.tests R w t := by
    induction w with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons i w ih =>
      refine ⟨?_, ?_, ?_⟩
      · funext x
        rw [eval, eval, step, step, hc, hu, ih.1]
      · rw [slope, slope, hu, ih.2.1]
      · funext x
        rw [tests, tests, step, step, hc, hr, hu, ih.2.2]
  refine ⟨aux.1, ?_, aux.2.2⟩
  funext y
  rw [back, back, aux.2.1, aux.1]

/-- With two distinct fixed points the word is the identity. -/
theorem eq_id_of_two_fixed {w : List I} {t : T} {x y : ℂ} (hne : x ≠ y)
    (hx : F.eval w t x = x) (hy : F.eval w t y = y) : F.eval w t = id := by
  rw [F.affine w t x] at hx
  rw [F.affine w t y] at hy
  have h : (F.slope w t - 1) * (x - y) = 0 := by linear_combination hx - hy
  have h₁ := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne))
  funext z
  rw [F.affine, h₁, one_mul, id_eq]
  rw [h₁, one_mul] at hx
  exact add_eq_left.mpr (add_eq_left.mp hx)

/-- Away from unit slope the unique fixed point is a continuous single-valued
function of the parameters. -/
theorem fixed_branch (w : List I) :
    ContinuousOn (fun t ↦ F.eval w t 0 / (1 - F.slope w t)) {t | F.slope w t ≠ 1} ∧
      ∀ t, F.slope w t ≠ 1 → ∀ x,
        F.eval w t x = x ↔ x = F.eval w t 0 / (1 - F.slope w t) := by
  constructor
  · exact ((F.continuous_eval w).comp (continuous_id.prodMk continuous_const)).continuousOn.div
      (continuous_const.sub (F.continuous_slope w)).continuousOn
      fun _ h ↦ sub_ne_zero.mpr (Ne.symm h)
  intro t h x
  rw [F.affine w t x, eq_div_iff (sub_ne_zero.mpr h.symm)]
  constructor <;> intro he <;> linear_combination -he

end DiskFamily

end

end TDCSG.Continuation

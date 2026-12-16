/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.SwitchSynthesis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # Stable menus from a sequence of affine cuts exchanging one link at a time -/

@[expose] public noncomputable section

open Set Real

namespace TDCSG.Tensor.CrossingPower.CutSynthesis

variable {m n : ℕ} {z : Fin m × Site → ℂ} {T : Fin (2 * m) → Word m}

/-- Each row has its own fixed affine line. All witnesses and the exact menu
persist throughout one open neighborhood of the labelled sites. -/
def MovableTable (z : Fin m × Site → ℂ) (T : Fin (2 * m) → Word m) : Prop :=
  ∃ U : Set (Fin m × Site → ℂ), IsOpen U ∧ z ∈ U ∧
    (∀ y ∈ U, Function.Injective y ∧ ∀ v, Realizable y v ↔ ∃ i, v = T i) ∧
    ∀ i, ∃ θ h b, ∀ y ∈ U, StrictCut y θ h (T i) b

theorem MovableTable.at_center (h : MovableTable z T) :
    Function.Injective z ∧ ∀ v, Realizable z v ↔ ∃ i, v = T i := by
  obtain ⟨_, _, hz, hmenu, _⟩ := h
  exact hmenu _ hz

theorem StableTable.movable (h : StableTable z T) : MovableTable z T := by
  obtain ⟨U, ho, hz, hm, hc⟩ := h
  refine ⟨U, ho, hz, hm, fun i ↦ ?_⟩
  obtain ⟨θ, b, hb⟩ := hc i
  exact ⟨θ, 0, b, hb⟩

/-- The positive side initially contains the endpoint labelled `false` of each
link. Before cut `k`, exactly the links indexed below `k` have reversed. -/
@[mk_iff] structure Sweep (p : Fin n × Bool → ℂ) (a h : Fin n → ℝ) : Prop where
  right : ∀ i, (p (i, true)).re < (p (i, false)).re
  split : ∀ k i,
    (p (i, !decide (i < k))).im + a k * (p (i, !decide (i < k))).re < h k ∧
    h k < (p (i, decide (i < k))).im + a k * (p (i, decide (i < k))).re

/-- Convert the two occurrences of each bit into labelled endpoints. -/
def linkLabel (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m) :
    Fin m × Site ≃ Fin (2 * m) × Bool where
  toFun x := (e (x.1, x.2.1), x.2.2 ^^ (x.2.1 && v x.1))
  invFun x := ((e.symm x.1).1, (e.symm x.1).2, x.2 ^^ ((e.symm x.1).2 && v (e.symm x.1).1))
  left_inv := by rintro ⟨j, b, c⟩; simp
  right_inv := by rintro ⟨i, b⟩; simp

namespace Sweep

variable {p : Fin n × Bool → ℂ} {a h : Fin n → ℝ}

/-- Any initial segment of the switches keeps its original witnesses. -/
theorem take (hs : Sweep p a h) (hl : m ≤ n) :
    Sweep (fun x : Fin m × Bool ↦ p (x.1.castLE hl, x.2))
      (fun k ↦ a (k.castLE hl)) (fun k ↦ h (k.castLE hl)) where
  right i := hs.right (i.castLE hl)
  split k i := hs.split (k.castLE hl) (i.castLE hl)

private theorem side (hs : Sweep p a h) (k i : Fin n) (b : Bool) :
    h k < (p (i, b)).im + a k * (p (i, b)).re ↔ b = decide (i < k) := by
  rcases Bool.eq_or_eq_not b (decide (i < k)) with rfl | rfl
  · exact iff_of_true (hs.split k i).2 rfl
  · exact iff_of_false (hs.split k i).1.not_gt (by simp)

/-- The signs of all the displayed cuts distinguish every endpoint. -/
theorem injective (hs : Sweep p a h) : Function.Injective p := by
  rintro ⟨i, b⟩ ⟨j, c⟩ he
  have eq (k) : b = decide (i < k) ↔ c = decide (j < k) := by
    rw [← hs.side, ← hs.side, he]
  have hb : b = c := by
    have h₀ := eq ⟨0, i.val.zero_le.trans_lt i.isLt⟩
    cases b <;> cases c <;>
      simp only [Fin.lt_def, Nat.not_lt_zero, decide_false] at h₀ ⊢ <;> simp_all
  subst c
  have ij : i = j := by
    rcases lt_trichotomy i j with hlt | h | hgt
    · have he' := eq j
      cases b <;> simp [hlt] at he'
    · exact h
    · have he' := eq i
      cases b <;> simp [hgt] at he'
  rw [ij]

private def diff (p : Fin n × Bool → ℂ) (i : Fin n) := p (i, false) - p (i, true)

private theorem pos (hs : Sweep p a h) (i : Fin n) : 0 < (diff p i).re :=
  sub_pos.mpr (hs.right i)

private theorem slopes (hs : Sweep p a h) :
    StrictMono fun i ↦ (diff p i).im / (diff p i).re := by
  intro i j hij
  have hi := hs.split j i
  have hj := hs.split j j
  simp only [hij, decide_true, lt_self_iff_false, decide_false, Bool.not_true, Bool.not_false]
    at hi hj
  refine lt_trans (b := -a j) ((div_lt_iff₀ (hs.pos i)).mpr ?_)
    ((lt_div_iff₀ (hs.pos j)).mpr ?_) <;>
    simp only [diff, Complex.sub_im, Complex.sub_re] <;> linarith

private theorem isOpen_sweep (a h : Fin n → ℝ) :
    IsOpen {p : Fin n × Bool → ℂ | Sweep p a h} := by
  simp only [sweep_iff,
    ofPred_and, ofPred_forall]
  exact IsOpen.inter (isOpen_iInter_of_finite fun _ ↦ isOpen_lt (by fun_prop) (by fun_prop))
    (isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
      IsOpen.inter (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop)))

variable {p : Fin (2 * m) × Bool → ℂ} {a h : Fin (2 * m) → ℝ}

private theorem menu_subset (hs : Sweep p a h) (hm : 0 < m)
    (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m) :
    ∀ w, Realizable (p ∘ linkLabel e v) w → ∃ k : Fin (2 * m), w = walk e v k := by
  have he (x) : switchVector (p ∘ linkLabel e v) v x = diff p (e x) := by
    simp [switchVector, linkLabel, diff, -Bool.not_and]
  apply realizable_mem_walk hm v e
  · simpa only [he] using fun x ↦ hs.pos (e x)
  · simpa only [he, e.apply_symm_apply] using hs.slopes.monotone

/-- A single split at a specified gap gives the corresponding row. -/
theorem strict_of_split (e : Fin m × Bool ≃ Fin (2 * m))
    (v : Word m) (k : Fin (2 * m)) {u t : ℝ}
    (hs : ∀ i : Fin (2 * m),
      (p (i, !decide (i < k))).im + u * (p (i, !decide (i < k))).re < t ∧
      t < (p (i, decide (i < k))).im + u * (p (i, decide (i < k))).re) :
    StrictCut (p ∘ linkLabel e v) (π / 2 - arctan u) (t / √(1 + u ^ 2))
      (walk e v k) (fun j ↦ decide (e (j, false) < k)) := by
  rintro ⟨j, d, c⟩
  have flags : ∀ u b c v f : Bool, c = ((u && (v ^^ b ^^ f)) ^^ b) ↔
      (c ^^ (u && v)) = (if u then f else b) := by decide
  have hp (x : ℂ) : proj (π / 2 - arctan u) x =
      (x.im + u * x.re) / √(1 + u ^ 2) := by
    rw [proj, cos_pi_div_two_sub, sin_pi_div_two_sub, sin_arctan, cos_arctan]
    ring
  have hd : 0 < √(1 + u ^ 2) := by positivity
  have hb : (if d then decide (e (j, true) < k) else decide (e (j, false) < k)) =
      decide (e (j, d) < k) := by cases d <;> rfl
  simp only [mem_oriented, walk, flags, ← Fin.lt_def, hb, Function.comp_apply, linkLabel,
    Equiv.coe_fn_mk, hp, div_lt_div_iff_of_pos_right hd]
  rcases Bool.eq_or_eq_not (c ^^ (d && v j)) (decide (e (j, d) < k)) with h' | h'
  · simp [h', (hs (e (j, d))).2]
  · simp [h', (hs (e (j, d))).1]

/-- A strict exchange at every gap forces the link differences into slope order.
Every labelling then gives a stable exact menu, even for repeated rows. -/
theorem movable (hs : Sweep p a h) (hm : 0 < m)
    (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m) :
    MovableTable (p ∘ linkLabel e v) (fun i ↦ walk e v i.val) := by
  let f := linkLabel e v
  let U := {y : Fin m × Site → ℂ | Sweep (y ∘ f.symm) a h}
  have ho : IsOpen U := (isOpen_sweep a h).preimage
    (show Continuous (fun y : Fin m × Site → ℂ ↦ y ∘ f.symm) from
      continuous_pi fun _ ↦ continuous_apply _)
  have he (y : Fin m × Site → ℂ) : (y ∘ f.symm) ∘ linkLabel e v = y := by
    ext1
    simp [f]
  refine ⟨U, ho, ?_, fun y hy ↦ ?_, fun k ↦ ⟨π / 2 - arctan (a k),
    h k / √(1 + (a k) ^ 2), fun j ↦ decide (e (j, false) < k), fun y hy ↦ ?_⟩⟩
  · change Sweep ((p ∘ linkLabel e v) ∘ f.symm) a h
    simpa [Function.comp_def, f] using hs
  · have hy' : Sweep (y ∘ f.symm) a h := hy
    rw [← he y]
    refine ⟨hy'.injective.comp (linkLabel e v).injective,
      fun w ↦ ⟨hy'.menu_subset hm e v w, ?_⟩⟩
    rintro ⟨k, rfl⟩
    exact ⟨_, _, _, (strict_of_split e v k (hy'.split k)).above_eq⟩
  · have hy' : Sweep (y ∘ f.symm) a h := hy
    rw [← he y]
    exact strict_of_split e v k (hy'.split k)

end Sweep
end TDCSG.Tensor.CrossingPower.CutSynthesis

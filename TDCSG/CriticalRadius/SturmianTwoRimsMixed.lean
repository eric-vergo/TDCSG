/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.SturmianTwoRims
public import TDCSG.CriticalRadius.SturmianStrictMixed
import TDCSG.CriticalRadius.IntervalOrbit

/-!
# Two contacts at mixed orders

Transfer the reversible excursion to signed blocks. Concatenation reverses
the order of the lists. All disk tests and literal turn totals are retained.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.Sturmian

open Physics.SpinMask Walls.MixedSpelling
open Continuation (wordCost_le_iff wordCost_nonneg)

variable {m n : ℕ} {a : ℝ} {h : ℂ} {w : Bool → Word}

namespace Seam

private def Expands (m n : ℕ) (u : Word) (p : List Letter) : Prop :=
  (∀ y, globalWord (m.lcm n) p y = point m n u y) ∧
  ∀ r y, WordValid (m.lcm n) r p y y ↔ Active m n r u y

variable {u v : Word} {p q : List Letter}

private theorem active_append (m n : ℕ) (u v : Word) (r : ℝ) (y : ℂ) :
    Active m n r (v ++ u) y ↔ Active m n r u y ∧ Active m n r v (point m n u y) := by
  induction v with
  | nil => simp [Active]
  | cons b v ih =>
    cases b
    simp only [List.cons_append, Active, ih, point_append, and_assoc]

private theorem Expands.append (hp : Expands m n u p) (hq : Expands m n v q) :
    Expands m n (v ++ u) (p ++ q) := by
  refine ⟨fun y ↦ ?_, fun r y ↦ ?_⟩
  · rw [Family.globalWord_append, hp.1, hq.1, point_append]
  · rw [Family.wordValid_append_iff, hp.2, hp.1, hq.2, active_append]

private theorem Expands.reverse (hp : Expands m n u p) :
    Expands m n (undo u) (p.reverse.map Family.inverseLetter) := by
  have hub : undo (undo u) = u := by
    simp [undo, Function.comp_def]
  have hpb :
      (p.reverse.map Family.inverseLetter).reverse.map Family.inverseLetter = p := by
    have he : Family.inverseLetter ∘ Family.inverseLetter = id := by
      funext l
      cases l <;> rfl
    simp [List.map_map, he]
  have he (y) : globalWord (m.lcm n) p (point m n (undo u) y) = y := by
    rw [hp.1, undo_point]
  have hrev (y) :
      globalWord (m.lcm n) (p.reverse.map Family.inverseLetter) y = point m n (undo u) y := by
    simpa only [he] using Family.globalWord_reverse_inverse (m.lcm n) p (point m n (undo u) y)
  refine ⟨hrev, fun r y ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩⟩
  · have hx := Family.wordValid_reverse_inverse hv
    rw [hpb, hrev, hp.2] at hx
    simpa only [undo_point] using hx.reverse
  · have hx := hv.reverse
    rw [hub, ← hp.2] at hx
    simpa only [he] using Family.wordValid_reverse_inverse hx

private theorem lift_pair {f : Bool → List Letter} (hf : ∀ b, Expands m n (w b) (f b))
    (k : ℕ) :
    ∃ v : Bool → Word, (∀ b, turns (v b) = turns (w b)) ∧
      ∀ b, Expands m n (v b) (pair f k b) := by
  have step_exp : Expands m n (undo (w false) ++ w true) (step f) :=
    (hf true).append (hf false).reverse
  have path_exp (j : ℕ) : ∃ u, Expands m n u (path f j) := by
    induction j with
    | zero => exact ⟨[], fun _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩
    | succ j ih =>
      obtain ⟨u, hu⟩ := ih
      rw [show path f (j + 1) = step f ++ path f j by simp [path, List.replicate_succ]]
      exact ⟨_, step_exp.append hu⟩
  obtain ⟨u, hu⟩ := path_exp k
  let v : Bool → Word := fun b ↦
    if b then (undo u ++ u) ++ w true else w false ++ (undo u ++ u)
  refine ⟨v, fun b ↦ ?_, fun b ↦ ?_⟩
  · cases b <;> simp [v]
  · cases b
    · exact (hu.append hu.reverse).append (hf false)
    · exact (hf true).append (hu.append hu.reverse)

private theorem tracks_iff {f : Bool → List Letter} (hf : ∀ b, Expands m n (w b) (f b))
    (r : ℝ) (s : ℕ → Bool) (z : ℕ → ℂ) :
    Tracks (m.lcm n) r f s z ↔ MixedTracks m n r w s z := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun i ↦ ((hf _).2 _ _).mp (h₁ i), fun i ↦ ?_, h₃⟩
    rw [h₂, IntervalWalk.applyWord_eq_globalWord_of_valid (h₁ i), (hf _).1]
  · rintro ⟨h₁, h₂, h₃⟩
    have valid (i) := ((hf _).2 _ _).mpr (h₁ i)
    refine ⟨valid, fun i ↦ ?_, h₃⟩
    rw [h₂, IntervalWalk.applyWord_eq_globalWord_of_valid (valid i), (hf _).1]

end Seam

open Seam

/-- At mixed orders, both signed turn totals and both global translations
can be held fixed while forcing exactly two consecutive rim-using words at
an arbitrarily expensive attained placement minimum. -/
theorem unbounded_mixed_two_rims (hN : m.lcm n ≠ 0) (ha : Irrational a)
    (hp : 0 < a) (ho : a < 1) (hh : h ≠ 0)
    (hw : ∀ b y, point m n (w b) y = y + (if b then a - 1 else a) • h) (B : ℝ) :
    ∃ v : Bool → Word, (∀ b y, point m n (v b) y = point m n (w b) y) ∧
      (∀ b, turns (v b) = turns (w b)) ∧
      ∃ R > B, IsAlgebraic ℚ R ∧ (R : ℂ) ^ 2 ∈ cyclotomicField (m.lcm n) ∧
      (∀ x r, R ≤ r ↔ ∃ z, MixedTracks m n r v (bit a x) z) ∧
      ∃ c ∈ cyclotomicField (m.lcm n),
        MixedTracks m n R v (bit a (1 - a)) (fun i ↦ c + site h a (1 - a) i) ∧
        ∀ i, (¬ ∃ s < R, Active m n s (v (bit a (1 - a) i)) (c + site h a (1 - a) i)) ↔
          i ≤ 1 := by
  choose f he hv using fun b ↦ expand_mixed hN (w b)
  have hf (b) : Expands m n (w b) (f b) := ⟨he b, hv b⟩
  obtain ⟨k, R, hB, hR, hs, _, hl, c, hc, H, hr⟩ :=
    two_rims (fun b y ↦ (he b y).trans (hw b y)) hN ha hp ho hh B
  obtain ⟨v, ht, h⟩ := lift_pair hf k
  refine ⟨v, fun b y ↦ ?_, ht, R, hB, hR, hs, fun x r ↦ ?_, c, hc,
    (Seam.tracks_iff h _ _ _).mp H, fun i ↦ ?_⟩
  · rw [← (h b).1, global_pair, he]
  · rw [hl]
    exact exists_congr fun z ↦ Seam.tracks_iff h r (bit a x) z
  · rw [← hr i]
    have ub := (wordCost_le_iff H.pos.le).mpr (H.1 i)
    constructor
    · intro hne
      refine ub.eq_or_lt.resolve_right fun hlt ↦ hne ⟨_, hlt, ?_⟩
      exact ((h _).2 _ _).mp ((wordCost_le_iff (wordCost_nonneg _ _ _)).mp le_rfl)
    · rintro heq ⟨s, hlt, hact⟩
      have hvalid := ((h _).2 _ _).mpr hact
      have hle := (wordCost_le_iff (le_max_left 0 s)).mpr
        (hvalid.mono (le_max_right _ _))
      exact (max_lt H.pos hlt).not_ge (heq.ge.trans hle)

end TDCSG.CriticalRadius.Sturmian

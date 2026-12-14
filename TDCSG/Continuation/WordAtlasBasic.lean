/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.Cost
public import TDCSG.Continuation.Residue
import TDCSG.CriticalRadius.ChordReach
import TDCSG.Family.RepeatWord

/-!
# Residue patches with physical changes of coordinates

Use the same two clockwise tenfold turns at radius two throughout the atlas.
Coordinates for the turns are physical displacements. Coordinates for the
residue characters divide these displacements by the common radius.
-/

@[expose] public section

open Filter Metric Set Topology TDCSG.CriticalRadius TDCSG.Family

namespace TDCSG.Continuation.AnalyticPath

noncomputable section

/-- An affine translation by a word with slack at the origin. -/
structure WordTranslation where
  center : ℂ
  word : List Letter
  forward : ∀ l ∈ word, l = .a ∨ l = .b
  valid : WordValid 10 (7 / 4) word 0 0
  shift : ∀ z, globalWord 10 word z = z + center

namespace WordTranslation

/-- Replace each negative letter by nine positive turns at the same centre. -/
def expand : Letter → List Letter
  | .a => [.a]
  | .b => [.b]
  | .aInv => List.replicate 9 .a
  | .bInv => List.replicate 9 .b

/-- Chronological letters for the change from the first local frame to the second. -/
def change (p q : WordTranslation) :=
  p.word ++ (q.word.reverse.map inverseLetter).flatMap expand

end WordTranslation

/-- One time patch, using the same algebra as the rest of the atlas. -/
structure WordPatch (D : ResidueChart) where
  times : Set unitInterval
  move : WordTranslation
  a : D.A

namespace WordPatch

variable {D : ResidueChart}

/-- Displacement in the physical plane. -/
def offset (p : WordPatch D) (N : ℕ) (z : ℂ) := z / N - p.move.center

/-- The open disk in the original path coordinates. -/
def disk (p : WordPatch D) (N : ℕ) (δ : ℝ) := {z | ‖p.offset N z‖ < δ}

/-- Pull the scalar residue back to the original path coordinates. -/
def read (p : WordPatch D) (N : ℕ) (δ : ℝ) (z : ℂ) :=
  D.value p.a (p.offset N z / δ)

/-- Compare residues after applying the actual disk word throughout the lens. -/
def agrees (p q : WordPatch D) (N : ℕ) (δ : ℝ) : Prop :=
  ∀ z ∈ p.disk N δ ∩ q.disk N δ,
    p.read N δ z = D.value q.a (applyWord 10 2 (p.move.change q.move) (p.offset N z) / δ)

end WordPatch

/-- A finite open time cover with common scale, radius, algebra and disk generators.
Only simultaneous patches are required to agree. -/
def WordAtlasOn {x y : ℂ} (D : ResidueChart) (γ : Path x y) (a : Germ (𝓝 x) ℂ)
    (b : Germ (𝓝 y) ℂ) (N : ℕ) (δ : ℝ) (S : Finset (WordPatch D)) : Prop :=
  0 < N ∧ (∀ t, ‖γ t / (N : ℂ)‖ < 1 / 2) ∧ 0 < δ ∧ δ ≤ 1 / 8 ∧
    (∀ t, ∃ p ∈ S, t ∈ p.times) ∧
    (∀ p ∈ S, IsOpen p.times ∧ MapsTo γ p.times (p.disk N δ)) ∧
    (∀ p ∈ S, ∀ q ∈ S, (p.times ∩ q.times).Nonempty → p.agrees q N δ) ∧
    (∀ p ∈ S, 0 ∈ p.times → (p.read N δ : Germ (𝓝 x) ℂ) = a) ∧
    (∀ p ∈ S, 1 ∈ p.times → (p.read N δ : Germ (𝓝 y) ℂ) = b)

/-- Existence of an atlas at a specified integer scale and common radius. -/
def WordAtlas {x y : ℂ} (D : ResidueChart) (γ : Path x y) (a : Germ (𝓝 x) ℂ)
    (b : Germ (𝓝 y) ℂ) (N : ℕ) (δ : ℝ) : Prop :=
  ∃ S, WordAtlasOn D γ a b N δ S

/-- The word test with unspecified scale and radius. -/
def WordTransport {x y : ℂ} (D : ResidueChart) (γ : Path x y) (a : Germ (𝓝 x) ℂ)
    (b : Germ (𝓝 y) ℂ) : Prop :=
  ∃ N δ, WordAtlas D γ a b N δ

/-- One algebra chosen before any path. The integer is chosen before either germ.
For a lift every sufficiently small positive radius works. -/
def UniversalWordChart (D : ResidueChart) : Prop :=
  D.disk = ball 0 1 ∧ (∀ c, ¬ IsUnit (D.Z - algebraMap ℂ D.A c) ↔ c ∈ closedBall 0 1) ∧
    ∀ {x y : ℂ} (γ : Path x y), ∃ N : ℕ, 0 < N ∧ (∀ t, ‖γ t / (N : ℂ)‖ < 1 / 2) ∧
      ∀ (a : Germ (𝓝 x) ℂ) (b : Germ (𝓝 y) ℂ),
        (Lift γ a b ↔ WordTransport D γ a b) ∧
        (Lift γ a b → ∃ ε > 0, ∀ δ : ℝ, 0 < δ → δ ≤ ε → WordAtlas D γ a b N δ)

namespace WordTranslation

variable {u : ℂ} {r : ℝ}

private theorem repeat_turn (l : Letter) (k : ℕ) (z : ℂ) :
    globalWord 10 (List.replicate k l) z = l.center + l.factor 10 ^ k * (z - l.center) ∧
    ∀ s, z ∈ closedBall l.center s → WordValid 10 s (List.replicate k l) z z := by
  induction k generalizing z with
  | zero => simp [globalWord, WordValid]
  | succ k ih =>
    rw [List.replicate_succ]
    constructor
    · rw [globalWord, (ih _).1, Letter.glob, add_sub_cancel_left, pow_succ, mul_assoc]
    · intro s hz
      exact ⟨hz, hz, (ih _).2 s (by rwa [mem_closedBall, l.dist_glob, ← mem_closedBall])⟩

private theorem expand_spec (l : Letter) (z : ℂ) :
    globalWord 10 (expand l) z = l.glob 10 z ∧
    ∀ s, z ∈ closedBall l.center s → WordValid 10 s (expand l) z z := by
  have h : Letter.factor 10 .a ^ 9 = (Letter.factor 10 .a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    exact exp_rotationAngle_pow_self (by decide : 10 ≠ 0)
  have he : Letter.factor 10 .a ^ 9 = Letter.factor 10 .aInv := by
    rw [h]
    simp only [Letter.factor, Complex.exp_neg, inv_inv]
  cases l with
  | a | b => exact ⟨rfl, fun _ hz ↦ ⟨hz, hz, trivial⟩⟩
  | aInv => exact ⟨by rw [expand, (repeat_turn _ _ _).1, he]; rfl, (repeat_turn .a 9 z).2⟩
  | bInv =>
    have he' : Letter.factor 10 .b ^ 9 = Letter.factor 10 .bInv := he
    exact ⟨by rw [expand, (repeat_turn _ _ _).1, he']; rfl, (repeat_turn .b 9 z).2⟩

theorem global_expand (w : List Letter) (z : ℂ) :
    globalWord 10 (w.flatMap expand) z = globalWord 10 w z := by
  induction w generalizing z with
  | nil => rfl
  | cons l w ih => rw [List.flatMap_cons, globalWord_append, ih, (expand_spec _ _).1]; rfl

theorem valid_expand {w : List Letter} (h : WordValid 10 r w u u) :
    WordValid 10 r (w.flatMap expand) u u := by
  induction w generalizing u with
  | nil => trivial
  | cons l w ih =>
    rw [List.flatMap_cons, wordValid_append_iff, (expand_spec _ _).1]
    exact ⟨(expand_spec _ _).2 _ h.1, ih h.2.2⟩

theorem forward_expand (w : List Letter) : ∀ l ∈ w.flatMap expand, l = .a ∨ l = .b := by
  intro l hl
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hl
  cases k <;> simp [expand] at hk <;> simp [hk]

private theorem actual {w : List Letter} (h : WordValid 10 (15 / 8) w u u) :
    applyWord 10 2 w u = globalWord 10 w u := by
  simpa using applyWord_segment (h.mono (show (15 / 8 : ℝ) ≤ 2 by norm_num))
    (s := 0) ⟨le_rfl, zero_le_one⟩

variable (p q : WordTranslation)

/-- The same word works throughout the closed displacement disk. -/
theorem valid_ball (hu : ‖u‖ ≤ 1 / 8) : WordValid 10 (15 / 8) p.word u u := by
  have h := wordValid_add (v := u) p.valid
  rw [zero_add] at h
  exact h.mono (by linarith)

theorem apply_ball (hu : ‖u‖ ≤ 1 / 8) : applyWord 10 2 p.word u = u + p.center :=
  (actual (p.valid_ball hu)).trans (p.shift u)

theorem forward_change : ∀ l ∈ p.change q, l = .a ∨ l = .b :=
  fun l hl ↦ (List.mem_append.mp hl).elim (p.forward l) (forward_expand _ l)

theorem global_change (u : ℂ) : globalWord 10 (p.change q) u = u + p.center - q.center := by
  have he : globalWord 10 p.word u = globalWord 10 q.word (u + p.center - q.center) := by
    rw [p.shift, q.shift, sub_add_cancel]
  rw [change, globalWord_append, global_expand, he, globalWord_reverse_inverse]

/-- On the entire closed lens the transition is admissible with uniform slack
and the actual disk permutations give the prescribed change of coordinates. -/
theorem strict_change (hu : ‖u‖ ≤ 1 / 8) (hv : ‖u + p.center - q.center‖ ≤ 1 / 8) :
    WordValid 10 (15 / 8) (p.change q) u u ∧
    applyWord 10 2 (p.change q) u = u + p.center - q.center := by
  have h : WordValid 10 (15 / 8) (p.change q) u u := by
    rw [change, wordValid_append_iff]
    refine ⟨p.valid_ball hu, valid_expand ?_⟩
    have hi := wordValid_reverse_inverse (q.valid_ball hv)
    rwa [q.shift, sub_add_cancel, ← p.shift] at hi
  exact ⟨h, (actual h).trans (p.global_change q u)⟩

/-- Concatenate changes along an arbitrary finite chain of frames. -/
def chain (p : WordTranslation) : List WordTranslation → List Letter
  | [] => []
  | q :: qs => p.change q ++ q.chain qs

/-- The affine changes telescope globally, even when successive overlaps
do not share a single common point. -/
theorem global_chain (qs : List WordTranslation) (u : ℂ) :
    globalWord 10 (p.chain qs) u = u + p.center - (qs.getLastD p).center := by
  induction qs generalizing p u with
  | nil => simp [chain, globalWord]
  | cons q qs ih =>
    rw [chain, globalWord_append, ih, global_change]
    cases qs <;> simp [List.getLastD]

private theorem repeat_disk (l : Letter) (k : ℕ) (z : ℂ) :
    applyWord 10 2 (List.replicate k l) z = (l.perm 10 2)^[k] z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, applyWord, ih, Function.iterate_succ_apply]

private theorem undo_disk (l : Letter) (z : ℂ) :
    l.perm 10 2 (applyWord 10 2 (expand (inverseLetter l)) z) = z := by
  have he (c : ℂ) : diskPerm 10 c 2 ((diskPerm 10 c 2)^[9] z) = z := by
    change diskRotation 10 c 2 ((diskRotation 10 c 2)^[9] z) = z
    rw [← Function.iterate_succ_apply' (diskRotation 10 c 2),
      iterate_diskRotation_self (by decide : 10 ≠ 0)]
    rfl
  cases l with
  | a => rw [inverseLetter, expand, repeat_disk]; exact he _
  | b => rw [inverseLetter, expand, repeat_disk]; exact he _
  | aInv => exact (permA 10 2).symm_apply_apply z
  | bInv => exact (permB 10 2).symm_apply_apply z

private theorem undo_word (w : List Letter) (z : ℂ) :
    applyWord 10 2 w (applyWord 10 2 ((w.reverse.map inverseLetter).flatMap expand) z) = z := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [List.reverse_cons, List.map_append, List.flatMap_append, List.map_singleton,
      List.flatMap_singleton, applyWord_append, applyWord, undo_disk, ih]

private theorem injective_word (w : List Letter) : Function.Injective (applyWord 10 2 w) := by
  induction w with
  | nil => exact Function.injective_id
  | cons l w ih => exact ih.comp (l.perm 10 2).injective

/-- The physical permutation for any chain is the same as for the direct
transition, even away from the lenses where the words act by translations. -/
theorem apply_chain (p : WordTranslation) (qs : List WordTranslation) (u : ℂ) :
    applyWord 10 2 (qs.getLastD p).word (applyWord 10 2 (p.chain qs) u) =
      applyWord 10 2 p.word u := by
  induction qs generalizing p u with
  | nil => rfl
  | cons q qs ih =>
    have he : (q :: qs).getLastD p = qs.getLastD q := by cases qs <;> rfl
    rw [he, chain, applyWord_append, ih, change, applyWord_append, undo_word]

/-- Returning to the initial frame gives the identity on the entire plane.
The scalar residues may nevertheless have changed sheets. -/
theorem apply_cycle (p : WordTranslation) (qs : List WordTranslation) (u : ℂ) :
    applyWord 10 2 (p.chain (qs ++ [p])) u = u := by
  apply injective_word p.word
  simpa using p.apply_chain (qs ++ [p]) u

end WordTranslation

end

end TDCSG.Continuation.AnalyticPath

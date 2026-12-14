/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.SevenFrontierArithmetic

/-!
# Checking finite traps on subarcs of the order-seven frontier

A trap lists exact affine states and destinations for the seven switches.
A zero destination requires a strict distance test excluding the entire arc.
Positive destinations are row numbers starting at one. Blocks of rows can
be checked independently without changing the common trap.
-/

@[expose] public section

open Complex TDCSG.CriticalRadius.FoldedWalk

namespace TDCSG.Seven.Frontier

/-- A trap for all legal folded switches from `z` at radius `R`. -/
def Trapped (R : ℝ) (z : ℂ) : Prop :=
  ∃ S : Set ℂ, S.Finite ∧ z ∈ S ∧ ∀ x ∈ S, ∀ k : ℕ, k < 7 →
    ‖zeta 7 ^ k - x‖ ≤ R → zeta 7 ^ k - x ∈ S

/-- The part of the scaled right semicircle whose ordinate is in `[lo,hi]`. -/
def Covered (r lo hi : ℕ) : Prop :=
  ∀ z : ℂ, scale * ‖z‖ = (r : ℝ) → 0 ≤ z.re →
    lo ≤ (scale : ℝ) * z.im → (scale : ℝ) * z.im ≤ hi → Trapped ‖z‖ z

theorem Covered.join {r lo mid hi : ℕ} (h : Covered r lo mid) (h' : Covered r mid hi) :
    Covered r lo hi := by
  intro z hz hx hlo hhi
  rcases le_total ((scale : ℝ) * z.im) mid with hmid | hmid
  · exact h z hz hx hlo hmid
  · exact h' z hz hx hmid hhi

/-- A rectangular enclosure of the arc, contained in a disk of radius `δ`. -/
def encloses (r lo hi x y dx dy δ : ℕ) : Bool :=
  decide ((x - dx) ^ 2 + hi ^ 2 ≤ r ^ 2 ∧ r ^ 2 ≤ (x + dx) ^ 2 + lo ^ 2 ∧
    y ≤ lo + dy ∧ hi ≤ y + dy ∧ dx ^ 2 + dy ^ 2 ≤ δ ^ 2)

private theorem enclosure {r lo hi x y dx dy δ : ℕ}
    (h : encloses r lo hi x y dx dy δ = true) {z : ℂ}
    (hz : scale * ‖z‖ = (r : ℝ)) (hx : 0 ≤ z.re)
    (hl : lo ≤ (scale : ℝ) * z.im) (hu : (scale : ℝ) * z.im ≤ hi) :
    ‖(scale : ℂ) * z - coord x y‖ ≤ δ := by
  have hd := of_decide_eq_true h
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hd
  let a := (scale : ℝ) * z.re
  let b := (scale : ℝ) * z.im
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hx
  have hb : 0 ≤ b := (Nat.cast_nonneg _).trans hl
  have hs : a ^ 2 + b ^ 2 = (r : ℝ) ^ 2 := by
    rw [← hz, mul_pow _ ‖z‖, Complex.sq_norm, normSq_apply]
    unfold a b
    ring
  have h₁' : ((x - dx : ℕ) : ℝ) ^ 2 + (hi : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by exact_mod_cast h₁
  have h₂' : (r : ℝ) ^ 2 ≤ ((x : ℝ) + dx) ^ 2 + (lo : ℝ) ^ 2 := by exact_mod_cast h₂
  have hx₁ : (x : ℝ) - dx ≤ a := by
    have hcast : (x : ℝ) - dx ≤ ((x - dx : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show x ≤ x - dx + dx by omega)
    refine hcast.trans ?_
    apply le_of_sq_le_sq _ ha
    linarith only [h₁', hs, pow_le_pow_left₀ hb hu 2]
  have hx₂ : a ≤ (x : ℝ) + dx := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [h₂', hs, pow_le_pow_left₀ (Nat.cast_nonneg lo) hl 2]
  have hy₁ : (y : ℝ) ≤ lo + (dy : ℝ) := by exact_mod_cast h₃
  have hy₂ : (hi : ℝ) ≤ y + (dy : ℝ) := by exact_mod_cast h₄
  have hd' : (dx : ℝ) ^ 2 + (dy : ℝ) ^ 2 ≤ (δ : ℝ) ^ 2 := by exact_mod_cast h₅
  have hab : (a - x) ^ 2 + (b - y) ^ 2 ≤ (δ : ℝ) ^ 2 := by
    apply le_trans _ hd'
    apply add_le_add
    · apply sq_le_sq.mpr
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) dx), abs_le]
      constructor <;> linarith
    · apply sq_le_sq.mpr
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) dy), abs_le]
      unfold b
      constructor <;> linarith
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  rw [Complex.sq_norm]
  simpa [normSq_apply, coord, a, b, pow_two] using hab

/-- Each row occupies 128 bits, with seven 12-bit destinations above bit 43. -/
def read (t i : ℕ) : ℕ := t >>> (128 * i)

/-- Verify one row, including all the successor references or rejections. -/
def checkOne (t n x y radius i : ℕ) : Bool :=
  let row := read t i
  let v := decode row
  let a := v.X x
  let b := v.Y y
  [0, 1, 2, 3, 4, 5, 6].all fun k ↦
    let target := (row >>> (44 + 12 * k)) % 4096
    if target == 0 then decide ((radius : ℤ) ^ 2 < (a - (dir k).1) ^ 2 + (b - (dir k).2) ^ 2)
    else (target ≤ n) && v.follows (decode (read t (target - 1))) k

/-- The rows in the half-open interval satisfy the one-step test. -/
def Verified (t n x y radius first last : ℕ) : Prop :=
  ∀ i, first ≤ i → i < last → checkOne t n x y radius i = true

/-- Check a block starting at the given row. -/
def check (t n x y radius first : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkOne t n x y radius (first + k) && check t n x y radius first k

theorem Verified.of_check {t n x y radius first last : ℕ}
    (h : check t n x y radius first (last - first) = true) :
    Verified t n x y radius first last := by
  intro i hi hi'
  have aux (k : ℕ) (hk : check t n x y radius first k = true) (hlt : i < first + k) :
      checkOne t n x y radius i = true := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [check, Bool.and_eq_true] at hk
      rcases eq_or_ne i (first + k) with he | he
      · exact he.symm ▸ hk.1
      · exact ih hk.2 (by omega)
  exact aux _ h (by omega)

theorem Verified.join {t n x y radius first mid last : ℕ}
    (h : Verified t n x y radius first mid) (h' : Verified t n x y radius mid last) :
    Verified t n x y radius first last := by
  intro i hi hi'
  rcases lt_or_ge i mid with hmid | hmid
  · exact h i hi hmid
  · exact h' i hmid hi'

private theorem checked_step {t n x y δ r i k : ℕ}
    (h : checkOne t n x y (r + δ + 1000) i = true)
    {z : ℂ} (hz : ‖(scale : ℂ) * z - coord x y‖ ≤ δ) (hk : k < 7)
    (hs : scale * ‖zeta 7 ^ k - (decode (read t i)).eval z‖ ≤ (r : ℝ)) :
    ∃ j < n, (decode (read t j)).eval z = zeta 7 ^ k - (decode (read t i)).eval z := by
  unfold checkOne at h
  have h' := List.all_eq_true.mp h k (by interval_cases k <;> decide)
  dsimp only at h'
  split at h'
  · exact ((not_lt.mpr (Vertex.near_of_step _ hk hz hs)) (of_decide_eq_true h')).elim
  · rename_i he
    have hne := mt beq_iff_eq.mpr he
    rw [Bool.and_eq_true, decide_eq_true_eq] at h'
    exact ⟨_, by omega, Vertex.eval_follows hk h'.2 z⟩

/-- The low digits of row zero encode the unaltered seed. -/
def starts (t : ℕ) : Bool :=
  let v := decode (read t 0)
  !v.neg && (v.a == 32) && (v.b == 32) && (v.c == 32) && (v.d == 32) &&
    (v.e == 32) && (v.f == 32) && (v.g == 32)

private theorem eval_first {t : ℕ} (h : starts t = true) (z : ℂ) :
    (decode (read t 0)).eval z = z := by
  unfold starts at h
  generalize decode (read t 0) = v at *
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, ha⟩, hb⟩, hc⟩, hd⟩, he⟩, hf⟩, hg⟩ := h
  simp [Vertex.eval, Fin.sum_univ_succ, Vertex.digit, hs, ha, hb, hc, hd, he, hf, hg]

/-- Soundness of the integer certificate for a closed interval of seed ordinates. -/
theorem covered_of_verified (r lo hi x y dx dy δ n t : ℕ)
    (hbox : encloses r lo hi x y dx dy δ = true) (hn : 0 < n) (ht : starts t = true)
    (h : Verified t n x y (r + δ + 1000) 0 n) : Covered r lo hi := by
  intro z hz hx hlo hhi
  have he := enclosure hbox hz hx hlo hhi
  let f (i : Fin n) := (decode (read t i)).eval z
  refine ⟨Set.range f, Set.finite_range _, ⟨⟨0, hn⟩, eval_first ht z⟩, ?_⟩
  rintro _ ⟨i, rfl⟩ k hk hs
  have hstep := (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg scale)).trans_eq hz
  obtain ⟨j, hj, h'⟩ := checked_step (h i (Nat.zero_le _) i.isLt) he hk hstep
  exact ⟨⟨j, hj⟩, h'⟩

end TDCSG.Seven.Frontier

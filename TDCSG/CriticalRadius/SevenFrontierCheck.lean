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

/-- Each row occupies 144 bits, with seven 14-bit destinations above bit 43. -/
def read (t i : ℕ) : ℕ := (t >>> (144 * i)) &&& ((1 <<< 144) - 1)

/-- Verify one row, including all the successor references or rejections. -/
def checkOne (t n x y radius i : ℕ) : Bool :=
  let row := read t i
  let v := decode row
  let a := v.X x
  let b := v.Y y
  [0, 1, 2, 3, 4, 5, 6].all fun k ↦
    let target := (row >>> (44 + 14 * k)) % 16384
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

/-- What the test of one direction says when the successor is close enough: the reference is to a
row of the table, and that row follows. -/
private theorem destination {n m : ℕ} {a b : ℤ} {p : Bool}
    (h : (if m == 0 then decide (a < b) else decide (m ≤ n) && p) = true) (hab : b ≤ a) :
    m - 1 < n ∧ p = true := by
  split at h
  · exact absurd (of_decide_eq_true h) (not_lt.mpr hab)
  · rename_i hm
    have hm₀ : m ≠ 0 := mt beq_iff_eq.mpr hm
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨by omega, h.2⟩

private theorem checked_step {t n x y δ r i k : ℕ}
    (h : checkOne t n x y (r + δ + 1000) i = true)
    {z : ℂ} (hz : ‖(scale : ℂ) * z - coord x y‖ ≤ δ) (hk : k < 7)
    (hs : scale * ‖zeta 7 ^ k - (decode (read t i)).eval z‖ ≤ (r : ℝ)) :
    ∃ j < n, (decode (read t j)).eval z = zeta 7 ^ k - (decode (read t i)).eval z := by
  have hstep := List.all_eq_true.mp h k (by interval_cases k <;> decide)
  obtain ⟨hj, hf⟩ := destination hstep (Vertex.near_of_step _ hk hz hs)
  exact ⟨_, hj, Vertex.eval_follows hk hf z⟩

/-- A verified switch table with its scaled centre and allowed displacement. -/
structure Table (r : ℕ) where
  x : ℕ
  y : ℕ
  δ : ℕ
  n : ℕ
  t : ℕ
  ok : Verified t n x y (r + δ + 1000) 0 n

variable {r : ℕ}

/-- A disk around `(x,y)` fits inside the image of the table's disk under row `i`.
Allow 896 units for the approximate coordinates of the image centre. -/
def Table.receives (T : Table r) (i x y δ : ℕ) : Bool :=
  let v := decode (read T.t i)
  let d := (T.δ : ℤ) - δ - 896
  decide (i < T.n ∧ 0 ≤ d ∧ ((x : ℤ) - v.X T.x) ^ 2 + ((y : ℤ) - v.Y T.y) ^ 2 ≤ d ^ 2)

private theorem invert (v : Vertex) (a z : ℂ) :
    ∃ w, v.eval w = z ∧ ‖w - a‖ = ‖z - v.eval a‖ := by
  refine ⟨a + (if v.neg then -(z - v.eval a) else z - v.eval a), ?_, ?_⟩
  · cases h : v.neg <;> simp only [Vertex.eval, h, Bool.false_eq_true, ↓reduceIte] <;> ring
  · rw [add_sub_cancel_left]
    split <;> simp only [norm_neg]

/-- Any row, including a noninitial row, can trap all seeds of a sufficiently small arc.
Pull each seed back through the row's isometry and evaluate the full table there. -/
theorem Table.cover (T : Table r) (lo hi x y dx dy δ i : ℕ)
    (hbox : encloses r lo hi x y dx dy δ = true)
    (hrow : T.receives i x y δ = true) : Covered r lo hi := by
  intro z hz hx hlo hhi
  have he := enclosure hbox hz hx hlo hhi
  obtain ⟨hi, hd, hs⟩ := of_decide_eq_true hrow
  let v := decode (read T.t i)
  let b := coord (v.X T.x) (v.Y T.y)
  let d := (T.δ : ℤ) - δ - 896
  have hd' : 0 ≤ (d : ℝ) := by
    have hd₀ : 0 ≤ d := hd
    exact_mod_cast hd₀
  have hb : ‖coord x y - b‖ ≤ (d : ℝ) := by
    apply le_of_sq_le_sq _ hd'
    unfold b
    rw [coord_sub, coord_sq]
    simpa only [Int.cast_add, Int.cast_pow] using (Int.cast_le.mpr hs : (↑_ : ℝ) ≤ ↑_)
  let a := coord T.x T.y / (scale : ℂ)
  have ha : (scale : ℂ) * a = coord T.x T.y := by
    exact mul_div_cancel₀ _ (by norm_num [scale])
  have hv : ‖(scale : ℂ) * v.eval a - b‖ ≤ (0 : ℕ) + (896 : ℝ) :=
    Vertex.eval_error _ (by rw [ha]; simp)
  obtain ⟨w, hw, hw'⟩ := invert v a z
  have hδ : ‖(scale : ℂ) * w - coord T.x T.y‖ ≤ T.δ := by
    rw [← ha, ← mul_sub, norm_mul, hw', ← norm_mul, mul_sub]
    apply (norm_sub_le_norm_sub_add_norm_sub _ b _).trans
    rw [norm_sub_rev b]
    have he' := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he hb)
    unfold d at he'
    push_cast at he' hv
    linarith
  let f (j : Fin T.n) := (decode (read T.t j)).eval w
  refine ⟨Set.range f, Set.finite_range _, ⟨⟨i, hi⟩, hw⟩, ?_⟩
  rintro _ ⟨j, rfl⟩ k hk hs
  have hstep := (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg scale)).trans_eq hz
  obtain ⟨l, hl, h'⟩ := checked_step (T.ok j (Nat.zero_le _) j.isLt) hδ hk hstep
  exact ⟨⟨l, hl⟩, h'⟩

end TDCSG.Seven.Frontier

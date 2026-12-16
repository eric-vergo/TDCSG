/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.CapacitySynthesisBasic
public import TDCSG.CriticalRadius.LineDichotomy

/-! # Off-line cost of a binary register -/

@[expose] public noncomputable section

open TDCSG.Tiling TDCSG.Tiling.Distance TDCSG.CriticalRadius
open scoped ComplexConjugate

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

variable {m k : ℕ} {z : Fin m × Site → ℂ}

open scoped Classical in
/-- Number of physical sites outside the prescribed real affine line. -/
def offLine (z : Fin m × Site → ℂ) (l : ℂ × ℂ) : ℕ :=
  (Finset.univ.filter fun x ↦ z x ∉ realAffineLine l).card

namespace OffLine

/-- Opposite integer abscissas, with the final two pairs entirely on the axis. -/
def strip (x : Fin (2 * m) × Bool) : ℂ :=
  if x.2 then ⟨x.1.val + 1, if x.1.val + 2 < 2 * m then 1 else 0⟩
  else ⟨-(x.1.val + 1 : ℝ), 0⟩

theorem strip_injective : Function.Injective (strip (m := m)) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have he := congrArg Complex.re h
  cases a <;> cases b <;> simp only [strip, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq,
    and_true, and_false, neg_inj, add_left_inj, Nat.cast_inj] at he ⊢ <;> first
    | exact Fin.ext he
    | linarith [(Nat.cast_nonneg (α := ℝ) i.val), (Nat.cast_nonneg (α := ℝ) j.val)]

/-- Grouping for the usual interval table. -/
def placement (m : ℕ) := strip ∘ linkLabel (FiniteSwitch.twice m) (fun _ ↦ false)

theorem lattice (x : Fin m × Site) :
    ∃ n : ℤ, (placement m x).re = n ∧
      ((placement m x).im = 0 ∨ (placement m x).im = 1) := by
  simp only [placement, Function.comp_apply]
  generalize linkLabel (FiniteSwitch.twice m) (fun _ ↦ false) x = y
  obtain ⟨i, b⟩ := y
  cases b
  · exact ⟨-((i.val : ℤ) + 1), by simp [strip]⟩
  · refine ⟨(i.val : ℤ) + 1, by simp [strip], ?_⟩
    simp [strip]
    omega

private theorem axis (x : ℂ) : x ∈ realAffineLine (0, 1) ↔ x.im = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    simp
  · exact fun h ↦ ⟨x.re, by apply Complex.ext <;> simp [h]⟩

theorem strip_count (hm : 1 ≤ m) : offLine (placement m) (0, 1) + 2 = 2 * m := by
  classical
  let e := linkLabel (FiniteSwitch.twice m) (fun _ ↦ false)
  let s := Finset.univ.filter fun x ↦ placement m x ∉ realAffineLine (0, 1)
  have hmem (x) : x ∈ s ↔ (e x).2 = true ∧ (e x).1.val + 2 < 2 * m := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, axis, placement,
      Function.comp_apply]
    generalize e x = y
    obtain ⟨i, b⟩ := y
    cases b <;> simp [strip]
  suffices s.card = (Finset.range (2 * m - 2)).card by
    rw [Finset.card_range] at this
    change s.card + 2 = _
    omega
  refine Finset.card_bij (fun x _ ↦ (e x).1.val) (fun x hx ↦ Finset.mem_range.mpr ?_)
    (fun x hx y hy he ↦ e.injective (Prod.ext (Fin.ext he)
      (((hmem x).mp hx).1.trans ((hmem y).mp hy).1.symm))) ?_
  · have := ((hmem x).mp hx).2
    omega
  · intro i hi
    have := Finset.mem_range.mp hi
    refine ⟨e.symm (⟨i, by omega⟩, true), ?_, ?_⟩
    · simp [hmem]
      omega
    · simp

theorem strip_row (r : Fin (2 * m)) (hr : r.val + 2 ≤ 2 * m) :
    Realizable (placement m) (PatternSynthesis.row r) := by
  let a := 2 * (r.val : ℝ) + 1
  have ha : 0 < a := by unfold a; positivity
  rw [← FiniteSwitch.twice_walk]
  refine ⟨_, _, _, (Sweep.strict_of_split (p := strip) _ _ r
    (u := -1 / a) (t := 1 / 2) ?_).above_eq⟩
  intro i
  have scaling (x y : ℝ) :
      y + -1 / a * x < 1 / 2 ↔ y * a - x < a / 2 := by
    rw [div_mul_eq_mul_div, ← lt_sub_iff_add_lt', neg_one_mul, div_lt_iff₀ ha]
    constructor <;> intro h <;> linarith
  have scaling' (x y : ℝ) :
      1 / 2 < y + -1 / a * x ↔ a / 2 < y * a - x := by
    rw [div_mul_eq_mul_div, ← sub_lt_iff_lt_add', neg_one_mul, lt_div_iff₀ ha]
    constructor <;> intro h <;> linarith
  rw [scaling, scaling']
  by_cases h : i < r
  · have hi : (i.val : ℝ) + 1 ≤ r.val := by exact_mod_cast (show i.val + 1 ≤ r.val by omega)
    simp [h, strip, show i.val + 2 < 2 * m by omega, a]
    constructor <;> linarith
  · have hi : (r.val : ℝ) ≤ i.val := by exact_mod_cast (show r.val ≤ i.val by omega)
    simp [h, strip, a]
    split <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]


/-- The two integer rows attain a saving of two sites at every positive dimension. -/
theorem strip_encodes (hk : 0 < k) : Encodes (placement (2 * k)) k := by
  suffices ∀ m, m = 2 * k → Encodes (placement m) (m / 2) by
    simpa using this _ rfl
  intro m hm
  refine ⟨PatternCapacity.column m, PatternCapacity.isCode m, ?_,
    PatternCapacity.recoverable (by omega)⟩
  intro i w hw
  have he : ∃ b, w = PatternCapacity.word m i b := by
    unfold PatternCapacity.column at hw
    split at hw
    · rename_i h
      exact h.elim (fun h ↦ ⟨false, h⟩) (fun h ↦ ⟨true, h⟩)
    · contradiction
  obtain ⟨b, rfl⟩ := he
  let t : Fin m := ⟨2 * i.val, by omega⟩
  rw [show PatternCapacity.word m i b = PatternCapacity.cut m t.val b from rfl,
    PatternCapacity.cut_row]
  apply strip_row
  simp only [t]
  split <;> omega

end OffLine

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

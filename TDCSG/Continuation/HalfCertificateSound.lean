/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.HalfCertificateSearch
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Push

/-!
# Soundness of the two-carry search
-/

@[expose] public section

namespace TDCSG.Continuation.RealThermal.Half

variable {X Y : ℕ → ℕ} {opp u v : Bool} {p n : ℕ} {h : List Pair}

/-- The conditions on one encoded row. Only the phase at two is normalized. -/
structure Codes (u : Bool) (X : ℕ → ℕ) : Prop where
  first : X 2 ∈ options u 2
  mem : ∀ i, X i ∈ options u 3
  prod : ∀ i j, X (i * j) = mul (X i) (X j)

private def Valid : ℕ → List ℕ → Bool
  | _, [] => true
  | n, p :: ps => (n == p || (2 ≤ p && p < n && p ≤ 12 && 2 ≤ n / p &&
      n / p ≤ 12 && n / p < n && p * (n / p) == n)) && Valid (n + 1) ps

private def History (X Y : ℕ → ℕ) (n : ℕ) (h : List Pair) : Prop :=
  ∀ i, 2 ≤ i → i < n → i ≤ 12 → h[n - 1 - i]! = (X i, Y i)

private theorem prime (hx : Codes u X) (_hn : 2 ≤ n) :
    ∃ a ∈ options u n, digit a = digit (X n) ∧ (n ≤ 12 → a = X n) := by
  by_cases he : n = 2
  · exact ⟨X n, by rw [he]; exact hx.first, rfl, fun _ ↦ rfl⟩
  by_cases ht : n ≤ 12
  · exact ⟨X n, by simpa [options, he, Nat.not_lt.mpr ht] using hx.mem n, rfl, fun _ ↦ rfl⟩
  have late : ∀ (q : Bool) z, z ∈ options q 3 → ∃ a ∈ options q 2, digit a = digit z := by
    intro q z hz
    have h : ∀ q (z : Fin 13), z.val ∈ options q 3 →
        (options q 2).any (fun a ↦ digit a == digit z.val) = true := by decide
    have hb : z < 13 := by cases q <;> simp [options] at hz <;> omega
    simpa using List.any_eq_true.mp (h q ⟨z, hb⟩ hz)
  obtain ⟨a, ha, hd⟩ := late u _ (hx.mem n)
  exact ⟨a, by simpa [options, Nat.lt_of_not_ge ht] using ha, hd, fun h ↦ (ht h).elim⟩

private theorem choice (hx : Codes u X) (hy : Codes v Y) (hn : 2 ≤ n)
    (hh : History X Y n h) {ps : List ℕ} (hv : Valid n (p :: ps) = true) :
    ∃ a ∈ choices u v p n h, digit a.1 = digit (X n) ∧ digit a.2 = digit (Y n) ∧
      (n ≤ 12 → a = (X n, Y n)) := by
  simp only [Valid, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  rcases hv.1 with he | ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩
  · obtain ⟨a, ha, ha', ha''⟩ := prime hx hn
    obtain ⟨b, hb, hb', hb''⟩ := prime hy hn
    rw [choices, ite_eq_left (beq_iff_eq.mpr he)]
    exact ⟨(a, b), List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩, ha', hb',
      fun ht ↦ Prod.ext (ha'' ht) (hb'' ht)⟩
  rw [choices, ite_eq_right (by simp; omega), hh p h₁ h₂ h₃, hh _ h₄ h₆ h₅]
  exact ⟨(X n, Y n), by simp [← hx.prod, ← hy.prod, h₇], rfl, rfl, fun _ ↦ rfl⟩

/-- The trace encoded by one entry. -/
def read (X : ℕ → ℕ) (i : ℕ) : ℤ := (digit (X i) : ℤ) - 2

/-- Scaled forward and backward sums for a pair of trace rows. -/
structure Tests (opp : Bool) (X Y : ℕ → ℕ) (F R : ℕ → ℤ) : Prop where
  start : F 1 = 0
  back : R 1 = if opp then 2 else 0
  bound : ∀ i, 1 ≤ i → i ≤ 24 → |F i| < 4
  step : ∀ i, 2 ≤ i → i ≤ 24 → F i = 2 * F (i - 1) + read X i - read Y i
  rev : ∀ i, 2 ≤ i → i ≤ 24 →
    2 * R i = R (i - 1) + read X i + (if opp then read Y i else -read Y i)

variable {F R : ℕ → ℤ}

private theorem survives (hx : Codes u X) (hy : Codes v Y) (ht : Tests opp X Y F R)
    (hz : X 2 ≠ 12 ∨ Y 2 ≠ 12)
    (bad : opp = true ∨ ∃ i, 2 ≤ i ∧ i ≤ 6 ∧ read X i ≠ read Y i)
    (ps : List ℕ) {f r : ℕ} {d : Bool}
    (hn : 2 ≤ n) (hl : n + ps.length ≤ 25) (hv : Valid n ps = true)
    (hh : History X Y n h) (hf : (f : ℤ) = F (n - 1) + 4) (hr : (r : ℤ) = R (n - 1) + 4)
    (hd : d = false → ∀ i, 2 ≤ i → i < n → read X i = read Y i) :
    search opp u v n f r d h ps ≠ true := by
  induction ps generalizing n h f r d with
  | nil => simp [search]
  | cons p ps ih =>
    obtain ⟨a, ha, ha₁, ha₂, hae⟩ := choice hx hy hn hh hv
    intro hs
    rw [search, List.all_eq_true] at hs
    specialize hs a ha
    dsimp only at hs
    rw [ha₁, ha₂] at hs
    simp only [List.length_cons] at hl
    have hb := ht.bound n (by omega) (by omega)
    rw [abs_lt] at hb
    have h₁ := ht.step n hn (by omega)
    have h₂ := ht.rev n hn (by omega)
    unfold read at h₁ h₂
    have hy' : digit (Y n) ≤ 4 := by unfold digit; split_ifs <;> decide
    have hj : ((r + digit (X n) + (if opp then digit (Y n) else 4 - digit (Y n)) : ℕ) : ℤ)
        = 2 * (R n + 4) := by
      cases opp <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega
    have hd' (he : (d || digit (X n) != digit (Y n)) = false) :
        ∀ i, 2 ≤ i → i < n + 1 → read X i = read Y i := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at he
      intro i hi hi'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
      · exact hd he.1 i hi hlt
      rw [read, he.2, read]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
      decide_eq_true_eq, Bool.not_eq_true'] at hs
    rcases hs with (((((he | he) | he) | he) | he) | hs)
    · obtain ⟨⟨rfl, ha'⟩, ha''⟩ := he
      rw [hae (by decide)] at ha' ha''
      exact hz.elim (· ha') (· ha'')
    · omega
    · omega
    · omega
    · obtain ⟨⟨he, rfl⟩, ha'⟩ := he
      rcases bad with hb | ⟨i, hi, hi', hi''⟩
      · simp_all
      exact hi'' (hd' ha' i hi (by omega))
    refine ih (n := n + 1) (h := a :: h) (by omega) (by omega)
      (by simp only [Valid, Bool.and_eq_true] at hv; exact hv.2) ?_
      ?_ ?_ hd' hs
    · intro i hi hi' ht'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
      · rw [show n + 1 - 1 - i = n - 1 - i + 1 by omega, List.getElem!_cons_succ]
        exact hh _ hi hlt ht'
      simpa using hae ht'
    · rw [Nat.add_sub_cancel]; omega
    · rw [Nat.add_sub_cancel]; omega

/-- The prefix tests through 24 suffice to rule out opposite signs. With equal
signs they force agreement through six. -/
theorem early (hx : Codes u X) (hy : Codes v Y) (ht : Tests opp X Y F R)
    (hz : X 2 ≠ 12 ∨ Y 2 ≠ 12) :
    opp = false ∧ ∀ i, 2 ≤ i → i ≤ 6 → read X i = read Y i := by
  by_contra! bad
  have he : opp = true ∨ ∃ i, 2 ≤ i ∧ i ≤ 6 ∧ read X i ≠ read Y i :=
    or_iff_not_imp_left.mpr fun h ↦ bad (by simpa using h)
  apply survives hx hy ht hz he (schedule opp) (n := 2) (h := []) (d := false)
    (f := 4) (r := if opp then 6 else 4) (by decide) (by cases opp <;> decide)
    (by cases opp <;> decide) (by intro i hi hi'; omega)
    (by simp [ht.start]) (by cases opp <;> simp [ht.back]) (by intro _ i hi hi'; omega)
  exact exhaust _ _ _

end TDCSG.Continuation.RealThermal.Half

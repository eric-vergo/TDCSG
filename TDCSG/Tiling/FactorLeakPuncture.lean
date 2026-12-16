/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.FactorLeak

/-! # A four-site code on punctured Fibonacci factors

Place qubits only at times 0, 2, 5 and 7. Four phases realize the two
complementary pairs 0000, 1111 and 0101, 1010.
-/

@[expose] public noncomputable section

open Set TDCSG.Physics TDCSG.Physics.Code TDCSG.Suspension TDCSG.Tiling.Distance

namespace TDCSG.Tiling.FactorLeak.Puncture

/-- Fixed return indices, chosen before encoding. -/
def taps : Fin 4 → ℕ := ![0, 2, 5, 7]

/-- A logical letter and a uniformly superposed mask. -/
def row (p : Bool × Bool) (k : Fin 4) : Bool :=
  if k.val % 2 = 0 then p.2 else p.1 ^^ p.2

/-- The numerator of the phase in tenths. -/
def digit (p : Bool × Bool) : ℕ :=
  if p.1 then (if p.2 then 8 else 2) else (if p.2 then 5 else 0)

/-- The phases are 0, 1/2, 1/5 and 4/5 in lexicographic order. -/
def phase (p : Bool × Bool) : ℝ := digit p / 10

theorem phase_mem (p : Bool × Bool) : phase p ∈ Ico (0 : ℝ) 1 := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> norm_num [phase, digit]

private def count (p : Bool × Bool) (k : ℕ) := (100 * digit p + 615 * k) / 1000

private theorem floor_eq {a : ℝ} (ha : a ∈ Icc (615 / 1000 : ℝ) (619 / 1000))
    (p : Bool × Bool) (k : ℕ) (hk : k < 9) :
    ⌊phase p + k * a⌋ = count p k := by
  have hb := (by decide : ∀ p (k : Fin 9),
    count p k.val * 1000 ≤ 100 * digit p + 615 * k.val ∧
      100 * digit p + 619 * k.val < (count p k.val + 1) * 1000) p ⟨k, hk⟩
  have hl : (count p k : ℝ) * 1000 ≤ 100 * digit p + 615 * (k : ℝ) := by
    exact_mod_cast hb.1
  have hu : 100 * (digit p : ℝ) + 619 * k < (count p k + 1 : ℝ) * 1000 := by
    exact_mod_cast hb.2
  rw [Int.floor_eq_iff, Int.cast_natCast, phase]
  constructor
  · linarith [mul_le_mul_of_nonneg_left ha.1 (Nat.cast_nonneg (α := ℝ) k)]
  · linarith [mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg (α := ℝ) k)]

private theorem alpha_bounds : alpha ∈ Icc (615 / 1000 : ℝ) (619 / 1000) := by
  rw [alpha_eq_sub_one]
  constructor <;> nlinarith [Real.one_lt_goldenRatio, Real.goldenRatio_sq]

/-- On this interval of slopes all four full eight-bit factors agree. -/
theorem stable {a : ℝ} (ha : a ∈ Icc (615 / 1000 : ℝ) (619 / 1000))
    (p : Bool × Bool) (k : Fin 8) :
    CriticalRadius.Sturmian.bit a (phase p) k.val = Fibonacci.record (phase p) k.val := by
  rw [Bool.eq_iff_iff, Fibonacci.record_eq (phase_mem p), Fibonacci.lower, Int.cast_natCast,
    ← Nat.cast_add_one, CriticalRadius.Sturmian.bit, decide_eq_true_eq,
    floor_eq ha p _ (by omega), floor_eq ha p _ (by omega),
    floor_eq alpha_bounds p _ (by omega), floor_eq alpha_bounds p _ (by omega)]

/-- The four rows use the same four return times from genuine fivefold paths. -/
theorem record_eq (p : Bool × Bool) (k : Fin 4) :
    Fibonacci.record (phase p) (taps k) = row p k := by
  have hk := (by decide : ∀ k, taps k < 8) k
  rw [Bool.eq_iff_iff, Fibonacci.record_eq (phase_mem p), Fibonacci.lower, Int.cast_natCast,
    ← Nat.cast_add_one, floor_eq alpha_bounds p _ (by omega),
    floor_eq alpha_bounds p _ (by omega)]
  exact (by decide : ∀ p k, (count p (taps k + 1) : ℤ) - count p (taps k) = 1 ↔
    row p k = true) p k

/-- The same normalized amplitudes are used for every choice of erasure. -/
def column (i : Bool) (w : Fin 4 → Bool) : ℂ :=
  ∑ p : Bool × Bool, if row p = w then ket i p.1 * uniform Bool else 0

theorem support (i : Bool) (w : Fin 4 → Bool) (hw : column i w ≠ 0) :
    ∃ x ∈ Ico (0 : ℝ) 1, ∀ k, w k = Fibonacci.record x (taps k) := by
  by_contra hn
  apply hw
  unfold column
  apply Finset.sum_eq_zero
  intro p _
  exact ite_eq_right fun he ↦ hn ⟨phase p, phase_mem p,
    fun k ↦ (congrFun he k).symm.trans (record_eq p k).symm⟩

private def table (s : Finset (Fin 4)) : Patch Bool Bool (s → Bool)
    ({k : Fin 4 // k ∉ s} → Bool) where
  lost p := (Distance.split s (row p)).1
  kept p := (Distance.split s (row p)).2

private theorem branch_eq (s : Finset (Fin 4)) (i : Bool) :
    branch column s i = (table s).encode (ket i) := by
  funext e r
  unfold branch column Patch.encode
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have he : row p = (Distance.split s).symm (e, r) ↔
      (table s).kept p = r ∧ (table s).lost p = e := by
    rw [Equiv.eq_symm_apply, Prod.mk.injEq]
    exact and_comm
  simp only [he]

private theorem correctable (k : Fin 4) : (table {k}).Correctable := by
  constructor
  · intro p q hpq
    have h : ∀ k p q, (∀ l : Fin 4, l ≠ k → row p l = row q l) → p = q := by decide
    exact h k p q fun l hl ↦ congrFun hpq ⟨l, by simpa using hl⟩
  · intro a b e
    have h : ∀ a b k, ∃ t : Bool, ∀ z, row (a, z) k = row (b, t ^^ z) k := by decide
    obtain ⟨t, ht⟩ := h a b k
    let E : Equiv.Perm Bool := (show Function.Involutive (fun z ↦ t ^^ z) from
      fun z ↦ by cases t <;> cases z <;> rfl).toPerm
    apply Fintype.card_congr
    apply Equiv.subtypeEquiv E
    intro z
    have he : (table {k}).lost (a, z) = (table {k}).lost (b, E z) := by
      funext l
      change row (a, z) l.val = row (b, t ^^ z) l.val
      rw [Finset.mem_singleton.mp l.property, ht]
    exact iff_of_eq (congrArg (· = e) he)

theorem isCode : IsCode column := by
  intro i j
  rw [← sum_unitGram column {0}]
  simp only [unitGram, branch_eq]
  exact ((correctable 0).encode_isometry false (ket i) (ket j)).trans (overlap_ket i j)

/-- Every single-site loss admits exact recovery on the three surviving qubits. -/
theorem recoverable (k : Fin 4) : Recoverable column {k} := by
  apply isCode.recoverable_iff.mpr
  apply detects_iff.mpr
  intro e f
  refine ⟨overlap (Patch.Correctable.ancilla (table {k}) false e)
    (Patch.Correctable.ancilla (table {k}) false f), fun i j ↦ ?_⟩
  rw [unitGram, branch_eq, branch_eq, (correctable k).knill_laflamme false, overlap_ket]
  split <;> simp

private theorem column_row (i : Bool) (q : Bool × Bool) :
    column i (row q) = ket i q.1 * uniform Bool := by
  have h : ∀ p q, row p = row q ↔ p = q := by decide
  simp [column, h]

/-- The first two retained times reveal the parity. The outcome 00 picks one row. -/
theorem pair_entry (i : Bool) :
    cylinder column {0, 1} (fun _ ↦ false) i i =
      if i = false then (1 : ℂ) / 2 else 0 := by
  unfold cylinder
  rw [Finset.sum_eq_single (row (false, false))]
  · rw [ite_eq_left (by decide), column_row]
    have h := uniform_normalized Bool
    norm_num at h
    cases i <;> simp [ket]
    linear_combination h / 2
  · intro y _ hy
    split_ifs with he
    · have hz : column i y = 0 := by
        unfold column
        apply Finset.sum_eq_zero
        intro p _
        apply ite_eq_right
        intro hp
        have h : ∀ p, row p 0 = false → row p 1 = false → p = (false, false) := by decide
        have h0 := he 0 (by decide)
        have h1 := he 1 (by decide)
        rw [← hp] at h0 h1
        exact hy (hp.symm.trans (congrArg row (h p h0 h1)))
      simp [hz]
    · rfl
  · simp

theorem not_recoverable_pair : ¬ Recoverable column {0, 1} := by
  intro hr
  obtain ⟨c, h⟩ := (isCode.recoverable_iff.mp hr).cylinder (fun _ ↦ false)
  have h0 := h false false
  have h1 := h true true
  rw [pair_entry] at h0 h1
  norm_num at h0 h1
  exact one_ne_zero (α := ℂ) (by linear_combination 2 * h0 - 2 * h1)

theorem distance_eq : distance column = 2 := by
  apply le_antisymm
  · exact (distance_le (mt isCode.recoverable_iff.mpr not_recoverable_pair)).trans (by decide)
  obtain ⟨s, hs, hn⟩ := isCode.exists_bad
  have hp := isCode.distance_pos
  by_contra! h
  obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
  exact hn (isCode.recoverable_iff.mp (recoverable k))

end TDCSG.Tiling.FactorLeak.Puncture

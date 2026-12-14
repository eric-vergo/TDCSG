/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.HeatRecordCycles

/-!
# From the cyclic sums to the sign certificates

Digit extraction is exact because each table contains fewer than 4096 terms.
-/

@[expose] public section

namespace TDCSG.Physics.HeatRecord.Bloom

/-- One monomial per cycle, without collecting equal powers. -/
def terms {R : Type*} [CommSemiring R] (x : R) (s : List ℕ) : R :=
  (s.map (fun k ↦ x ^ k)).sum

private def shift : List ℕ → List ℕ
  | [] => []
  | 0 :: s => shift s
  | (k + 1) :: s => k :: shift s

private def zeros (s : List ℕ) := (s.filter (· == 0)).length

private theorem shift_bound {k : ℕ} {s : List ℕ} (h : ∀ n ∈ s, n < k + 1) :
    (shift s).length ≤ s.length ∧ ∀ n ∈ shift s, n < k := by
  induction s with
  | nil => simp [shift]
  | cons a s ih =>
    simp only [List.forall_mem_cons] at h
    have ⟨hl, hb⟩ := ih h.2
    cases a with
    | zero => exact ⟨hl.trans (by simp), hb⟩
    | succ a => simpa [shift] using And.intro hl (And.intro (Nat.lt_of_succ_lt_succ h.1) hb)

private theorem terms_shift {R : Type*} [CommSemiring R] (x : R) (s : List ℕ) :
    terms x s = zeros s + x * terms x (shift s) := by
  induction s with
  | nil => simp [shift, terms, zeros]
  | cons a s ih =>
    cases a with
    | zero =>
      simp only [terms, zeros, List.map_cons, pow_zero, List.sum_cons, BEq.rfl,
        List.filter_cons_of_pos, List.length_cons, Nat.cast_add, Nat.cast_one, shift] at ih ⊢
      rw [ih]
      ring
    | succ =>
      simp only [terms, zeros, List.map_cons, pow_succ, List.sum_cons, Nat.reduceBeqDiff,
        Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg, shift] at ih ⊢
      rw [ih]
      ring

private theorem split_pack {s : List ℕ} (h : s.length < 4096) :
    pack s % 4096 = zeros s ∧ pack s / 4096 = pack (shift s) := by
  have hz : zeros s < 4096 := (List.length_filter_le _ _).trans_lt h
  have he : pack s = zeros s + 4096 * pack (shift s) := terms_shift (4096 : ℕ) s
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz, Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt hz, zero_add]
  exact ⟨rfl, rfl⟩

private theorem decode {k : ℕ} {s t : List ℕ} (x : ℝ) (hs : s.length < 4096)
    (ht : t.length < 4096) (hs' : ∀ i ∈ s, i < k) (ht' : ∀ i ∈ t, i < k) :
    value x (difference k (pack s) (pack t)) = terms x s - terms x t := by
  induction k generalizing s t with
  | zero =>
    have h (u : List ℕ) (hu : ∀ i ∈ u, i < 0) : u = [] := by
      cases u with
      | nil => rfl
      | cons i u => exact False.elim (Nat.not_lt_zero _ (hu i (by simp)))
    rw [h s hs', h t ht']
    simp [difference, value, terms]
  | succ k ih =>
    obtain ⟨hl, hb⟩ := shift_bound hs'
    obtain ⟨hl', hb'⟩ := shift_bound ht'
    rw [difference, value, (split_pack hs).1, (split_pack ht).1, (split_pack hs).2,
      (split_pack ht).2, ih (hl.trans_lt hs) (hl'.trans_lt ht) hb hb', terms_shift x s,
      terms_shift x t]
    push_cast
    ring

private theorem pad (x : ℝ) (cs : List ℤ) (k : ℕ) :
    value x (cs ++ List.replicate k 0) = value x cs := by
  induction cs with
  | nil =>
    simp only [List.nil_append]
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, value, ih]
  | cons c cs ih => simp [value, ih]

set_option maxRecDepth 6000 in
private theorem padded :
    difference 290 (pack (triples left)) (pack (triples right)) =
      third ++ List.replicate 60 0 := by decide +kernel

theorem third_eq (x : ℝ) :
    value x third = terms x (triples left) - terms x (triples right) := by
  rw [← pad x third 60, ← padded]
  apply decode <;> decide +kernel

set_option maxRecDepth 6000 in
theorem fourth_eq (x : ℝ) :
    value x fourth = terms x (quads left) - terms x (quads right) := by
  unfold fourth
  apply decode <;> decide +kernel

/-- All ordered three-cycles, including coincident indices. -/
def cubes (s : List ℕ) := s.flatMap fun a ↦ s.flatMap fun b ↦ s.map fun c ↦
  (gap a b + gap b c + gap c a) / 2

private theorem sixfold (x : ℝ) (cs : List ℤ) :
    value x (cs.map (6 * ·)) = 6 * value x cs := by
  induction cs with
  | nil => simp [value]
  | cons c cs ih =>
    rw [List.map_cons, value, ih, value]
    push_cast
    ring

set_option maxRecDepth 6000 in
private theorem sixfold_counts :
    difference 434 (pack (cubes left)) (pack (cubes right)) =
      (third ++ List.replicate 204 0).map (6 * ·) := by decide +kernel

theorem cube_eq (x : ℝ) :
    terms x (cubes left) - terms x (cubes right) = 6 * value x third := by
  rw [← pad x third 204, ← sixfold, ← sixfold_counts]
  symm
  apply decode <;> decide +kernel

/-- The normalized three-cycle sums agree at one point only. The four-cycle sums
separate the records there. -/
theorem cyclic_separation :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1,
      (∀ y ∈ Set.Ioo (0 : ℝ) 1, terms y (cubes left) / 216 = terms y (cubes right) / 216 ↔
        y = x) ∧ terms x (quads left) / 1296 < terms x (quads right) / 1296 := by
  obtain ⟨x, hx, he, hf, hu⟩ := separation
  refine ⟨x, hx, fun y hy ↦ ⟨fun h ↦ hu y hy ?_, ?_⟩, ?_⟩
  · linarith [cube_eq y]
  · rintro rfl
    linarith [cube_eq y]
  · linarith [fourth_eq x]

/-- Squared radii of the centered six-site lists, in units of one thirty-sixth
of a squared translation step. -/
def radial (s : List ℕ) := s.map fun i ↦ gap (6 * i) s.sum

private theorem radial_lists :
    radial left = [1936, 1444, 400, 256, 784, 3364] ∧
    radial right = [2500, 1936, 4, 256, 784, 2704] := by decide +kernel

private theorem vacuum_eq (z : ℝ) :
    terms z (radial left) - terms z (radial right) = z ^ 4 * value (z ^ 12) vacuum := by
  have he : value (z ^ 12) vacuum =
      terms (z ^ 12) [33, 120, 280] - terms (z ^ 12) [0, 208, 225] := by
    unfold vacuum
    apply decode <;> decide
  rw [he, radial_lists.1, radial_lists.2]
  simp only [terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ← pow_mul]
  ring

/-- At every positive intensity the two vacuum probabilities are strictly ordered. -/
theorem vacuum_lt {t : ℝ} (ht : 0 < t) :
    terms (Real.exp (-t / 1364)) (radial left) / 6 <
      terms (Real.exp (-t / 1364)) (radial right) / 6 := by
  let z := Real.exp (-t / 1364)
  have hz : 0 < z := Real.exp_pos _
  have hl : z < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hv := vacuum_neg (x := z ^ 12)
    ⟨pow_pos hz _, pow_lt_one₀ hz.le hl (by decide)⟩
  have hs : terms z (radial left) - terms z (radial right) < 0 := by
    rw [vacuum_eq]
    exact mul_neg_of_pos_of_neg (pow_pos hz _) hv
  exact div_lt_div_of_pos_right (sub_neg.mp hs) (by norm_num)

end TDCSG.Physics.HeatRecord.Bloom

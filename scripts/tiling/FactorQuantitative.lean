/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Tiling

/-! # Operational checks for quantitative leakage -/

noncomputable section

open Set TDCSG.Physics TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tiling.FactorLeak
open scoped ComplexConjugate

namespace FactorQuantitativeCheck

/-- Two six-return records, so that five physical qubits survive the chosen loss. -/
def seeds (i : Bool) (w : Fin 6 → Bool) : ℂ := ket (Code.six i) w

theorem six_bounds : ∃ (U : Bool → Bool → ℂ) (k : Fin 6),
    (∀ b c, overlap (U b) (U c) = if b = c then 1 else 0) ∧
    1 / 21 ≤ |mass (mix (seeds false) (seeds true) (U false)) k -
      mass (mix (seeds false) (seeds true) (U true)) k| ∧
    ∀ (B : Type) [Fintype B] (D : Decoder Bool
      ({l : Fin 6 // l ∉ ({k} : Finset _)} → Bool) B),
      1 / 1764 ≤ infidelity seeds false true U k D := by
  have h : IsCode seeds := by
    intro i j
    have hinj : Function.Injective Code.six :=
      fun u v huv ↦ (by decide : ∀ u v, Code.six u = Code.six v → u = v) u v huv
    change overlap (ket (Code.six i)) (ket (Code.six j)) = _
    simp only [overlap_ket, hinj.eq_iff]
  have he : Obstruction seeds false true := by
    apply record_obstruction h _ (by decide)
    intro i w hw
    have hw' : w = Code.six i := by simpa [seeds, ket] using hw
    exact ⟨_, Fibonacci.seed_mem i, 0, fun k ↦ by
      rw [zero_add, hw', ← Fibonacci.six_returns]⟩
  obtain ⟨U, k, hU, hg, hd⟩ := he
  norm_num at hg hd
  exact ⟨U, k, hU, hg, hd⟩


/-- Encode the two letters with opposite relative signs. -/
def signs (i : Bool) (w : Fin 1 → Bool) : ℂ :=
  if i && w 0 then -uniform Bool else uniform Bool

theorem signs_code : IsCode signs := by
  intro i j
  have h := uniform_normalized Bool
  norm_num at h
  rw [overlap, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  change conj (signs i (fun _ ↦ true)) * signs j (fun _ ↦ true) +
    conj (signs i (fun _ ↦ false)) * signs j (fun _ ↦ false) = _
  cases i <;> cases j <;> simp [signs] <;> linear_combination h

theorem signs_blind (k : Fin 1) : mass (signs false) k = mass (signs true) k := by
  unfold mass
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  cases hw : w 0 <;> simp [signs, hw]

/-- A single return is a complete register here. Every word is genuine. -/
theorem signs_obstruction : Obstruction signs false true := by
  apply record_obstruction signs_code _ (by decide)
  intro i w _
  let p := (false, w 0)
  refine ⟨_, Puncture.phase_mem p, 0, fun k ↦ ?_⟩
  fin_cases k
  exact (Puncture.record_eq p 0).symm

theorem signs_bounds :
    ∃ U, (∀ b c, overlap (U b) (U c) = if b = c then 1 else 0) ∧
      1 ≤ |mass (mix (signs false) (signs true) (U false)) 0 -
        mass (mix (signs false) (signs true) (U true)) 0| ∧
      ∀ (B : Type) [Fintype B] (D : Decoder Bool
        ({l : Fin 1 // l ∉ ({0} : Finset _)} → Bool) B),
          1 / 4 ≤ infidelity signs false true U 0 D := by
  obtain ⟨U, k, hU, hg, hd⟩ := signs_obstruction
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  exact ⟨U, hU, by norm_num at hg; exact hg, fun B _ D ↦ by
    norm_num at hd; exact hd B D⟩

/-- Arbitrary superpositions have the same singleton probabilities on the four taps. -/
theorem punctured_blind (k : Fin 4) :
    ∃ z : ℝ, ∀ c : Bool → ℂ, overlap c c = 1 →
      mass (mix (Puncture.column false) (Puncture.column true) c) k = z := by
  obtain ⟨z, hz⟩ := (Puncture.recoverable k).detects.cylinder (fun _ ↦ true)
  refine ⟨z.re, fun c hc ↦ ?_⟩
  let p := Puncture.column false
  let q := Puncture.column true
  have h (w : Fin 4 → Bool) : (↑(if w k then ‖mix p q c w‖ ^ 2 else (0 : ℝ)) : ℂ) =
      conj (c false) * c false * (if w k then conj (p w) * p w else 0) +
      conj (c true) * c true * (if w k then conj (q w) * q w else 0) +
      conj (c false) * c true * (if w k then conj (p w) * q w else 0) +
      conj (c true) * c false * (if w k then conj (q w) * p w else 0) := by
    split <;> simp [mix, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]; ring
  have he : (mass (mix p q c) k : ℂ) = z := by
    simp only [mass, Complex.ofReal_sum, h, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [cylinder, Finset.mem_singleton, forall_eq] at hz
    simp only [p, q, hz, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true]
    rw [overlap, Fintype.sum_bool] at hc
    linear_combination z * hc
  exact congrArg Complex.re he

theorem punctured_no_gap : ¬ Obstruction Puncture.column false true := by
  rintro ⟨U, k, hU, hg, _⟩
  obtain ⟨z, hz⟩ := punctured_blind k
  rw [hz _ (by simp [hU]), hz _ (by simp [hU])] at hg
  norm_num at hg


variable {L R B : Type} [Fintype L] [DecidableEq L] [Fintype R] [Fintype B]

/-- Reference qubit and logical output before projecting the Bell test. -/
def bell (i j : L) (U : Bool → Bool → ℂ) (p : Bool × L) : ℂ :=
  uniform Bool * (U p.1 false * ket i p.2 + U p.1 true * ket j p.2)

private theorem bell_inner (i j : L) (U : Bool → Bool → ℂ) (f : Bool × L → ℂ) :
    overlap (bell i j U) f = conj (uniform Bool) *
      ∑ b, (conj (U b false) * f (b, i) + conj (U b true) * f (b, j)) := by
  rw [overlap, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp [bell, ket, mul_add, add_mul, Finset.sum_add_distrib, mul_ite,
    apply_ite (conj : ℂ → ℂ), ite_mul, mul_assoc]

theorem bell_unit {i j : L} (hne : i ≠ j) (U : Bool → Bool → ℂ)
    (hU : ∀ b c, overlap (U b) (U c) = if b = c then 1 else 0) :
    overlap (bell i j U) (bell i j U) = 1 := by
  have hn (b) : conj (U b false) * U b false + conj (U b true) * U b true = 1 := by
    simpa [overlap, add_comm] using hU b b
  have h := uniform_normalized Bool
  norm_num at h
  rw [bell_inner, Fintype.sum_bool]
  simp [bell, ket, hne, hne.symm]
  linear_combination h + conj (uniform Bool) * uniform Bool * hn true +
    conj (uniform Bool) * uniform Bool * hn false

/-- Hold the erased symbol and discarded label fixed. The reference amplitudes
are included before the isometry on the survivors. -/
def decoded (D : Decoder L R B) (x : Bool → EuclideanSpace ℂ R)
    (t : B) (p : Bool × L) : ℂ :=
  (D (uniform Bool • x p.1)).snd (p.2, t)

private theorem bell_branch (i j : L) (U : Bool → Bool → ℂ) (D : Decoder L R B)
    (x : Bool → EuclideanSpace ℂ R) (t : B) :
    overlap (bell i j U) (decoded D x t) =
      (project D i j (U false) (x false).ofLp t +
        project D i j (U true) (x true).ofLp t) / 2 := by
  have h := uniform_normalized Bool
  norm_num at h
  rw [bell_inner, Fintype.sum_bool]
  have hd (b : Bool) (l : L) : decoded D x t (b, l) =
      uniform Bool * (D (x b)).snd (l, t) := by
    rw [decoded, map_smul]
    rfl
  simp only [hd]
  let a (b : Bool) := conj (U b false) * (D (x b)).snd (i, t) +
    conj (U b true) * (D (x b)).snd (j, t)
  change _ = (a false + a true) / 2
  unfold a
  linear_combination (conj (U false false) * (D (x false)).snd (i, t) +
    conj (U false true) * (D (x false)).snd (j, t) +
    conj (U true false) * (D (x true)).snd (i, t) +
    conj (U true true) * (D (x true)).snd (j, t)) / 2 * h

/-- Direct projection of the reference and logical output gives exactly
the tested success probability after summing over both discarded labels. -/
theorem bell_test {n : ℕ} (V : L → (Fin n → Bool) → ℂ) (i j : L)
    (U : Bool → Bool → ℂ) (k : Fin n)
    (D : Decoder L ({l : Fin n // l ∉ ({k} : Finset _)} → Bool) B) :
    infidelity V i j U k D = 1 - ∑ e : Bool, ∑ t : B,
      ‖overlap (bell i j U) (decoded D (fun b ↦ slice (mix (V i) (V j) (U b)) k e) t)‖ ^ 2 := by
  rw [infidelity, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [bell_branch, norm_div, div_pow]
  norm_num

#print axioms card_le
#print axioms weight_bound
#print axioms total_mass
#print axioms mix_overlap
#print axioms leakage
#print axioms slice_sq
#print axioms gap_le_infidelity
#print axioms obstruction
#print axioms record_obstruction
#print axioms hull_obstruction
#print axioms six_bounds
#print axioms signs_code
#print axioms signs_blind
#print axioms signs_obstruction
#print axioms signs_bounds
#print axioms punctured_blind
#print axioms punctured_no_gap
#print axioms bell_unit
#print axioms bell_test

end FactorQuantitativeCheck

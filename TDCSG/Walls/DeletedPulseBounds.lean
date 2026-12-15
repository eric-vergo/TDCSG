/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.DeletedPulse
public import TDCSG.Walls.IndexedPulseMasks

/-!
# Linear bounds at cutoff eight with a lost tick
-/

@[expose] public section

namespace TDCSG.Walls.DeletedPulse

open PulseDuration EdgeCrossover

variable {K t L n m u v a b d e : ℕ}

private theorem split_errors (x y : ℕ → Bool) (s i : ℕ) :
    errors (s + i) x y = errors s x y + errors i (fun j ↦ x (s + j)) (fun j ↦ y (s + j)) := by
  change count _ _ = count _ _ + count _ _
  rw [count_sum, count_sum, count_sum, Finset.sum_range_add]

/-- Losing an isolated one on the four-clock and one of a pair on the eight-clock
leaves eleven equal bits followed by two discrepancies per eight ticks. -/
theorem four_eight (t : ℕ) :
    errors (8 * t + 11) (dropTick 4 (pulse 4 1 0)) (dropTick 7 (pulse 8 2 1)) = 2 * t := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    rw [show 8 * (t + 1) + 11 = 8 * t + 11 + 8 by omega, split_errors, ih]
    have hx : (fun j ↦ dropTick 4 (pulse 4 1 0) (8 * t + 11 + j)) = pulse 4 1 0 := by
      funext j
      simp only [dropTick, Function.comp_apply, tick, pulse]
      congr 2; split_ifs <;> omega
    have hy : (fun j ↦ dropTick 7 (pulse 8 2 1) (8 * t + 11 + j)) = pulse 8 2 5 := by
      funext j
      simp only [dropTick, Function.comp_apply, tick, pulse]
      congr 2; split_ifs <;> omega
    rw [hx, hy, Nat.mul_succ]
    rfl

/-- Necessary nominal duration for every cutoff at least eight. -/
theorem necessary (hk : 8 ≤ K) (h : Identifies K t L) : 8 * t + 13 ≤ L := by
  by_contra! hl
  have hc : errors (8 * t + 12 - 1) (dropTick 4 (pulse 4 1 0))
      (dropTick 7 (pulse 8 2 1)) ≤ 2 * t := (four_eight t).le
  exact obstruction (by decide) (by decide) hk (by unfold AdmissibleWidth; decide)
    (by unfold AdmissibleWidth; decide) (by omega) (by omega) hc (by omega) h

private theorem run (hn : 3 ≤ n) (hg : n < m) (hm : m ≤ 8)
    (hu : AdmissibleWidth n u) (hv : AdmissibleWidth m v) (a b d e s i : ℕ)
    (hd : s + i ≤ d ∨ d ≤ s) (he : s + i ≤ e ∨ e ≤ s) :
    let r := errors i (fun j ↦ dropTick d (pulse n u a) (s + j))
      (fun j ↦ dropTick e (pulse m v b) (s + j))
    i ≤ 4 * r + 12 + 3 * (r % 2) := by
  intro r
  have hx (n u a d : ℕ) (h : s + i ≤ d ∨ d ≤ s) (j : ℕ) (hj : j < i) :
      dropTick d (pulse n u a) (s + j) = pulse n u (tick d s + a) j := by
    simp only [dropTick, Function.comp_apply, pulse, tick]
    congr 3; split_ifs <;> omega
  have hr : r = errors i (pulse n u (tick d s + a)) (pulse m v (tick e s + b)) := by
    unfold r errors
    congr 1
    apply Finset.filter_congr
    intro j hj
    dsimp only
    rw [hx _ _ _ _ hd _ (Finset.mem_range.mp hj), hx _ _ _ _ he _ (Finset.mem_range.mp hj)]
  have ht : i < IndexedPulse.eight ((r + 1) / 2) := by
    by_contra! h
    obtain ⟨z, hz, hz'⟩ := common_record_iff.mpr
      (hr.ge.trans (by omega : r ≤ 2 * ((r + 1) / 2)))
    exact (IndexedPulse.eight_iff.mpr h) hn hg hm hu hv z hz hz'
  unfold IndexedPulse.eight at ht
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> split at ht <;> omega

/-- The two end runs and the middle run share the substitution budget. -/
theorem eight_sufficient (hl : 8 * t + 44 ≤ L) : Identifies 8 t L := by
  refine ⟨by omega, ?_⟩
  intro n m u v a b d e hn hg hm hu hv hd he z hx hy
  have h := common_record_iff.mp ⟨z, hx, hy⟩
  let x := dropTick d (pulse n u a)
  let y := dropTick e (pulse m v b)
  let p := min d e
  let q := max d e
  have h₁ := run hn hg hm hu hv a b d e 0 p (by omega) (by omega)
  have h₂ := run hn hg hm hu hv a b d e p (q - p) (by omega) (by omega)
  have h₃ := run hn hg hm hu hv a b d e q (L - 1 - q) (by omega) (by omega)
  simp only [zero_add] at h₁
  change p ≤ 4 * errors p (dropTick d (pulse n u a)) (dropTick e (pulse m v b)) + 12 +
    3 * (errors p (dropTick d (pulse n u a)) (dropTick e (pulse m v b)) % 2) at h₁
  change errors (L - 1) x y ≤ _ at h
  rw [show L - 1 = q + (L - 1 - q) by omega, split_errors] at h
  have heq := split_errors x y p (q - p)
  rw [show p + (q - p) = q by omega] at heq
  rw [heq] at h
  unfold x y at h
  omega

open MarkedMean

/-- Twenty nominal ticks can agree on literal disk orbits. The first loss
removes a one and the second removes a zero. -/
theorem disk_collision :
    ∃ (P : Placement 7 2 2) (Q : Placement 8 2 2), ∀ i : ℕ, i < 19 →
      ((genA 7 2)^[tick 0 i] (P.site 1) ∈ rightDisk 2 ↔
        (genA 8 2)^[tick 7 i] (Q.site 3) ∈ rightDisk 2) := by
  obtain ⟨P⟩ := two_placement (N := 7) (k := 2) (by decide) (by decide) (by decide)
  obtain ⟨Q⟩ := two_placement (N := 8) (k := 2) (by decide) (by decide) (by decide)
  have he : ∀ i : Fin 19, dropTick 0 (pulse 7 2 1) i = dropTick 7 (pulse 8 2 3) i := by
    decide +kernel
  refine ⟨P, Q, fun i hi ↦ ?_⟩
  have h := (placement P 1 0 i).symm
  rw [he ⟨i, hi⟩] at h
  simpa using h.trans (placement Q 3 7 i)

/-- Masking the very same two indices leaves an uncompensated discrepancy. -/
theorem masked_separation :
    ¬IndexedPulse.Possible 20 0 0 {0} {7} (pulse 7 2 1) (pulse 8 2 3) := by
  rw [IndexedPulse.possible_iff]
  decide +kernel

private theorem two_runs (j n w : ℕ) (hj : w ≤ j) (hw : w < n) (hu : j < 3 * n) :
    j % n < w ↔ (n ≤ j ∧ j < n + w) ∨ (2 * n ≤ j ∧ j < 2 * n + w) := by
  by_cases h : j < n
  · rw [Nat.mod_eq_of_lt h]
    omega
  rw [Nat.mod_eq_sub_mod (by omega : j ≥ n)]
  by_cases h' : j - n < n
  · rw [Nat.mod_eq_of_lt h']
    omega
  rw [Nat.mod_eq_sub_mod (by omega : j - n ≥ n), Nat.mod_eq_of_lt (by omega)]
  omega

/-- Two adjacent clocks agree through two full pulses after deleting the
final one of a partial initial run and a zero between the two full runs. -/
theorem adjacent {n w : ℕ} (hw : 2 ≤ w) (hn : w < n) (i : ℕ) (hi : i < 3 * n - w) :
    dropTick 0 (pulse n w (w - 1)) i = dropTick n (pulse (n + 1) w (w + 1)) i := by
  rw [Bool.eq_iff_iff]
  simp only [dropTick, Function.comp_apply, pulse, decide_eq_true_eq]
  unfold tick
  rw [two_runs _ _ _ (by split_ifs <;> omega) hn (by split_ifs <;> omega),
    two_runs _ _ _ (by split_ifs <;> omega) (by omega) (by split_ifs <;> omega)]
  split_ifs <;> omega

/-- Necessary for every cutoff from six, even if both widths are known to
equal the minimum admissible width at the larger order. -/
theorem adjacent_necessary (hk : 6 ≤ K) (h : Identifies K t L) :
    3 * K - K / 3 - 1 ≤ L := by
  by_contra! hl
  obtain _ | n := K
  · omega
  let w := (n + 1) / 3
  have hc : errors (3 * n - w + 1 - 1) (dropTick 0 (pulse n w (w - 1)))
      (dropTick n (pulse (n + 1) w (w + 1))) ≤ 2 * t := by
    rw [Nat.add_sub_cancel, errors, Finset.filter_false_of_mem]
    · simp
    intro i hi
    exact not_not.mpr (adjacent (by omega) (by omega) i (Finset.mem_range.mp hi))
  exact obstruction (by omega) (by omega) le_rfl (by unfold AdmissibleWidth; omega)
    (by unfold AdmissibleWidth; omega) (by omega) (by omega) hc (by omega) h

end TDCSG.Walls.DeletedPulse

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.DeletedPulse

/-!
# Exact finite test for one loss and arbitrary substitutions

Scan surviving indices backwards. The four suffix costs correspond to both losses,
only the first, only the second, or neither having occurred before the current suffix.
If neither has occurred, both losses can still be placed at the end.
-/

@[expose] public section

namespace TDCSG.Walls.DeletedPulse

open PulseDuration EdgeCrossover

variable {K L t n m u v a b d e i : ℕ} {x y : ℕ → Bool}

-- Truncated subtraction keeps the kernel calculation on natural number primitives.
def smaller (a b : ℕ) := a - (a - b)

/-- Backward suffix computation, stopping when every state exceeds the budget. -/
def scan (h : ℕ) (x y : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, r => r
  | i + 1, p, q, s, r =>
    let p' := p + (x (i + 1) != y (i + 1)).toNat
    let q' := smaller p' (q + (x (i + 1) != y i).toNat)
    let s' := smaller p' (s + (x i != y (i + 1)).toNat)
    if h < r then r else scan h x y i p' q' s' (smaller (smaller q' s') (r + (x i != y i).toNat))

/-- Check every canonical phase pair in linear work per pair. -/
def test (K t L : ℕ) : Bool :=
  let rows := candidates K
  0 < L && rows.all fun (n, u, a) ↦ rows.all fun (m, v, b) ↦
    !(n < m) || decide (2 * t < scan (2 * t) (pulse n u a) (pulse m v b) (L - 1) 0 0 0 0)

private theorem extend (i : ℕ) (P : ℕ → Prop) :
    (∀ d < i + 1, P d) ↔ (∀ d < i, P d) ∧ P i := by
  exact ⟨fun h ↦ ⟨fun d hd ↦ h d (by omega), h i (by omega)⟩,
    fun ⟨h, hi⟩ d hd ↦ (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hd)).elim
      (h d) (fun e ↦ e.symm ▸ hi)⟩

private theorem step (i : ℕ) (x y : ℕ → Bool) :
    errors (i + 1) x y = errors i x y + (x i != y i).toNat := by
  change count _ _ = count _ _ + _
  rw [count_sum, count_sum, Finset.sum_range_succ]
  cases hx : x i <;> cases hy : y i <;> simp

private theorem last_left (i : ℕ) (x y : ℕ → Bool) :
    errors i (dropTick i x) y = errors i x y := by
  unfold errors
  congr 1
  exact Finset.filter_congr fun j hj ↦ by simp [dropTick, tick, Finset.mem_range.mp hj]

private theorem last_right (i : ℕ) (x y : ℕ → Bool) :
    errors i x (dropTick i y) = errors i x y := by
  unfold errors
  congr 1
  exact Finset.filter_congr fun j hj ↦ by simp [dropTick, tick, Finset.mem_range.mp hj]

private theorem scan_spec (h : ℕ) (x y : ℕ → Bool) (i p q s r : ℕ)
    (hp : q ≤ p) (hs : s ≤ p) (hq : r ≤ q) (hr : r ≤ s) :
    h < scan h x y i p q s r ↔
      (∀ d < i, ∀ e < i, h < errors i (dropTick d x) (dropTick e y) + p) ∧
      (∀ d < i, h < errors i (dropTick d x) y + q) ∧
      (∀ e < i, h < errors i x (dropTick e y) + s) ∧ h < errors i x y + r := by
  induction i generalizing p q s r with
  | zero => simp [scan, errors]
  | succ i ih =>
    rw [scan]
    split
    · exact iff_of_true (by omega) ⟨fun _ _ _ _ ↦ by omega,
        fun _ _ ↦ by omega, fun _ _ ↦ by omega, by omega⟩
    rw [ih (hp := by unfold smaller; omega) (hs := by unfold smaller; omega)
      (hq := by unfold smaller; omega) (hr := by unfold smaller; omega)]
    have low (j : ℕ) (hj : j ≤ i) (f : ℕ → Bool) : dropTick j f i = f (i + 1) := by
      simp [dropTick, tick, not_lt_of_ge hj]
    have lt (j : ℕ) (hj : j < i) (f : ℕ → Bool) : dropTick j f i = f (i + 1) :=
      low j hj.le f
    simp only [extend i, step i, last_left, last_right, low i le_rfl, forall_and]
    simp +contextual only [lt]
    have sm (a b : ℕ) : smaller a b = min a b := by unfold smaller; omega
    simp only [sm, ← min_add_add_left, lt_min_iff, ← Nat.add_assoc, forall_and]
    simp only [add_comm, add_left_comm, and_assoc]
    tauto


/-- The four-state calculation tests every pair of loss locations, including
both endpoints and coincident losses. -/
theorem scan_iff (h i : ℕ) (x y : ℕ → Bool) :
    h < scan h x y i 0 0 0 0 ↔
      ∀ d < i + 1, ∀ e < i + 1, h < errors i (dropTick d x) (dropTick e y) := by
  rw [scan_spec _ _ _ _ _ _ _ _ le_rfl le_rfl le_rfl le_rfl]
  simp only [extend i, last_left, last_right, forall_and, add_zero]
  tauto

private theorem phase (n w a : ℕ) : pulse n w (a % n) = pulse n w a := by
  funext i
  simp [pulse, Nat.add_mod_mod]

/-- Exact decision procedure for arbitrary cutoffs, durations and error budgets. -/
theorem test_iff : test K t L = true ↔ Identifies K t L := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Identifies]
  refine and_congr_right fun hl ↦ ?_
  have hL : L - 1 + 1 = L := by omega
  constructor
  · intro h n m u v a b d e hn hg hm hu hv hd he z hx hy
    have h₁ := Nat.mod_lt a (by omega : 0 < n)
    have h₂ := Nat.mod_lt b (by omega : 0 < m)
    have hc := h _ (mem_candidates.mpr ⟨hn, by omega, hu, h₁⟩) _
      (mem_candidates.mpr ⟨by omega, hm, hv, h₂⟩)
    simp only [hg, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq, phase,
      scan_iff, hL] at hc
    exact (hc d hd e he).not_ge (common_record_iff.mp ⟨z, hx, hy⟩)
  rintro h ⟨n, u, a⟩ hx ⟨m, v, b⟩ hy
  obtain ⟨hn, _, hu, _⟩ := mem_candidates.mp hx
  obtain ⟨_, hm, hv, _⟩ := mem_candidates.mp hy
  by_cases hg : n < m
  · simp only [hg, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq, scan_iff, hL]
    intro d hd e he
    by_contra! hc
    obtain ⟨z, hx, hy⟩ := common_record_iff.mpr hc
    exact h hn hg hm hu hv hd he z hx hy
  simp [hg]

end TDCSG.Walls.DeletedPulse

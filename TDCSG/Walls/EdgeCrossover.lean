/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.PulseDurationBasic

/-!
# Finite substitution budgets for radius-two pulse observations

The certificate compares different orders using whole common cycles and a remainder.
It applies even when a disagreement covers an entire run of one of the two pulses.
-/

@[expose] public section

namespace TDCSG.Walls.EdgeCrossover

open Finset PulseDuration

/-- The flag of a cyclic interval of width `w` and phase `a` at order `n`. -/
def pulse (n w a i : ℕ) : Bool := decide ((i + a) % n < w)

/-- The widths realized on noncentral strict circles at radius two. -/
def AdmissibleWidth (n w : ℕ) : Prop := n / 3 ≤ w ∧ w ≤ (n + 1) / 2

/-- Every pair of different admissible orders has disjoint substitution balls. -/
def Identifies (K t L : ℕ) : Prop :=
  ∀ ⦃n m u v a b : ℕ⦄, 3 ≤ n → n < m → m ≤ K →
    AdmissibleWidth n u → AdmissibleWidth m v →
    ∀ z, errors L (pulse n u a) z ≤ t → errors L (pulse m v b) z ≤ t → False

/-- Compute the distance from a single common cycle and its prefix. -/
def cyclicDistance (n m u v a b L : ℕ) : ℕ :=
  let p := n.lcm m
  L / p * errors p (pulse n u a) (pulse m v b) +
    errors (L % p) (pulse n u a) (pulse m v b)

/-- Canonical representatives of admissible orders, widths, and phases. -/
def candidates (K : ℕ) : List (ℕ × ℕ × ℕ) :=
  ((List.range (K + 1)).filter (fun n ↦ decide (3 ≤ n))).flatMap fun n ↦
    ((List.range (n + 1)).filter (fun w ↦ decide (n / 3 ≤ w ∧ w ≤ (n + 1) / 2))).flatMap
      fun w ↦ (List.range n).map fun a ↦ (n, w, a)

/-- Test the exact substitution budget of a prefix at a given cutoff. -/
def certificate (K t L : ℕ) : Bool :=
  let rows := candidates K
  rows.all fun (n, u, a) ↦ rows.all fun (m, v, b) ↦
    !(n < m) || decide (2 * t < cyclicDistance n m u v a b L)

variable {K t L n m u v a b : ℕ}

private theorem pulse_add_of_dvd (w a i : ℕ) {p : ℕ} (h : n ∣ p) :
    pulse n w a (p + i) = pulse n w a i := by
  obtain ⟨j, rfl⟩ := h
  simp [pulse, Nat.add_assoc]

private theorem pulse_phase (n w a : ℕ) : pulse n w (a % n) = pulse n w a := by
  funext i
  simp [pulse, Nat.add_mod_mod]

private theorem errors_mul_add {x y : ℕ → Bool} {p : ℕ}
    (hx : ∀ i, x (p + i) = x i) (hy : ∀ i, y (p + i) = y i) (q r : ℕ) :
    errors (q * p + r) x y = q * errors p x y + errors r x y := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, add_right_comm, Nat.add_comm (q * p + r) p]
    change count (p + (q * p + r)) (fun i ↦ x i ≠ y i) = _
    rw [count_sum, sum_range_add, ← count_sum]
    simp only [hx, hy, ← count_sum]
    change errors p x y + errors (q * p + r) x y = _
    rw [ih, Nat.succ_mul]
    ac_rfl

/-- The common-cycle calculation equals the Hamming distance on consecutive ticks. -/
theorem cyclicDistance_eq :
    cyclicDistance n m u v a b L = errors L (pulse n u a) (pulse m v b) := by
  unfold cyclicDistance
  rw [← errors_mul_add (fun i ↦ pulse_add_of_dvd u a i (Nat.dvd_lcm_left n m))
    (fun i ↦ pulse_add_of_dvd v b i (Nat.dvd_lcm_right n m)), Nat.div_add_mod']

/-- The enumeration contains exactly the legal canonical phases. -/
theorem mem_candidates :
    (n, u, a) ∈ candidates K ↔ 3 ≤ n ∧ n ≤ K ∧ AdmissibleWidth n u ∧ a < n := by
  simp [candidates, AdmissibleWidth, List.mem_flatMap, and_assoc, and_left_comm, and_comm]
  omega

/-- The executable test is necessary and sufficient for order recovery on the prefix. -/
theorem certificate_iff : certificate K t L = true ↔ Identifies K t L := by
  simp only [certificate, List.all_eq_true]
  constructor
  · intro h n m u v a b hn hnm hm hu hv z hx hy
    have hnK := hnm.le.trans hm
    have ha := Nat.mod_lt a (by omega : 0 < n)
    have hb := Nat.mod_lt b (by omega : 0 < m)
    have hd := h _ (mem_candidates.mpr ⟨hn, hnK, hu, ha⟩) _
      (mem_candidates.mpr ⟨by omega, hm, hv, hb⟩)
    simp only [hnm, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq,
      cyclicDistance_eq, pulse_phase] at hd
    exact (not_le_of_gt hd) (common_record_iff.mp ⟨z, hx, hy⟩)
  · rintro h ⟨n, u, a⟩ hx ⟨m, v, b⟩ hy
    obtain ⟨hn, _, hu, _⟩ := mem_candidates.mp hx
    obtain ⟨_, hm, hv, _⟩ := mem_candidates.mp hy
    by_cases hnm : n < m
    · simp only [hnm, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq,
        cyclicDistance_eq]
      by_contra! hd
      obtain ⟨z, hx, hy⟩ := common_record_iff.mpr hd
      exact h hn hnm hm hu hv z hx hy
    · simp [hnm]

/-- Counting the ticks where a replay no longer guarantees agreement gives a valid
substitution budget, independently of the error sources or clustering. -/
theorem replay_unique {badX badY : ℕ → Prop}
    [DecidablePred badX] [DecidablePred badY] (hc : certificate K t L = true)
    (hn : 3 ≤ n) (hnm : n < m) (hm : m ≤ K) (hu : AdmissibleWidth n u)
    (hv : AdmissibleWidth m v) (z : ℕ → Bool) (hX : count L badX ≤ t)
    (hY : count L badY ≤ t)
    (hx : ∀ i < L, ¬badX i → pulse n u a i = z i)
    (hy : ∀ i < L, ¬badY i → pulse m v b i = z i) : False := by
  apply (certificate_iff.mp hc) hn hnm hm hu hv z
  · refine (card_le_card ?_).trans hX
    intro i
    simp only [mem_filter, mem_range]
    exact fun ⟨hi, h⟩ ↦ ⟨hi, by_contra fun hb ↦ h (hx i hi hb)⟩
  · refine (card_le_card ?_).trans hY
    intro i
    simp only [mem_filter, mem_range]
    exact fun ⟨hi, h⟩ ↦ ⟨hi, by_contra fun hb ↦ h (hy i hi hb)⟩

private theorem four_eight_control :
    ∀ (u : Fin 3) (v : Fin 5) (a : Fin 4) (b : Fin 8),
      1 ≤ u.val → 2 ≤ v.val →
      2 ≤ errors 8 (pulse 4 u a) (pulse 8 v b) ∧
        1 ≤ errors 7 (pulse 4 u a) (pulse 8 v b) := by
  decide

/-- The sharp lower distance for orders four and eight, for every width and phase. -/
theorem four_eight_lower (hu : AdmissibleWidth 4 u) (hv : AdmissibleWidth 8 v) :
    2 * (L / 8) + (L % 8 - 6) ≤ errors L (pulse 4 u a) (pulse 8 v b) := by
  obtain ⟨hu, hu'⟩ := hu
  obtain ⟨hv, hv'⟩ := hv
  obtain ⟨h₈, h₇⟩ := four_eight_control
    ⟨u, by omega⟩ ⟨v, by omega⟩ ⟨a % 4, by omega⟩ ⟨b % 8, by omega⟩
    (by omega) (by omega)
  simp only [pulse_phase] at h₈ h₇
  have hp : Nat.lcm 4 8 = 8 := by decide
  rw [← cyclicDistance_eq, cyclicDistance, hp]
  have hq := Nat.mul_le_mul_left (L / 8) h₈
  have hr : L % 8 - 6 ≤ errors (L % 8) (pulse 4 u a) (pulse 8 v b) := by
    by_cases h : L % 8 = 7
    · rwa [h]
    · have : L % 8 - 6 = 0 := by omega
      simp [this]
  omega

private theorem four_eight_witness_remainder :
    ∀ r : Fin 8, errors r (pulse 4 2 2) (pulse 8 2 6) = r.val - 6 := by
  decide

/-- Width two and adjacent discrepancies realize the lower distance at every length. -/
theorem four_eight_witness :
    errors L (pulse 4 2 2) (pulse 8 2 6) = 2 * (L / 8) + (L % 8 - 6) := by
  have hp : Nat.lcm 4 8 = 8 := by decide
  have h₈ : errors 8 (pulse 4 2 2) (pulse 8 2 6) = 2 := by decide
  rw [← cyclicDistance_eq, cyclicDistance, hp, h₈,
    four_eight_witness_remainder ⟨L % 8, by omega⟩, Nat.mul_comm]

/-- Every identifying prefix must first survive the order-four versus order-eight
obstruction. The pair itself needs exactly this length. -/
theorem four_eight_obstruction (hK : 8 ≤ K) (h : Identifies K t L) :
    8 * t + 7 ≤ L := by
  have hd : 2 * t < errors L (pulse 4 2 2) (pulse 8 2 6) := by
    by_contra! he
    obtain ⟨z, hx, hy⟩ := common_record_iff.mpr he
    exact h (by decide : 3 ≤ 4) (by decide : 4 < 8) hK
      (by unfold AdmissibleWidth; decide) (by unfold AdmissibleWidth; decide) z hx hy
  rw [four_eight_witness] at hd
  omega

end TDCSG.Walls.EdgeCrossover

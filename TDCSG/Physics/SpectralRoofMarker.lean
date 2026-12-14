/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SpectralRoof
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A binary marker clock

The alphabet has two bits and a marker. Each single-marker periodic stream reads
the logarithm of the integer whose binary expansion is a leading one followed by
the bits. The roof is positive and has exponentially small variation on long prefixes.
-/

@[expose] public section

noncomputable section

open Real

namespace TDCSG.Physics.Spectral.Marker

/-- The marker is `none`. -/
abbrev Stream := ℕ → Option Bool

/-- Bit `j` after the initial symbol contributes only before the next marker. -/
def digit (w : Stream) (j : ℕ) : ℝ :=
  if w (j + 1) = some true ∧ ∀ i < j, w (i + 1) ≠ none then (1 / 2) ^ (j + 1) else 0

/-- Fractional binary value read after the initial symbol. -/
def fraction (w : Stream) : ℝ := ∑' j, digit w j

/-- Time at the first symbol. A block shares one tick between its marker and last bit. -/
def tick (w : Stream) : ℝ :=
  if w 0 = none then log 2 / 2 + log (1 + fraction w)
  else if w 1 = none then log 2 / 2 else log 2

private theorem digit_bounds (w : Stream) (j : ℕ) :
    0 ≤ digit w j ∧ digit w j ≤ (1 / 2 : ℝ) ^ (j + 1) := by
  unfold digit
  split <;> constructor <;> first | exact le_rfl | positivity

private theorem fraction_nonneg (w : Stream) : 0 ≤ fraction w :=
  tsum_nonneg (fun j ↦ (digit_bounds w j).1)

theorem tick_lower (w : Stream) : log 2 / 2 ≤ tick w := by
  have h := log_nonneg (show 1 ≤ 1 + fraction w by linarith [fraction_nonneg w])
  have := log_pos (by norm_num : (1 : ℝ) < 2)
  unfold tick
  split_ifs <;> linarith

private theorem digit_tail (w : Stream) (k : ℕ) :
    Summable (fun i ↦ digit w (i + k)) ∧
      ∑' i, digit w (i + k) ≤ (1 / 2 : ℝ) ^ k := by
  let r : ℝ := 1 / 2
  have hr : 0 ≤ r := by norm_num [r]
  have hr' : r < 1 := by norm_num [r]
  have hs := (summable_geometric_of_lt_one hr hr').mul_left (r ^ (k + 1))
  have h (i : ℕ) : digit w (i + k) ≤ r ^ (k + 1) * r ^ i := by
    rw [← pow_add, show k + 1 + i = i + k + 1 by omega]
    exact (digit_bounds _ _).2
  have hd := hs.of_nonneg_of_le (fun i ↦ (digit_bounds w (i + k)).1) h
  refine ⟨hd, (hd.tsum_le_tsum h hs).trans ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr', pow_succ]
  unfold r
  exact le_of_eq (by ring)

private theorem log_difference {x y ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : 0 ≤ ε) (h : x - y ≤ ε) : log (1 + x) - log (1 + y) ≤ ε := by
  rw [← log_div (by positivity) (by positivity)]
  apply (log_le_sub_one_of_pos (by positivity)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  nlinarith

private theorem fraction_difference {w v : Stream} {k : ℕ}
    (h : ∀ i ≤ k, w i = v i) : fraction w - fraction v ≤ (1 / 2 : ℝ) ^ k := by
  have hs (x : Stream) : Summable (digit x) := by simpa using (digit_tail x 0).1
  have he : ∑ j ∈ Finset.range k, digit w j = ∑ j ∈ Finset.range k, digit v j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    have ha : (∀ i < j, w (i + 1) ≠ none) ↔ (∀ i < j, v (i + 1) ≠ none) :=
      forall_congr' fun i ↦ forall_congr' fun hi ↦ by rw [h (i + 1) (by omega)]
    simp only [digit, h (j + 1) hj', ha]
  rw [fraction, fraction, ← (hs w).sum_add_tsum_nat_add k,
    ← (hs v).sum_add_tsum_nat_add k, he, add_sub_add_left_eq_sub]
  exact (sub_le_self _ (tsum_nonneg fun i ↦ (digit_bounds v (i + k)).1)).trans (digit_tail w k).2

/-- Matching symbols at positions zero through `k ≥ 1` give variation at most `2⁻ᵏ`. -/
theorem tick_variation {w v : Stream} {k : ℕ} (hk : 1 ≤ k) (h : ∀ i ≤ k, w i = v i) :
    |tick w - tick v| ≤ (1 / 2 : ℝ) ^ k := by
  simp only [tick, h 0 (Nat.zero_le _), h 1 hk]
  split
  · rw [add_sub_add_left_eq_sub, abs_sub_le_iff]
    exact ⟨log_difference (fraction_nonneg _) (fraction_nonneg _) (by positivity)
      (fraction_difference h), log_difference (fraction_nonneg _) (fraction_nonneg _)
        (by positivity) (fraction_difference fun i hi ↦ (h i hi).symm)⟩
  · rw [sub_self, abs_zero]
    positivity

/-- Repeat a marker followed by the first `k` bits. -/
def repeatBlock (b : ℕ → Bool) (k : ℕ) : Stream := fun j ↦
  if j % (k + 1) = 0 then none else some (b (j % (k + 1) - 1))

theorem repeatBlock_periodic (b : ℕ → Bool) (k : ℕ) :
    Function.Periodic (repeatBlock b k) (k + 1) := by
  intro j
  simp only [repeatBlock, Nat.add_mod_right]

theorem repeatBlock_bit (b : ℕ → Bool) {j k : ℕ} (hj : j < k) :
    repeatBlock b k (j + 1) = some (b j) := by
  simp [repeatBlock, Nat.mod_eq_of_lt (Nat.succ_lt_succ hj)]

/-- Binary fraction of the first `k` bits. -/
def binary (b : ℕ → Bool) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, if b j then (1 / 2 : ℝ) ^ (j + 1) else 0

theorem fraction_repeatBlock (b : ℕ → Bool) (k : ℕ) :
    fraction (repeatBlock b k) = binary b k := by
  rw [fraction, tsum_eq_sum (s := Finset.range k)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    have he : ∀ i < j, repeatBlock b k (i + 1) ≠ none := by
      intro i hi
      rw [repeatBlock_bit b (hi.trans hj')]
      simp
    simp only [digit, and_iff_left he, repeatBlock_bit b hj', Option.some.injEq]
  · intro j hj
    rw [Finset.mem_range] at hj
    unfold digit
    apply ite_eq_right
    rintro ⟨hd, he⟩
    have hz : repeatBlock b k (k + 1) = none := by simp [repeatBlock]
    rcases (le_of_not_gt hj).eq_or_lt with rfl | hl
    · simp [hz] at hd
    · exact he k hl hz

private theorem binary_append (b : ℕ → Bool) (k : ℕ) (a : Bool) :
    binary (fun j ↦ if j = k then a else b j) (k + 1) =
      binary b k + if a then (1 / 2 : ℝ) ^ (k + 1) else 0 := by
  rw [binary, Finset.sum_range_succ, binary]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [ne_of_lt (Finset.mem_range.mp hj)]
  · simp

/-- Strip the low bit recursively, leaving an implicit leading one. -/
theorem binary_exists {n : ℕ} (hn : 0 < n) :
    ∃ (b : ℕ → Bool) (k : ℕ), (1 < n → 0 < k) ∧ 1 + binary b k = n / (2 : ℝ) ^ k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 1
    · subst n
      exact ⟨fun _ ↦ false, 0, by simp [binary]⟩
    obtain ⟨b, k, _, hb⟩ := ih (n / 2) (by omega) (by omega)
    refine ⟨fun j ↦ if j = k then decide (n % 2 = 1) else b j, k + 1,
      fun _ ↦ Nat.succ_pos _, ?_⟩
    rw [binary_append, ← add_assoc, hb, one_div, inv_pow]
    have he : (n : ℝ) = 2 * ↑(n / 2) + ↑(n % 2) := by
      exact_mod_cast (Nat.div_add_mod n 2).symm
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with hr | hr <;>
      rw [he, hr, pow_succ] <;> norm_num <;> field_simp

theorem repeatBlock_time (b : ℕ → Bool) {k : ℕ} (hk : 0 < k) :
    (∑ j ∈ Finset.range (k + 1), tick (fun i ↦ repeatBlock b k (j + i))) =
      k * log 2 + log (1 + binary b k) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h0 : repeatBlock b (k + 1) 0 = none := by simp [repeatBlock]
  have h1 : repeatBlock b (k + 1) (k + 1 + 1) = none := by simp [repeatBlock]
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  have h : (∑ j ∈ Finset.range k, tick (fun i ↦ repeatBlock b (k + 1) (j + 1 + i))) =
      k * log 2 := by
    conv => rhs; rw [← nsmul_eq_mul, ← Finset.card_range k, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    simp [tick, repeatBlock_bit b (show j < k + 1 by omega),
      repeatBlock_bit b (Nat.succ_lt_succ hj')]
  rw [h]
  simp only [tick, zero_add, add_zero, repeatBlock_bit b (Nat.lt_succ_self k), h0, h1,
    reduceCtorEq, ↓reduceIte, fraction_repeatBlock, Nat.cast_succ]
  ring

/-- One marker per primitive period. The clock is the same for every integer. -/
theorem realizes {n : ℕ} (hn : 2 ≤ n) :
    ∃ (w : Stream) (m : ℕ), 2 ≤ m ∧ Function.Periodic w m ∧ w 0 = none ∧
      (∀ j, 0 < j → j < m → w j ≠ none) ∧
      (∑ j ∈ Finset.range m, tick (fun i ↦ w (j + i))) = log n := by
  obtain ⟨b, k, hk, hb⟩ := binary_exists (show 0 < n by omega)
  have hk' := hk hn
  refine ⟨repeatBlock b k, k + 1, by omega, repeatBlock_periodic _ _,
    by simp [repeatBlock], ?_, ?_⟩
  · intro j hj hj'
    simp [repeatBlock, Nat.mod_eq_of_lt hj', hj.ne']
  · rw [repeatBlock_time b hk', hb, log_div (by positivity) (by positivity), log_pow]
    ring

/-- Even on the single-marker primitive cycles, no finite menu spans all period sums.
This also excludes every finite-block roof plus a coboundary. -/
theorem escapes_menu {E : Type*} [Finite E] (t : E → ℝ) :
    ∃ (w : Stream) (m : ℕ), 2 ≤ m ∧ Function.Periodic w m ∧ w 0 = none ∧
      (∀ j, 0 < j → j < m → w j ≠ none) ∧
      (∑ j ∈ Finset.range m, tick (fun i ↦ w (j + i))) ∉ Submodule.span ℚ (Set.range t) := by
  let := Fintype.ofFinite E
  let p : Fin (Fintype.card E + 1) ↪ Nat.Primes :=
    Fin.valEmbedding.trans (Infinite.natEmbedding Nat.Primes)
  by_contra! h
  suffices Fintype.card (Fin (Fintype.card E + 1)) ≤ Fintype.card E by simp at this
  apply prime_card_le_menu (p := fun i ↦ (p i : ℕ)) (fun i ↦ (p i).property)
    (Subtype.val_injective.comp p.injective) t
  intro i
  obtain ⟨w, m, hm, hw, h0, hb, he⟩ := realizes (p i).property.two_le
  refine ⟨1, one_ne_zero, ?_⟩
  simpa only [he, Int.cast_one, one_mul] using h w m hm hw h0 hb

end TDCSG.Physics.Spectral.Marker

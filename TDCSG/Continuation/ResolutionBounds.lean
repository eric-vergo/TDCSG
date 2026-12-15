/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.PrincipalFloor

/-!
# Resolving the first digits at a principal tie

For an odd level against an even one, both deviations from the limiting rows
have the same sign in the difference of readings. A single disagreement through
index `B` costs at least `x ^ B`. Agreement leaves at most two geometric tails.
-/

@[expose] public section

noncomputable section

namespace TDCSG.Continuation.Resolution

open ExceptionalReading PrincipalFloor Finset

variable {n m B : ℕ} {x : ℝ}

/-- The first row retains just powers of two through `B`, the second just odd indices. -/
def Matches (B n m : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ B →
    (i.Coprime n ↔ ∃ j : ℕ, 2 ^ j = i) ∧ (i.Coprime m ↔ Odd i)

theorem Matches.mono {C : ℕ} (h : Matches B n m) (hC : C ≤ B) : Matches C n m :=
  fun i hi hi' ↦ h i hi (hi'.trans hC)

theorem Matches.parity (h : Matches B n m) (hB : 2 ≤ B) : ¬2 ∣ n ∧ 2 ∣ m := by
  obtain ⟨hn, hm⟩ := h 2 (by decide) hB
  exact ⟨Nat.prime_two.coprime_iff_not_dvd.mp (hn.mpr ⟨1, rfl⟩),
    Nat.prime_two.dvd_iff_not_coprime.mpr (mt hm.mp (by decide))⟩

theorem Matches.primes (h : Matches B n m) {p : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hB : p ≤ B) : p ∣ n ∧ ¬p ∣ m := by
  obtain ⟨hn, hm⟩ := h p hp.pos hB
  refine ⟨hp.dvd_iff_not_coprime.mpr fun hc ↦ ?_,
    hp.coprime_iff_not_dvd.mp (hm.mpr (hp.odd_of_ne_two ho))⟩
  obtain ⟨j, hj⟩ := hn.mp hc
  exact hp.coprime_iff_not_dvd.mp (Nat.coprime_two_right.mpr (hp.odd_of_ne_two ho))
    (hp.dvd_of_dvd_pow hj.symm.dvd)

private def excess (n m : ℕ) (x : ℝ) (i : ℕ) : ℝ :=
  ((if i.Coprime n then x ^ i else 0) - term x i) +
    ((if i.Coprime 2 then x ^ i else 0) - (if i.Coprime m then x ^ i else 0))

private theorem hasSum_excess (hn : 0 < n) (hm : 0 < m) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun i : ℕ ↦ excess n m x (i + 1))
      (principal n x - dyadic x + (x / (1 - x ^ 2) - principal m x)) := by
  rw [← principal_two hx]
  exact ((hasSum_principal hn hx).sub (hasSum_term hx)).add
    ((hasSum_principal (by decide : 0 < 2) hx).sub (hasSum_principal hm hx))

private theorem left_nonneg (ho : ¬2 ∣ n) (hx : 0 ≤ x) (i : ℕ) :
    0 ≤ (if i.Coprime n then x ^ i else 0) - term x i := by
  refine sub_nonneg.mpr ?_
  unfold term
  split
  · rename_i hd
    obtain ⟨j, rfl⟩ := hd
    rw [ite_eq_left ((Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_left j)]
  split
  · exact pow_nonneg hx _
  exact le_rfl

private theorem right_nonneg (he : 2 ∣ m) (hx : 0 ≤ x) (i : ℕ) :
    0 ≤ (if i.Coprime 2 then x ^ i else 0) - (if i.Coprime m then x ^ i else 0) := by
  refine sub_nonneg.mpr ?_
  split
  · rename_i hc
    rw [ite_eq_left (hc.of_dvd_right he)]
  split
  · exact pow_nonneg hx _
  exact le_rfl

/-- One incorrect digit already forces the indicated excess, at any interior weight. -/
theorem mismatch_cost (hn : 0 < n) (hm : 0 < m) (ho : ¬2 ∣ n) (he : 2 ∣ m)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (h : ¬ Matches B n m) :
    x ^ B ≤ principal n x - dyadic x + (x / (1 - x ^ 2) - principal m x) := by
  have hs := hasSum_excess hn hm hx
  by_contra! hlt
  apply h
  intro i hi hB
  have hi' := hs.summable.le_tsum (i - 1) (fun j _ ↦
    add_nonneg (left_nonneg ho hx.1.le (j + 1)) (right_nonneg he hx.1.le (j + 1)))
  rw [Nat.sub_add_cancel hi, hs.tsum_eq] at hi'
  have hl := (hi'.trans_lt hlt).trans_le (pow_le_pow_of_le_one hx.1.le hx.2.le hB)
  unfold excess at hl
  refine ⟨⟨fun hc ↦ ?_, ?_⟩, ⟨fun hc ↦ Nat.coprime_two_right.mp (hc.of_dvd_right he),
    fun ha ↦ ?_⟩⟩
  · by_contra hd
    change i ∉ Set.range (fun j : ℕ ↦ 2 ^ j : ℕ → ℕ) at hd
    rw [ite_eq_left hc, term, ite_eq_right hd, sub_zero] at hl
    exact hl.not_ge (le_add_of_nonneg_right (right_nonneg he hx.1.le i))
  · rintro ⟨j, rfl⟩
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_left j
  · by_contra hc
    rw [ite_eq_left (Nat.coprime_two_right.mpr ha), ite_eq_right hc, sub_zero] at hl
    exact hl.not_ge (le_add_of_nonneg_left (left_nonneg ho hx.1.le i))

private theorem matches_of_eq (hn : 0 < n) (hm : 0 < m) (ho : ¬2 ∣ n) (he : 2 ∣ m)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (heq : principal n x = principal m x)
    (hg : x / (1 - x ^ 2) - dyadic x < x ^ B) : Matches B n m := by
  by_contra h
  linarith [mismatch_cost hn hm ho he hx h]

/-- At a genuine tie through `19/25`, a small gap forces both prefixes up to exchange. -/
theorem matches_of_collision (h : collision n m x) (hx : x ≤ 19 / 25)
    (hg : x / (1 - x ^ 2) - dyadic x < x ^ B) : Matches B n m ∨ Matches B m n := by
  obtain ⟨hn, hm, hi, hx', heq⟩ := h
  have hp : ¬(2 ∣ n ↔ 2 ∣ m) :=
    fun h ↦ same_parity hn hm hi h ⟨hx'.1, hx⟩ heq
  by_cases he : 2 ∣ n
  · exact Or.inr (matches_of_eq hm hn (fun h ↦ hp (iff_of_true he h)) he hx' heq.symm hg)
  exact Or.inl (matches_of_eq hn hm he (by_contra fun h ↦ hp (iff_of_false he h)) hx' heq hg)

/-- With both prefixes correct, all remaining deviations fit in two geometric tails. -/
theorem Matches.cost_le (h : Matches B n m) (hn : 0 < n) (hm : 0 < m)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    principal n x - dyadic x + (x / (1 - x ^ 2) - principal m x) ≤
      2 * x ^ (B + 1) / (1 - x) := by
  classical
  have ht := (hasSum_nat_add_iff' B).mpr (hasSum_excess hn hm hx)
  rw [sum_eq_zero (fun i hi ↦ by
    obtain ⟨h₁, h₂⟩ := h (i + 1) (Nat.succ_pos i) (mem_range.mp hi)
    change (i + 1).Coprime n ↔ i + 1 ∈ Set.range (fun j : ℕ ↦ 2 ^ j : ℕ → ℕ) at h₁
    unfold excess term
    rw [← Nat.coprime_two_right] at h₂
    exact (congrArg₂ (· + ·) (sub_eq_zero.mpr (if_congr h₁ rfl rfl))
      (sub_eq_zero.mpr (if_congr h₂.symm rfl rfl))).trans (add_zero _)),
    sub_zero] at ht
  rw [div_eq_mul_inv]
  refine hasSum_le ?_ ht ((hasSum_geometric_of_lt_one hx.1.le hx.2).mul_left _)
  intro i
  have he : i + B + 1 = B + 1 + i := by omega
  rw [he, mul_assoc, ← pow_add]
  have hp := pow_nonneg hx.1.le (B + 1 + i)
  unfold excess term
  rw [two_mul]
  apply add_le_add
  all_goals
    apply sub_le_self _ (by split; exacts [hp, le_rfl]) |>.trans
    split
    exacts [le_rfl, hp]

/-- A strict separation of the limiting rows exceeding both tails yields an earlier tie. -/
theorem Matches.crossing (h : Matches B n m) (hn : 0 < n) (hm : 0 < m) (hB : 2 ≤ B)
    (hx : x ∈ Set.Ioo threshold 1)
    (hg : 2 * x ^ (B + 1) / (1 - x) < x / (1 - x ^ 2) - dyadic x) :
    ∃ y ∈ Set.Ioo threshold x, collision n m y := by
  obtain ⟨ho, he⟩ := h.parity hB
  have hl := odd_even hn hm ho he ⟨threshold_mem.1, le_rfl⟩
  have hu : principal n x < principal m x := by
    linarith [h.cost_le hn hm ⟨threshold_mem.1.trans hx.1, hx.2⟩]
  obtain ⟨y, hy, hy'⟩ := ExceptionalReading.crossing hn hm threshold_mem.1 hx.2 hx.1
    (mul_neg_of_pos_of_neg (sub_pos.mpr hl) (sub_neg.mpr hu))
  exact ⟨y, hy, hn, hm, inequivalent_of_ne (r := x) hu.ne,
    ⟨threshold_mem.1.trans hy.1, hy.2.trans hx.2⟩, hy'⟩

end TDCSG.Continuation.Resolution

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ResolutionBounds

/-!
# Which families approach the infimum of genuine principal ties?

The predicate on the levels may be asymmetric. The orientation of the two
required prefixes is allowed to vary, while the ordered pair must stay in the family.
-/

@[expose] public section

noncomputable section

namespace TDCSG.Continuation.Resolution

open ExceptionalReading PrincipalFloor Filter Topology

variable {n m B : ℕ} {x : ℝ}

/-- Prime tests in the orientation with odd first level and even second level. -/
def PrimePattern (B n m : ℕ) : Prop :=
  ¬2 ∣ n ∧ 2 ∣ m ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ B → p ∣ n ∧ ¬p ∣ m

/-- After reading index two, the odd prime indices suffice to check every digit. -/
theorem matches_iff_primes (hB : 2 ≤ B) : Matches B n m ↔ PrimePattern B n m := by
  refine ⟨fun h ↦ ⟨(h.parity hB).1, (h.parity hB).2, fun _ ↦ h.primes⟩, ?_⟩
  rintro ⟨ho, he, hp⟩ i hi hi'
  refine ⟨⟨fun hc ↦ ?_, ?_⟩, ⟨fun hc ↦ Nat.coprime_two_right.mp (hc.of_dvd_right he),
    fun h ↦ ?_⟩⟩
  · obtain ⟨j, q, hq, heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hi.ne' 2 (by decide)
    by_cases h : q = 1
    · exact ⟨j, by rw [heq, h, mul_one]⟩
    obtain ⟨p, hpr, hd⟩ := Nat.exists_prime_and_dvd h
    have hpi : p ∣ i := heq ▸ dvd_mul_of_dvd_right hd _
    exact (hpr.coprime_iff_not_dvd.mp (hc.of_dvd_left hpi)
      (hp p hpr (fun e ↦ hq (e ▸ hd)) ((Nat.le_of_dvd hi hpi).trans hi')).1).elim
  · rintro ⟨j, rfl⟩
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_left j
  · apply Nat.coprime_of_dvd
    intro p hpr hd
    have hne : p ≠ 2 := fun e ↦
      Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr h) (e ▸ hd)
    exact (hp p hpr hne ((Nat.le_of_dvd hi hd).trans hi')).2

/-- A linear control of the gap by comparison with the odd-index sum alone. -/
theorem gap_le (hx : x ∈ Set.Icc threshold (19 / 25)) :
    x / (1 - x ^ 2) - dyadic x ≤ 9 * (x - threshold) := by
  have hx₀ := threshold_mem.1.trans_le hx.1
  have hx₁ : x < 1 := hx.2.trans_lt (by norm_num)
  have hd : dyadic threshold ≤ dyadic x :=
    hasSum_le (fun j ↦ pow_le_pow_left₀ threshold_mem.1.le hx.1 _)
      (hasSum_dyadic threshold_mem) (hasSum_dyadic ⟨hx₀, hx₁⟩)
  refine (sub_le_sub_left hd _).trans ?_
  have hu := hx.1.trans hx.2
  have hx' := sub_pos.mpr (pow_lt_one₀ hx₀.le hx₁ (by decide : 2 ≠ 0))
  have ht' := sub_pos.mpr (pow_lt_one₀ threshold_mem.1.le threshold_mem.2 (by decide : 2 ≠ 0))
  have hc : 1 + x * threshold ≤ 9 * ((1 - x ^ 2) * (1 - threshold ^ 2)) := by
    have h₁ := mul_le_mul hx.2 hu threshold_mem.1.le (by norm_num)
    have h₂ := mul_le_mul (sub_le_sub_left (pow_le_pow_left₀ hx₀.le hx.2 2) 1)
      (sub_le_sub_left (pow_le_pow_left₀ threshold_mem.1.le hu 2) 1)
      (by norm_num) hx'.le
    linarith
  rw [threshold_eq, div_sub_div _ _ hx'.ne' ht'.ne', div_le_iff₀ (mul_pos hx' ht')]
  linarith only [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hx.1)]

/-- A uniform distance criterion with no dependence on the presentation levels. -/
theorem matches_of_close (h : collision n m x) (hx : x ≤ 19 / 25)
    (hd : x < threshold + threshold ^ B / 9) : Matches B n m ∨ Matches B m n := by
  have hl := threshold_lt_of_mem ⟨n, m, h⟩
  refine matches_of_collision h hx ((gap_le ⟨hl.le, hx⟩).trans_lt ?_)
  exact lt_of_lt_of_le (by linarith) (pow_le_pow_left₀ threshold_mem.1.le hl.le B)

/-- For each chosen right endpoint, a single sufficient cutoff works for every pair. -/
theorem crossing_cutoff (hx : x ∈ Set.Ioo threshold 1) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ n m : ℕ, 0 < n → 0 < m → Matches B n m →
      ∃ y ∈ Set.Ioo threshold x, collision n m y := by
  have h₀ := threshold_mem.1.trans hx.1
  have ht : Tendsto (fun B : ℕ ↦ 2 * x ^ (B + 1) / (1 - x)) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one h₀.le hx.2
    simpa only [pow_succ, zero_mul, mul_zero, zero_div] using
      ((h.mul_const x).const_mul 2).div_const (1 - x)
  obtain ⟨B, hB, hg⟩ := ((eventually_ge_atTop 2).and
    (ht.eventually (gt_mem_nhds (sub_pos.mpr (above hx))))).exists
  exact ⟨B, hB, fun _ _ hn hm h ↦ h.crossing hn hm hB hx hg⟩

/-- Ordered positive levels in the family have genuine ties arbitrarily close above
the first possible weight. Both levels and the tie may depend on the tolerance. -/
def Approaches (P : ℕ → ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n m : ℕ, P n m ∧ ∃ x ∈ Set.Ioo threshold (threshold + ε), collision n m x

/-- A necessary and sufficient finite-prefix test, uniform over all ordered families. -/
theorem approaches_iff (P : ℕ → ℕ → Prop) :
    Approaches P ↔ ∀ B : ℕ, ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ P n m ∧
      (Matches B n m ∨ Matches B m n) := by
  constructor
  · intro h B
    have hl : threshold < 19 / 25 := bounds.2.trans (by norm_num)
    obtain ⟨n, m, hP, x, hx, hc⟩ := h (min (19 / 25 - threshold) (threshold ^ B / 9))
      (lt_min (sub_pos.mpr hl) (div_pos (pow_pos threshold_mem.1 _) (by norm_num)))
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp (sub_lt_iff_lt_add'.mpr hx.2)
    exact ⟨n, m, hc.1, hc.2.1, hP, matches_of_close hc (by linarith) (by linarith)⟩
  intro h ε hε
  obtain ⟨y, hy, hu⟩ := exists_between (lt_min (lt_add_of_pos_right threshold hε) threshold_mem.2)
  obtain ⟨hu₁, hu₂⟩ := lt_min_iff.mp hu
  obtain ⟨B, hB, hcross⟩ := crossing_cutoff ⟨hy, hu₂⟩
  obtain ⟨n, m, hn, hm, hp, hmatch⟩ := h B
  refine ⟨n, m, hp, ?_⟩
  rcases hmatch with h' | h'
  · obtain ⟨x, hx, hc⟩ := hcross n m hn hm h'
    exact ⟨x, ⟨hx.1, hx.2.trans hu₁⟩, hc⟩
  obtain ⟨x, hx, _, _, _, hx', he⟩ := hcross m n hm hn h'
  obtain ⟨ho, he'⟩ := h'.parity hB
  have hne := (odd_even hm hn ho he' ⟨threshold_mem.1, le_rfl⟩).ne
  exact ⟨x, ⟨hx.1, hx.2.trans hu₁⟩, hn, hm, inequivalent_of_ne (r := threshold) hne,
    hx', he.symm⟩

/-- The same test using only the primality and divisibility of bounded indices. -/
theorem approaches_iff_primes (P : ℕ → ℕ → Prop) :
    Approaches P ↔ ∀ B : ℕ, ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ P n m ∧
      (PrimePattern B n m ∨ PrimePattern B m n) := by
  rw [approaches_iff]
  constructor
  · intro h B
    obtain ⟨n, m, hn, hm, hp, hmatch⟩ := h (max 2 B)
    have aux {u v : ℕ} (h : Matches (max 2 B) u v) : PrimePattern B u v := by
      obtain ⟨ho, he, hpr⟩ := (matches_iff_primes (le_max_left ..)).mp h
      exact ⟨ho, he, fun p h₁ h₂ h₃ ↦ hpr p h₁ h₂ (h₃.trans (le_max_right ..))⟩
    exact ⟨n, m, hn, hm, hp, hmatch.imp aux aux⟩
  intro h B
  obtain ⟨n, m, hn, hm, hp, hmatch⟩ := h (max 2 B)
  have aux {u v : ℕ} (h : PrimePattern (max 2 B) u v) : Matches B u v :=
    ((matches_iff_primes (le_max_left ..)).mpr h).mono (le_max_right ..)
  exact ⟨n, m, hn, hm, hp, hmatch.imp aux aux⟩

end TDCSG.Continuation.Resolution

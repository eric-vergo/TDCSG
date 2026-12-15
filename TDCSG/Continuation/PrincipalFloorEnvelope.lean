/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.PrincipalFloorSeries

/-!
# A strict envelope for levels of opposite parity

The odd level must retain each power of two and at least one other positive
index. A product of small odd primes approaches this lower bound from above.
-/

@[expose] public section

noncomputable section

namespace TDCSG.Continuation.PrincipalFloor

open ExceptionalReading Finset Filter Topology

variable {x : ℝ} {n m B : ℕ}

open Classical in
/-- Sparse power series digit at index `i`, including zero at index zero. -/
def term (x : ℝ) (i : ℕ) : ℝ :=
  if i ∈ Set.range (fun j : ℕ ↦ 2 ^ j : ℕ → ℕ) then x ^ i else 0

theorem hasSum_term (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun i : ℕ ↦ term x (i + 1)) (dyadic x) := by
  have hs : HasSum (term x) (dyadic x) := by
    have hi := (pow_right_strictMono₀ (show 1 < (2 : ℕ) by decide)).injective
    apply (hi.hasSum_iff (fun i h ↦ by simp [term, h])).mp
    apply (hasSum_dyadic hx).congr_fun
    intro j
    exact ite_eq_left ⟨j, rfl⟩
  have hz : 0 ∉ Set.range (fun j : ℕ ↦ 2 ^ j : ℕ → ℕ) := by
    rintro ⟨j, h⟩
    exact (pow_ne_zero j (by decide : (2 : ℕ) ≠ 0)) h
  simpa [term, hz] using (hasSum_nat_add_iff' 1).mpr hs

private theorem coprime_pow (ho : ¬2 ∣ n) {i : ℕ}
    (h : i ∈ Set.range (fun j : ℕ ↦ 2 ^ j : ℕ → ℕ)) : i.Coprime n := by
  obtain ⟨j, rfl⟩ := h
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_left j

/-- Every odd level has a strictly larger reading than the powers of two alone. -/
theorem dyadic_lt (hn : 0 < n) (ho : ¬2 ∣ n) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    dyadic x < principal n x := by
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (n + 2)
  have hc : Nat.Coprime p n :=
    hp'.coprime_iff_not_dvd.mpr (fun h ↦ (Nat.le_of_dvd hn h).not_gt (by omega))
  have hd : p ∉ Set.range (fun j : ℕ ↦ 2 ^ j : ℕ → ℕ) := by
    rintro ⟨j, hj⟩
    have he := hp'.dvd_of_dvd_pow (show p ∣ (2 : ℕ) ^ j from hj.symm.dvd)
    exact (Nat.le_of_dvd (by decide : 0 < 2) he).not_gt (by omega)
  refine hasSum_lt (i := p - 1) ?_ ?_ (hasSum_term hx) (hasSum_principal hn hx)
  · intro i
    dsimp only [term]
    split
    · rename_i h
      rw [ite_eq_left (coprime_pow ho h)]
    split
    · exact pow_nonneg hx.1.le _
    · exact le_rfl
  · rw [Nat.sub_add_cancel hp'.pos, ite_eq_left hc, term, ite_eq_right hd]
    exact pow_pos hx.1 _

theorem principal_two (hx : x ∈ Set.Ioo (0 : ℝ) 1) : principal 2 x = x / (1 - x ^ 2) := by
  have hs := (hasSum_multiples (by decide : 0 < 1) hx).sub
    (hasSum_multiples (by decide : 0 < 2) hx)
  have he : multiples 1 x - multiples 2 x = x / (1 - x ^ 2) := by
    have h₁ := sub_ne_zero.mpr hx.2.ne'
    have h₂ := sub_ne_zero.mpr (pow_lt_one₀ hx.1.le hx.2 (by decide : 2 ≠ 0)).ne'
    simp only [multiples, pow_one]
    field_simp
    ring
  rw [← he]
  apply (hasSum_principal (by decide : 0 < 2) hx).unique
  apply hs.congr_fun
  intro i
  simp only [Nat.coprime_comm (n := i + 1), Nat.prime_two.coprime_iff_not_dvd]
  by_cases h : 2 ∣ i + 1 <;> simp [h]

/-- Comparing an odd level with an even one gives a strict envelope at every weight. -/
theorem envelope (hn : 0 < n) (hm : 0 < m) (ho : ¬2 ∣ n) (he : 2 ∣ m)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    dyadic x - x / (1 - x ^ 2) < principal n x - principal m x := by
  rw [← principal_two hx]
  suffices principal m x ≤ principal 2 x by linarith [dyadic_lt hn ho hx]
  refine hasSum_le ?_ (hasSum_principal hm hx) (hasSum_principal (by decide : 0 < 2) hx)
  intro i
  split
  · rename_i h
    rw [ite_eq_left (h.of_dvd_right he)]
  split
  · exact pow_nonneg hx.1.le _
  · exact le_rfl

/-- The product of the odd primes through `B`, with empty product one. -/
def oddLevel (B : ℕ) : ℕ :=
  ∏ p ∈ (range (B + 1)).filter (fun p ↦ p.Prime ∧ p ≠ 2), p

theorem oddLevel_pos (B : ℕ) : 0 < oddLevel B :=
  prod_pos fun _ h ↦ (mem_filter.mp h).2.1.pos

theorem oddLevel_odd (B : ℕ) : ¬2 ∣ oddLevel B := by
  rw [← Nat.prime_two.coprime_iff_not_dvd, oddLevel, Nat.coprime_prod_right_iff]
  intro p h
  obtain ⟨_, hp, hne⟩ := mem_filter.mp h
  exact (Nat.coprime_primes Nat.prime_two hp).mpr hne.symm

theorem oddLevel_coprime {i : ℕ} (hi : 0 < i) (hB : i ≤ B) :
    i.Coprime (oddLevel B) ↔ ∃ j : ℕ, 2 ^ j = i := by
  refine ⟨fun hc ↦ ?_, coprime_pow (oddLevel_odd B)⟩
  obtain ⟨j, t, ht, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hi.ne' 2 (by decide)
  by_cases hu : t = 1
  · exact ⟨j, by rw [he, hu, mul_one]⟩
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hu
  have hpi : p ∣ i := he ▸ dvd_mul_of_dvd_right hd _
  have hpo : p ∣ oddLevel B :=
    dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_of_dvd hi hpi).trans hB)), hp, fun e ↦ ht (e ▸ hd)⟩)
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpi, hpo⟩ hc).elim

/-- At a fixed weight the finite envelope misses its limit by at most a geometric tail. -/
theorem oddLevel_gap (B : ℕ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    principal (oddLevel B) x - dyadic x ∈ Set.Ioc 0 (x ^ (B + 1) / (1 - x)) := by
  refine ⟨sub_pos.mpr (dyadic_lt (oddLevel_pos B) (oddLevel_odd B) hx), ?_⟩
  have hs := (hasSum_principal (oddLevel_pos B) hx).sub (hasSum_term hx)
  have ht := (hasSum_nat_add_iff' B).mpr hs
  rw [sum_eq_zero (fun i hi ↦ by
    have h : (i + 1).Coprime (oddLevel B) ↔ _ :=
      oddLevel_coprime (B := B) (Nat.succ_pos i) (mem_range.mp hi)
    unfold term
    split_ifs with hc hd hd
    · exact sub_self _
    · exact (hd (h.mp hc)).elim
    · exact (hc (h.mpr hd)).elim
    · exact sub_self _), sub_zero] at ht
  rw [div_eq_mul_inv]
  refine hasSum_le ?_ ht ((hasSum_geometric_of_lt_one hx.1.le hx.2).mul_left _)
  intro i
  have he : i + B + 1 = B + 1 + i := by omega
  rw [he, ← pow_add]
  have hp : 0 ≤ x ^ (B + 1 + i) := pow_nonneg hx.1.le _
  unfold term
  split_ifs <;> linarith

theorem tendsto_oddLevel (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun B ↦ principal (oddLevel B) x) atTop (𝓝 (dyadic x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun B : ℕ ↦ x ^ (B + 1) / (1 - x))
    (fun _ ↦ norm_nonneg _) (fun B ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_pos (oddLevel_gap B hx).1]
    exact (oddLevel_gap B hx).2
  · have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hx.1.le hx.2
    simpa only [pow_succ, zero_mul, zero_div] using (ht.mul_const x).div_const (1 - x)

end TDCSG.Continuation.PrincipalFloor

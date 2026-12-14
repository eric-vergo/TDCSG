/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MultiplicativeSpectrumDenominator
public import TDCSG.Continuation.MultiplicativeSpectrumFourier

/-!
# Excluding higher prime power periods

A prime-square denominator and the chord count restrict the period to a prime or its square.
Parseval excludes the saturated square case when each individual weight has modulus at most
`(p - 1) / p²`.
-/

@[expose] public section

namespace TDCSG.Continuation.MultiplicativeSpectrum

open Finset

variable {s : Finset ℂ} {c : ℂ → ℂ} {p : ℕ}

/-- At a positive prime power period the total squared magnitude is its totient. -/
theorem sum_norm_sq_prime_pow (hs : 0 ∉ s) (hc : ∀ z ∈ s, c z ≠ 0)
    (hm : Complete (moment s c)) (hp : p.Prime) {e : ℕ} (he : 0 < e)
    (hq : period s = p ^ e) :
    ∑ n ∈ range (p ^ e), ‖moment s c n‖ ^ 2 = ((p ^ e).totient : ℝ) := by
  classical
  have hpos := pow_pos hp.pos e
  have hper := (periodic_iff_period_dvd hs hc (p ^ e)).mpr (by rw [hq])
  have hpzero : moment s c p = 0 := moment_eq_zero_of_dvd_period hs hc hm
    (by rw [hq]; exact dvd_pow_self _ he.ne') hp.one_lt
  have hnorm (n : ℕ) : ‖moment s c n‖ ^ 2 = if (p ^ e).Coprime n then 1 else 0 := by
    split_ifs with h
    · have hn := hm.ne_zero_of_coprime hpos hper h.symm
      rcases hm.norm_eq_zero_or_one hpos hper n with hz | ho
      · exact (hn (norm_eq_zero.mp hz)).elim
      · simp [ho]
    · have hd : p ∣ n := by simpa [Nat.coprime_pow_left_iff he, hp.coprime_iff_not_dvd] using h
      obtain ⟨k, rfl⟩ := hd
      simp [hm.mul hpos hper, hpzero]
  simp_rw [hnorm, ← sum_filter]
  simp [Nat.totient_eq_card_coprime]

/-- If there is no constant term, the chord frequency budget and individual weight bound
force least period `p`. -/
theorem period_eq_prime (hs : 0 ∉ s) (h₁ : 1 ∉ s) (hc : ∀ z ∈ s, c z ≠ 0)
    (hm : Complete (moment s c)) (hp : p.Prime) (hcard : s.card ≤ p * (p - 1))
    (hint : ∀ z ∈ s, IsIntegral ℤ ((p : ℂ) ^ 2 * c z))
    (hsat : s.card = p * (p - 1) → ∀ z ∈ s, ‖c z‖ ≤ ((p : ℝ) - 1) / (p : ℝ) ^ 2) :
    period s = p := by
  classical
  obtain ⟨e, he⟩ := period_eq_prime_pow hs hc hm hp hint
  have hepos : 0 < e := by
    by_contra! h
    have hper := (periodic_iff_period_dvd hs hc 1).mpr (by simp [he, Nat.eq_zero_of_le_zero h])
    have hz (z : ℂ) (hz' : z ∈ s) : z = 1 := by simpa using (periodic_iff hs hc 1).mp hper z hz'
    have hsum : moment s c 1 = 0 := sum_eq_zero fun z hz' ↦ (h₁ (hz z hz' ▸ hz')).elim
    exact one_ne_zero (hm.1.symm.trans hsum)
  have hlower := totient_le_card hs hc hm hp hepos he
  rw [Nat.totient_prime_pow hp hepos] at hlower
  have helim : e ≤ 2 := by
    by_contra! h
    have hlt : p < p ^ (e - 1) := calc
      p = p ^ 1 := (pow_one p).symm
      _ < p ^ (e - 1) := pow_lt_pow_right₀ hp.one_lt (by omega)
    exact (not_le_of_gt ((mul_lt_mul_iff_left₀ (Nat.sub_pos_of_lt hp.one_lt)).mpr hlt))
      (hlower.trans hcard)
  suffices e = 1 by simp [he, this]
  by_contra hne
  have he2 : e = 2 := by omega
  subst e
  have hsat' : s.card = p * (p - 1) := hcard.antisymm (by simpa using hlower)
  have hsum := sum_norm_sq_prime_pow hs hc hm hp (e := 2) (by decide) he
  have hper := (periodic_iff_period_dvd hs hc (p ^ 2)).mpr (by rw [he])
  rw [parseval (pow_pos hp.pos _) ((periodic_iff hs hc _).mp hper), Nat.totient_prime_pow_succ hp 1,
    pow_one, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one, Nat.cast_pow] at hsum
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hP : (p : ℝ) ≠ 0 := by positivity
  have hmean : ∑ z ∈ s, ‖c z‖ ^ 2 = ((p : ℝ) - 1) / p := by
    apply (eq_div_iff hP).mpr
    apply mul_left_cancel₀ hP
    linear_combination hsum
  have hb : ((p : ℝ) - 1) / p ^ 2 < 1 / p := by
    calc
      _ < (p : ℝ) / p ^ 2 := (div_lt_div_iff_of_pos_right (sq_pos_of_ne_zero hP)).mpr (by linarith)
      _ = 1 / (p : ℝ) := by field_simp
  have hlt := calc
    ∑ z ∈ s, ‖c z‖ ^ 2 ≤ ∑ _z ∈ s, (((p : ℝ) - 1) / p ^ 2) ^ 2 :=
      sum_le_sum fun z hz ↦ pow_le_pow_left₀ (norm_nonneg _) (hsat hsat' z hz) _
    _ = (p : ℝ) * ((p : ℝ) - 1) * (((p : ℝ) - 1) / p ^ 2) ^ 2 := by
      simp [hsat', Nat.cast_sub hp.one_lt.le]
    _ < (p : ℝ) * ((p : ℝ) - 1) * (1 / (p : ℝ)) ^ 2 := by
      gcongr
    _ = ((p : ℝ) - 1) / p := by field_simp
  exact (not_lt_of_ge hmean.ge) hlt

/-- At prime period, a table without a constant frequency occupies exactly the primitive roots. -/
theorem support_eq_primitiveRoots (hs : 0 ∉ s) (h₁ : 1 ∉ s) (hc : ∀ z ∈ s, c z ≠ 0)
    (hm : Complete (moment s c)) (hp : p.Prime) (hq : period s = p) :
    s = primitiveRoots p ℂ := by
  classical
  have hper := (periodic_iff_period_dvd hs hc p).mpr (by rw [hq])
  have hroot := (periodic_iff hs hc p).mp hper
  refine Subset.antisymm (fun z hz ↦ ?_) ?_
  · rw [mem_primitiveRoots hp.pos, IsPrimitiveRoot.iff_orderOf]
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_iff_pow_eq_one.mpr (hroot z hz)) with ho | ho
    · exact (h₁ (orderOf_eq_one_iff.mp ho ▸ hz)).elim
    · exact ho
  · simpa only [pow_one] using
      (primitiveRoots_subset_of_period_eq (e := 1) hs hc hm hp (by decide)
        (by simpa only [pow_one] using hq))

/-- Every occupied nonconstant coefficient at prime period has squared modulus `1 / p`. -/
theorem norm_sq_coeff_of_prime_period (hs : 0 ∉ s) (h₁ : 1 ∉ s) (hc : ∀ z ∈ s, c z ≠ 0)
    (hm : Complete (moment s c)) (hp : p.Prime) (hq : period s = p)
    {z : ℂ} (hz : z ∈ s) : ‖c z‖ ^ 2 = 1 / (p : ℝ) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have he := support_eq_primitiveRoots hs h₁ hc hm hp hq
  have hper := (periodic_iff_period_dvd hs hc p).mpr (by rw [hq])
  have hroot := (periodic_iff hs hc p).mp hper
  have hprim (w : ℂ) (hw : w ∈ s) : IsPrimitiveRoot w p :=
    (mem_primitiveRoots hp.pos).mp (he ▸ hw)
  have hnorm (w : ℂ) (hw : w ∈ s) : ‖c w‖ = ‖c z‖ := by
    obtain ⟨b, -, hb, rfl⟩ := (hprim z hz).isPrimitiveRoot_iff.mp (hprim w hw)
    have hb' : 0 < b := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, Nat.coprime_zero_left] at hb
      exact hp.ne_one hb
    exact norm_coeff_pow_eq_of_coprime hs hc hm hp.pos hper hz hb hb'
  have hmass := sum_norm_sq_prime_pow hs hc hm hp (e := 1) (by decide) (by simpa using hq)
  rw [pow_one, parseval hp.pos hroot, Nat.totient_prime hp] at hmass
  have hcard : s.card = p - 1 := by rw [he, Complex.card_primitiveRoots, Nat.totient_prime hp]
  rw [sum_congr rfl (fun w hw ↦ by rw [hnorm w hw])] at hmass
  simp only [sum_const, nsmul_eq_mul, hcard, Nat.cast_sub hp.one_lt.le, Nat.cast_one] at hmass
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  apply (eq_div_iff (by positivity : (p : ℝ) ≠ 0)).mpr
  apply mul_left_cancel₀ (show (p : ℝ) - 1 ≠ 0 by positivity)
  linear_combination hmass

end TDCSG.Continuation.MultiplicativeSpectrum

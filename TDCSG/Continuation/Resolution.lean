/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ResolutionFamilies
public import TDCSG.Continuation.DegreeBalance

/-!
# Disk data at the infimum of principal ties

At fixed positive degree ratio, opposite golden contact tests orient the two
levels. The prescribed residue counts can accompany arbitrarily early genuine
ties exactly when the first count is odd and the second is a power of two.
The same levels can still have any prescribed number of further ties near one.
-/

@[expose] public section

namespace TDCSG.Continuation.Resolution

open ExceptionalReading PrincipalFloor OpeningSynthesis SeparationSynthesis
open CriticalRadius CriticalRadius.Sturmian CriticalRadius.Sturmian.SpellingReduction

local notation "μ" => SpellingReduction.multiplicity

variable {n m d e X Y k : ℕ} {a x : ℝ}

/-- Every qualifying family still qualifies after any fixed bound on the larger degree
has been exceeded. -/
theorem Approaches.unbounded {P : ℕ → ℕ → Prop} (h : Approaches P) (D : ℕ) :
    Approaches (fun n m ↦ P n m ∧ D < max n.totient m.totient) := by
  rw [approaches_iff] at h ⊢
  intro B
  obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (D + 3)
  obtain ⟨n, m, hn, hm, hP, h'⟩ := h (max p B)
  have aux {u v : ℕ} (hu : 0 < u) (h : Matches (max p B) u v) : D < u.totient := by
    have hd := (h.primes hpr (by omega) (le_max_left ..)).1
    refine lt_of_lt_of_le ?_ (Nat.le_of_dvd (Nat.totient_pos.mpr hu) (Nat.totient_dvd_of_dvd hd))
    rw [Nat.totient_prime hpr]
    omega
  refine ⟨n, m, hn, hm, ⟨hP, ?_⟩, h'.imp (fun h ↦ h.mono (le_max_right ..))
    (fun h ↦ h.mono (le_max_right ..))⟩
  exact lt_max_iff.mpr (h'.imp (aux hn) (aux hm))

/-- At levels with a nontrivial cofactor, even a prime-power level has enough
diagonal residues to realize the given divisor. -/
theorem realize_of_cofactor {b : ℕ} (hn : 0 < n) (hb : 1 < b) (hd : b * d ∣ n) :
    ∃ s t : ℕ, 1 < s ∧ 1 < t ∧ s.lcm t = n ∧ μ s t = d := by
  have hbn := (Nat.dvd_mul_right b d).trans hd
  have hn' := hb.trans_le (Nat.le_of_dvd hn hbn)
  rw [multiplicity_level_iff hn']
  by_cases h : IsPrimePow n
  · obtain ⟨p, j, hp, hj, he⟩ := (isPrimePow_nat_iff _).mp h
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hpb := prime_dvd_order hp hb (he.symm ▸ hbn : b ∣ p ^ (i + 1))
    rw [multiplicity_prime_power hp ((Nat.lcm_self n).trans he.symm), Nat.gcd_self,
      Nat.dvd_div_iff_mul_dvd (hpb.trans hbn)]
    exact (mul_dvd_mul_right hpb d).trans hd
  rw [multiplicity_of_not_prime_power (by rwa [Nat.lcm_self]) (by rwa [Nat.lcm_self]),
    Nat.gcd_self]
  exact (Nat.dvd_mul_left d b).trans hd

/-- Joint data for two disk experiments. The ratio of the field degrees is `Y / X`.
The contact tests use the indicated orders, and all `k` later comparisons use their
same lcm levels. -/
def DiskPair (d e X Y k : ℕ) (a : ℝ) (n m : ℕ) : Prop :=
  X * Module.finrank ℚ (cyclotomicField n) = Y * Module.finrank ℚ (cyclotomicField m) ∧
    (∃ s t u v : ℕ, 1 < s ∧ 1 < t ∧ 1 < u ∧ 1 < v ∧ s.lcm t = n ∧ u.lcm v = m ∧
      μ s t = d ∧ μ u v = e ∧ ∀ R : ℝ, GoldenTwoRims s t R ∧ ¬ GoldenTwoRims u v R) ∧
    ∃ z : Fin k → ℝ, StrictAnti z ∧ ∀ i, z i ∈ Set.Ioo a 1 ∧ principal n (z i) = principal m (z i)

private theorem counts_of_matches (h : DiskPair d e X Y k a n m) (hm : 0 < m)
    (hp : Matches (max 5 e) n m ∨ Matches (max 5 e) m n) :
    Odd d ∧ ∃ j : ℕ, e = 2 ^ j := by
  obtain ⟨s, t, u, v, hs, ht, hu, hv, hn', hm', hd, he, hg⟩ := h.2.1
  have h₅ : 5 ∣ n := hn' ▸ (goldenTwoRims_iff hs ht 0).mp (hg 0).1
  have hp' := hp.resolve_right fun h ↦
    (h.primes Nat.prime_five (by decide) (le_max_left ..)).2 h₅
  have hdn : d ∣ n := by rw [← hd, ← hn']; exact multiplicity_dvd_level hs ht
  have hem : e ∣ m := by rw [← he, ← hm']; exact multiplicity_dvd_level hu hv
  refine ⟨Nat.coprime_two_left.mp (Nat.prime_two.coprime_iff_not_dvd.mpr
    fun h₂ ↦ (hp'.parity (by omega)).1 (h₂.trans hdn)), ?_⟩
  have he' := Nat.pos_of_dvd_of_pos hem hm
  obtain ⟨j, q, hq, heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd he'.ne' 2 (by decide)
  have hqe : q ∣ e := heq ▸ Nat.dvd_mul_left ..
  have hq' := Nat.coprime_two_left.mp (Nat.prime_two.coprime_iff_not_dvd.mpr hq)
  have hc := (hp' q hq'.pos ((Nat.le_of_dvd he' hqe).trans (le_max_right ..))).2.mpr hq'
  exact ⟨j, by rw [heq, hc.eq_one_of_dvd (hqe.trans hem), mul_one]⟩

/-- A single sufficiently early tie already forces the restriction on the counts.
The exclusion interval depends only on the second prescribed count. -/
theorem DiskPair.counts (h : DiskPair d e X Y k a n m) (hc : collision n m x)
    (hx : x ≤ 19 / 25) (hd : x < threshold + threshold ^ (max 5 e) / 9) :
    Odd d ∧ ∃ j : ℕ, e = 2 ^ j :=
  counts_of_matches h hc.2.1 (matches_of_close hc hx hd)

private theorem pair_with_prefix (hX : 0 < X) (hY : 0 < Y) (ha : a ∈ Set.Ioo threshold 1)
    (hd : Odd d) (he : ∃ j : ℕ, e = 2 ^ j) {B : ℕ} (hB : 5 ≤ B) (k : ℕ) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ DiskPair d e X Y k a n m ∧ Matches B n m := by
  obtain ⟨j, rfl⟩ := he
  have hb : 1 < oddLevel B := by
    have h : Matches B (oddLevel B) 2 :=
      fun _ hi hi' ↦ ⟨oddLevel_coprime hi hi', Nat.coprime_two_right⟩
    exact Nat.prime_five.one_lt.trans_le (Nat.le_of_dvd (oddLevel_pos B)
      (h.primes Nat.prime_five (by decide) hB).1)
  obtain ⟨n, m, hn, hm, h₁, h₂, hr, _, z, hz, hz'⟩ :=
    DegreeBalance.unbounded_ratio (Nat.mul_pos (oddLevel_pos B) hd.pos)
      (v := 2 * 2 ^ j) (by positivity) hX hY B k ⟨(threshold_mem.1.trans ha.1).le, ha.2⟩
  have hp : Matches B n m := by
    intro i hi hi'
    rw [(h₁.tests hi hi').2, (h₂.tests hi hi').2, Nat.coprime_mul_iff_right,
      Nat.coprime_mul_iff_right, oddLevel_coprime hi hi']
    refine ⟨and_iff_left_of_imp ?_, (and_iff_left_of_imp fun h ↦ h.pow_right j).trans
      Nat.coprime_two_right⟩
    rintro ⟨l, rfl⟩
    exact (Nat.coprime_two_left.mpr hd).pow_left l
  obtain ⟨s, t, hs, ht, hst, hsd⟩ := realize_of_cofactor hn hb h₁.dvd
  obtain ⟨u, v, hu, hv, huv, hue⟩ := realize_of_cofactor hm (by decide : 1 < 2) h₂.dvd
  refine ⟨n, m, hn, hm, ⟨?_, ⟨s, t, u, v, hs, ht, hu, hv, hst, huv, hsd, hue, fun R ↦ ?_⟩,
    z, hz, fun i ↦ ⟨(hz' i).1, (hz' i).2.1⟩⟩, hp⟩
  · rwa [finrank_cyclotomicField_of_ne_zero hn.ne', finrank_cyclotomicField_of_ne_zero hm.ne']
  rw [goldenTwoRims_iff hs ht, goldenTwoRims_iff hu hv, hst, huv]
  exact hp.primes Nat.prime_five (by decide) hB

/-- Exactly the odd first counts and power-of-two second counts allow genuine ties
arbitrarily close above the infimum, with the specified ratio and later ties. -/
theorem disk_iff (hX : 0 < X) (hY : 0 < Y) (ha : a ∈ Set.Ioo threshold 1) :
    Approaches (DiskPair d e X Y k a) ↔ Odd d ∧ ∃ j : ℕ, e = 2 ^ j := by
  rw [approaches_iff]
  constructor
  · intro h
    obtain ⟨n, m, _, hm, hp, h'⟩ := h (max 5 e)
    exact counts_of_matches hp hm h'
  rintro ⟨hd, he⟩ B
  obtain ⟨n, m, hn, hm, hp, h⟩ := pair_with_prefix hX hY ha hd he (le_max_left 5 B) k
  exact ⟨n, m, hn, hm, hp, Or.inl (h.mono (le_max_right ..))⟩

/-- Among experiments with a common residue count, only count one survives. -/
theorem common_iff (hX : 0 < X) (hY : 0 < Y) (ha : a ∈ Set.Ioo threshold 1) :
    Approaches (DiskPair d d X Y k a) ↔ d = 1 := by
  rw [disk_iff hX hY ha]
  constructor
  · rintro ⟨h, j, hj⟩
    exact ((Nat.coprime_two_right.mpr h).pow_right j).eq_one_of_dvd hj.dvd
  rintro rfl
  exact ⟨by decide, 0, rfl⟩

end TDCSG.Continuation.Resolution

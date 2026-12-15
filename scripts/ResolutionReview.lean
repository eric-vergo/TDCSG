/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Independent checks of the principal crossing and its disk constraints -/

namespace TDCSG.Continuation.ResolutionReview

open ExceptionalReading PrincipalFloor Resolution OpeningSynthesis
open CriticalRadius CriticalRadius.Sturmian.SpellingReduction Physics.SpinMask Walls.MixedSpelling

set_option maxRecDepth 4096 in
/-- Seven dyadic terms locate the limiting root between adjacent ten-billionths. -/
theorem bracket :
    threshold ∈ Set.Ioo (7586512733 / 10000000000 : ℝ) (7586512734 / 10000000000) := by
  let a : ℝ := 7586512733 / 10000000000
  let b : ℝ := 7586512734 / 10000000000
  have ha : a ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [a]
  have hb : b ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [b]
  have hl : a / (1 - a ^ 2) < dyadic a := by
    refine lt_of_lt_of_le ?_ (dyadic_bounds ha 7).1
    norm_num [Finset.sum_range_succ, a]
  have hu : dyadic b < b / (1 - b ^ 2) := by
    refine lt_of_le_of_lt (dyadic_bounds hb 7).2 ?_
    norm_num [Finset.sum_range_succ, b]
  change a < threshold ∧ threshold < b
  constructor
  · by_contra! h
    rcases h.eq_or_lt with he | ht
    · rw [← he, threshold_eq] at hl
      exact hl.false
    exact hl.not_ge (above ⟨ht, ha.2⟩).le
  by_contra! h
  rcases h.eq_or_lt with he | ht
  · rw [he, threshold_eq] at hu
    exact hu.false
  exact hu.not_ge (below ⟨hb.1, ht⟩).le

/-- Repeating a prime changes the degree while retaining the whole principal series. -/
theorem two_four {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    principal 2 x = principal 4 x := by
  apply (hasSum_principal (by decide : 0 < 2) hx).unique
  apply (hasSum_principal (by decide : 0 < 4) hx).congr_fun
  intro i
  exact if_congr (Nat.coprime_pow_right_iff (by decide : 0 < 2) (i + 1) 2).symm rfl rfl

/-- A reading equality at the endpoint need not be a genuine tie. -/
theorem endpoint :
    principal 2 threshold = principal 4 threshold ∧ principal 2 threshold ≠ principal 3 threshold ∧
      threshold ∉ collisions := by
  refine ⟨two_four threshold_mem, ?_, sharp.2⟩
  intro he
  have h := (PrincipalFloor.principal_eq_iff (by decide : 0 < 2) (by decide : 0 < 3)
    ⟨threshold_mem.1, le_rfl⟩).mp he 2 Nat.prime_two
  exact (by decide : ¬2 ∣ 3) (h.mp (dvd_refl 2))

/-- Reversing the coefficient pattern preserves the order of the family predicate. -/
theorem reversed : Approaches (fun n m ↦ n = 2 ∧ ∃ B, m = oddLevel B) := by
  apply (approaches_iff _).mpr
  intro B
  exact ⟨2, oddLevel B, by decide, oddLevel_pos B, ⟨rfl, B, rfl⟩, Or.inr
    (fun i hi hi' ↦ ⟨oddLevel_coprime hi hi', Nat.coprime_two_right⟩)⟩

/-- Fixing both numerical levels is too restrictive. -/
theorem fixed (n m : ℕ) : ¬ Approaches (fun a b ↦ a = n ∧ b = m) := by
  intro h
  obtain ⟨a, b, ⟨⟨rfl, rfl⟩, hD⟩, _⟩ :=
    h.unbounded (max n.totient m.totient) 1 one_pos
  exact hD.false

/-- The minimizing odd product paired with four first misses the target at 53. -/
theorem cutoff : Matches 52 (oddLevel 47) 4 ∧ ¬ Matches 53 (oddLevel 47) 4 := by
  constructor
  · rw [← PriceFloor.oddLevel_52]
    intro i hi hi'
    refine ⟨oddLevel_coprime hi hi', ?_⟩
    exact (Nat.coprime_pow_right_iff (by decide : 0 < 2) i 2).trans Nat.coprime_two_right
  intro h
  have hd := (h.primes (by decide : Nat.Prime 53) (by decide) le_rfl).1
  rw [PriceFloor.oddLevel_47] at hd
  exact (by decide : ¬53 ∣ 307444891294245705) hd

/-- These are divisibility constraints on the golden side, even at the upper endpoint. -/
theorem forced {n m : ℕ} {x : ℝ} (h : collision n m x) (hx : x ≤ 758652 / 1000000)
    (hn : 5 ∣ n) :
    307444891294245705 ∣ n ∧ 85287729364992000 ∣ Module.finrank ℚ (cyclotomicField n) := by
  have h₅ := (cutoff.1.primes Nat.prime_five (by decide) (by decide)).1
  have hd := (PriceFloor.level_divisibility h hx).resolve_right fun hb ↦
    Nat.prime_five.coprime_iff_not_dvd.mp (hb.2.2.of_dvd_left h₅) hn
  rw [← PriceFloor.oddLevel_47, ← PriceFloor.totient_oddLevel_47,
    finrank_cyclotomicField_of_ne_zero h.1.ne']
  exact ⟨hd.1, Nat.totient_dvd_of_dvd hd.1⟩

/-- Both minima are simultaneous even with two nontrivial signed residue counts.
The counts refer to all affine spellings, independently of the contact experiments. -/
theorem sharp_orders :
    ∃ x ∈ Set.Ioo threshold (758652 / 1000000),
      collision (oddLevel 47) 4 x ∧ max (oddLevel 47) 4 = 307444891294245705 ∧
      max (Module.finrank ℚ (cyclotomicField (oddLevel 47)))
        (Module.finrank ℚ (cyclotomicField 4)) = 85287729364992000 ∧
      Nat.lcm (oddLevel 47) 5 = oddLevel 47 ∧ Nat.lcm 4 4 = 4 ∧
      (∀ R, GoldenTwoRims (oddLevel 47) 5 R ∧ ¬ GoldenTwoRims 4 4 R) ∧
      ∀ w : Word,
        {z | ∃ u : Word, point (oddLevel 47) 5 u = point (oddLevel 47) 5 w ∧
          root (oddLevel 47) ^ turns u false = z}.ncard = 5 ∧
        {z | ∃ u : Word, point 4 4 u = point 4 4 w ∧ root 4 ^ turns u false = z}.ncard = 2 := by
  obtain ⟨x, hx, hn, _, _, hx', he⟩ := PriceFloor.crossing
  have hN : 1 < oddLevel 47 := by rw [PriceFloor.oddLevel_47]; decide
  have h₃ := (cutoff.1.primes Nat.prime_three (by decide) (by decide)).1
  have h₅ := (cutoff.1.primes Nat.prime_five (by decide) (by decide)).1
  have hL := Nat.lcm_eq_left h₅
  have h₄ : Nat.lcm 4 4 = 2 ^ (1 + 1) := by decide
  have hp : ¬ IsPrimePow (oddLevel 47) := by
    intro hp
    obtain ⟨p, j, hpr, _, heq⟩ := (isPrimePow_nat_iff _).mp hp
    rw [← heq] at h₃ h₅
    have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp
      (Nat.prime_three.dvd_of_dvd_pow h₃)
    have h' := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hpr).mp
      (Nat.prime_five.dvd_of_dvd_pow h₅)
    omega
  have hne := (odd_even hn (by decide : 0 < 4) (oddLevel_odd 47) (by decide)
    ⟨threshold_mem.1, le_rfl⟩).ne'
  refine ⟨x, hx, ⟨hn, by decide, inequivalent_of_ne (r := threshold) hne, hx',
    he.trans (two_four hx')⟩, ?_, ?_, hL, Nat.lcm_self 4, ?_, ?_⟩
  · rw [PriceFloor.oddLevel_47]
    decide
  · rw [finrank_cyclotomicField_of_ne_zero hn.ne', finrank_cyclotomicField_of_ne_zero (by decide),
      PriceFloor.totient_oddLevel_47]
    decide
  · intro R
    rw [goldenTwoRims_iff hN (by decide), hL, goldenTwoRims_iff (by decide) (by decide)]
    exact ⟨h₅, by decide⟩
  intro w
  rw [ncard_residues hN (by decide), ncard_residues (by decide) (by decide),
    multiplicity_of_not_prime_power (hL.symm ▸ hN) (hL.symm ▸ hp), Nat.gcd_eq_right h₅,
    multiplicity_prime_power Nat.prime_two h₄]
  decide

/-- A fixed nonunit degree ratio allows both degrees to escape. The later ties
are three distinct genuine collisions at the very same levels. -/
theorem later (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n m x, DiskPair 9 4 3 2 3 (4 / 5) n m ∧
      D < n.totient ∧ D < m.totient ∧ x ∈ Set.Ioo threshold (threshold + ε) ∧ collision n m x ∧
      ∃ z : Fin 3 → ℝ, StrictAnti z ∧ ∀ i, x < z i ∧ collision n m (z i) := by
  have ha : (4 / 5 : ℝ) ∈ Set.Ioo threshold 1 := ⟨bounds.2.trans (by norm_num), by norm_num⟩
  have h : Approaches (DiskPair 9 4 3 2 3 (4 / 5)) :=
    (disk_iff (by decide) (by decide) ha).mpr ⟨by decide, 2, rfl⟩
  obtain ⟨n, m, ⟨hp, hD⟩, x, hx, hc⟩ := h.unbounded (2 * D) _
    (lt_min hε (sub_pos.mpr ha.1))
  have hr := hp.1
  rw [finrank_cyclotomicField_of_ne_zero hc.1.ne',
    finrank_cyclotomicField_of_ne_zero hc.2.1.ne'] at hr
  obtain ⟨he, hx'⟩ := lt_min_iff.mp (sub_lt_iff_lt_add'.mpr hx.2)
  obtain ⟨z, hz, h'⟩ := hp.2.2
  refine ⟨n, m, x, hp, by omega, by omega, ⟨hx.1, sub_lt_iff_lt_add'.mp he⟩, hc, z, hz, ?_⟩
  intro i
  obtain ⟨⟨hi, hi'⟩, heq⟩ := h' i
  exact ⟨(show x < 4 / 5 by linarith).trans hi, hc.1, hc.2.1, hc.2.2.1,
    ⟨(by norm_num : (0 : ℝ) < 4 / 5).trans hi, hi'⟩, heq⟩

/-- An odd factor on the second side prevents any early tie throughout this interval. -/
theorem excluded {n m X Y k d : ℕ} {x a : ℝ}
    (hp : DiskPair d 3 X Y k a n m) (hc : collision n m x) : 19 / 25 < x := by
  by_contra! hx
  have hd : x < threshold + threshold ^ (max 5 3) / 9 := by
    have hl : (3 / 4 : ℝ) < threshold := lt_trans (by norm_num) bounds.1
    have h := pow_le_pow_left₀ (by norm_num) hl.le (max 5 3)
    norm_num at h ⊢
    linarith
  obtain ⟨j, hj⟩ := (hp.counts hc hx hd).2
  exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hj.dvd)

/-- The excluded count pair does occur for equal degrees at a later genuine tie. -/
theorem late_only :
    ∃ n m x, DiskPair 1 3 1 1 1 (4 / 5) n m ∧ 4 / 5 < x ∧ collision n m x := by
  obtain ⟨s, t, u, v, hs, ht, hu, hv, hd, he, hr, hg, z, hz, hh⟩ :=
    DegreeBalance.contrast_ratio (X := 1) (Y := 1) one_pos one_pos 1 3 1
      (a := 4 / 5) (by norm_num) (by decide) (by decide) (by decide)
  have hn := Nat.lcm_pos (zero_lt_one.trans hs) (zero_lt_one.trans ht)
  have hm := Nat.lcm_pos (zero_lt_one.trans hu) (zero_lt_one.trans hv)
  have hne : principal (s.lcm t) threshold ≠ principal (u.lcm v) threshold := by
    intro h
    have h₅ := (PrincipalFloor.principal_eq_iff hn hm ⟨threshold_mem.1, le_rfl⟩).mp h
      5 Nat.prime_five
    exact (hg 0).2 ((goldenTwoRims_iff hu hv 0).mpr
      (h₅.mp ((goldenTwoRims_iff hs ht 0).mp (hg 0).1)))
  obtain ⟨⟨hl, hu'⟩, heq, _⟩ := hh 0
  exact ⟨_, _, z 0, ⟨hr, ⟨s, t, u, v, hs, ht, hu, hv, rfl, rfl, hd, he, hg⟩,
    z, hz, fun i ↦ ⟨(hh i).1, (hh i).2.1⟩⟩, hl, hn, hm, inequivalent_of_ne (r := threshold) hne,
    ⟨(by norm_num : (0 : ℝ) < 4 / 5).trans hl, hu'⟩, heq⟩

/-- At the sharp orders both coefficient estimates apply at the same point. -/
theorem gap {x : ℝ} (h : collision (oddLevel 47) 4 x) :
    x ^ 53 ≤ x / (1 - x ^ 2) - dyadic x ∧
      x / (1 - x ^ 2) - dyadic x ≤ 2 * x ^ 53 / (1 - x) := by
  have hl := mismatch_cost h.1 h.2.1 (oddLevel_odd 47) (by decide) h.2.2.2.1 cutoff.2
  have hu := cutoff.1.cost_le h.1 h.2.1 h.2.2.2.1
  have he : principal (oddLevel 47) x = principal 4 x := h.2.2.2.2
  constructor <;> linarith

/-- Both experiments can meet the noncrystallographic order condition as well. -/
theorem sharp_admissible :
    ∃ x ∈ Set.Ioo threshold (758652 / 1000000),
      collision (oddLevel 47) 8 x ∧ max (oddLevel 47) 8 = 307444891294245705 ∧
      max (Module.finrank ℚ (cyclotomicField (oddLevel 47)))
        (Module.finrank ℚ (cyclotomicField 8)) = 85287729364992000 ∧
      Nat.lcm (oddLevel 47) 5 = oddLevel 47 ∧ Nat.lcm 8 8 = 8 ∧
      Supercritical.Admissible (oddLevel 47) 5 ∧ Supercritical.Admissible 8 8 ∧
      (∀ R, GoldenTwoRims (oddLevel 47) 5 R ∧ ¬ GoldenTwoRims 8 8 R) ∧
      ∀ w : Word,
        {z | ∃ u : Word, point (oddLevel 47) 5 u = point (oddLevel 47) 5 w ∧
          root (oddLevel 47) ^ turns u false = z}.ncard = 5 ∧
        {z | ∃ u : Word, point 8 8 u = point 8 8 w ∧ root 8 ^ turns u false = z}.ncard = 4 := by
  obtain ⟨x, hx, hc, _, _, hl, _, hg, hr⟩ := sharp_orders
  have hx' := hc.2.2.2.1
  have he : principal 2 x = principal 8 x := by
    apply (hasSum_principal (by decide : 0 < 2) hx').unique
    apply (hasSum_principal (by decide : 0 < 8) hx').congr_fun
    intro i
    exact if_congr (Nat.coprime_pow_right_iff (by decide : 0 < 3) (i + 1) 2).symm rfl rfl
  have hne := (odd_even hc.1 (by decide : 0 < 8) (oddLevel_odd 47) (by decide)
    ⟨threshold_mem.1, le_rfl⟩).ne'
  have h₈ : Nat.lcm 8 8 = 2 ^ (2 + 1) := by decide
  refine ⟨x, hx, ⟨hc.1, by decide, inequivalent_of_ne (r := threshold) hne, hx',
    hc.2.2.2.2.trans ((two_four hx').symm.trans he)⟩,
    ?_, ?_, hl, Nat.lcm_self 8, ?_, ?_, fun R ↦ ⟨(hg R).1, ?_⟩, fun w ↦ ⟨(hr w).1, ?_⟩⟩
  · rw [PriceFloor.oddLevel_47]
    decide
  · rw [finrank_cyclotomicField_of_ne_zero hc.1.ne', finrank_cyclotomicField_of_ne_zero (by decide),
      PriceFloor.totient_oddLevel_47]
    decide
  · rw [Supercritical.Admissible, hl, PriceFloor.oddLevel_47]
    decide
  · unfold Supercritical.Admissible
    decide
  · rw [goldenTwoRims_iff (by decide) (by decide)]
    decide
  rw [ncard_residues (by decide) (by decide), multiplicity_prime_power Nat.prime_two h₈]
  decide

open Finset in
/-- At fixed prime count the initial odd primes minimize the reading through 19/25. -/
theorem initial_primes {B n : ℕ} {x : ℝ} (hn : 0 < n) (ho : ¬ 2 ∣ n)
    (hB : n.primeFactors.card ≤ (oddLevel B).primeFactors.card)
    (hx : x ∈ Set.Ioc (0 : ℝ) (19 / 25)) :
    principal (oddLevel B) x ≤ principal n x ∧
      (n.primeFactors ≠ (oddLevel B).primeFactors → principal (oddLevel B) x < principal n x) := by
  have hl := oddLevel_pos B
  by_cases hi : Inequivalent (1 : DirichletCharacter ℂ n)
      (1 : DirichletCharacter ℂ (oddLevel B))
  · obtain ⟨p, hp | hp⟩ := first_index hn hl hi
    · have h := hp.order hn hl (iff_of_false ho (oddLevel_odd B)) hx
      exact ⟨h.le, fun _ ↦ h⟩
    have hd := hp.prime.dvd_iff_not_coprime.mpr hp.right
    have hf : (oddLevel B).primeFactors =
        (range (B + 1)).filter (fun q ↦ q.Prime ∧ q ≠ 2) :=
      Nat.primeFactors_prod fun _ h ↦ (mem_filter.mp h).2.1
    have hnp : p ∉ (oddLevel B).primeFactors := by
      rw [Nat.mem_primeFactors_of_ne_zero hl.ne']
      exact fun h ↦ hp.prime.coprime_iff_not_dvd.mp hp.left h.2
    have hlt : B < p := by
      by_contra! h
      apply hnp
      rw [hf]
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h), hp.prime,
        fun he ↦ ho (he ▸ hd)⟩
    have hsub : (oddLevel B).primeFactors ⊆ n.primeFactors := by
      intro q hq
      obtain ⟨hpr, hdq⟩ := (Nat.mem_primeFactors_of_ne_zero hl.ne').mp hq
      rw [hf] at hq
      have hq' := (mem_range.mp (mem_filter.mp hq).1).trans_le hlt
      exact Nat.mem_primeFactors.mpr ⟨hpr, hpr.dvd_iff_not_coprime.mpr
        (mt (hp.earlier q hpr.pos hq').mpr (hpr.dvd_iff_not_coprime.mp hdq)), hn.ne'⟩
    rw [eq_of_subset_of_card_le hsub hB] at hnp
    exact (hnp (Nat.mem_primeFactors.mpr ⟨hp.prime, hd, hn.ne'⟩)).elim
  have he (y : ℝ) : principal n y = principal (oddLevel B) y :=
    by_contra fun h ↦ hi (inequivalent_of_ne (r := y) h)
  refine ⟨(he x).symm.le, fun h ↦ (h ?_).elim⟩
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero hn.ne', Nat.mem_primeFactors_of_ne_zero hl.ne']
  exact and_congr_right fun hp ↦ (PrincipalFloor.principal_eq_iff hn hl
    ⟨threshold_mem.1, le_rfl⟩).mp (he threshold) p hp

/-- Replacing the odd support by at least as many initial odd primes, and the even
level by two, gives a tie no later. A changed odd support forces an earlier tie. -/
theorem replacement {B n m : ℕ} {x : ℝ} (hc : collision n m x) (hx : x ≤ 19 / 25)
    (ho : ¬ 2 ∣ n) (he : 2 ∣ m) (hB : n.primeFactors.card ≤ (oddLevel B).primeFactors.card) :
    ∃ y ∈ Set.Ioc threshold x, collision (oddLevel B) 2 y ∧
      (n.primeFactors ≠ (oddLevel B).primeFactors → y < x) := by
  have ht := threshold_lt_of_mem ⟨n, m, hc⟩
  have hx' := hc.2.2.2.1
  have h₂ : principal m x ≤ principal 2 x := by
    refine hasSum_le ?_ (hasSum_principal hc.2.1 hx') (hasSum_principal (by decide : 0 < 2) hx')
    intro i
    split
    · rename_i hi
      rw [ite_eq_left (hi.of_dvd_right he)]
    split
    · exact pow_nonneg hx'.1.le _
    exact le_rfl
  have hn : principal n x ≤ principal 2 x := hc.2.2.2.2.trans_le h₂
  obtain ⟨hl, hs⟩ := initial_primes hc.1 ho hB ⟨hx'.1, hx⟩
  rcases (hl.trans hn).eq_or_lt with hu | hu
  · have hne := (odd_even (oddLevel_pos B) (by decide : 0 < 2) (oddLevel_odd B) (dvd_refl _)
      ⟨threshold_mem.1, le_rfl⟩).ne'
    exact ⟨x, ⟨ht, le_rfl⟩, ⟨oddLevel_pos B, by decide, inequivalent_of_ne (r := threshold) hne,
      hx', hu⟩, fun h ↦ ((hs h).not_ge (hu.symm ▸ hn)).elim⟩
  obtain ⟨y, hy, h⟩ := oddLevel_crossing ⟨ht, hx'.2⟩ hu
  exact ⟨y, ⟨hy.1, hy.2.le⟩, h, fun _ ↦ hy.2⟩

#print axioms PrincipalFloor.sharp
#print axioms PrincipalFloor.oddLevel_infimum
#print axioms PrincipalFloor.principal_eq_iff
#print axioms PrincipalFloor.dyadic_eq_iff
#print axioms PrincipalFloor.transcendental_of_mahler
#print axioms Resolution.approaches_iff_primes
#print axioms Resolution.DiskPair.counts
#print axioms Resolution.disk_iff
#print axioms Resolution.common_iff
#print axioms PriceFloor.least_max_level
#print axioms PriceFloor.least_max_degree
#print axioms bracket
#print axioms endpoint
#print axioms reversed
#print axioms fixed
#print axioms forced
#print axioms sharp_orders
#print axioms later
#print axioms excluded
#print axioms late_only
#print axioms gap
#print axioms sharp_admissible
#print axioms initial_primes
#print axioms replacement

end TDCSG.Continuation.ResolutionReview

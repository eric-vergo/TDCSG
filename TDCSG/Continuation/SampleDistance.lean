/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.MahlerDistance512

/-!
# Individual samples in the six primitive rows at base 512
-/

@[expose] public section

open Polynomial IntermediateField

noncomputable section

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512

/-- The six starts of the primitive rows. -/
def starts : Finset ℕ := {1, 2, 4, 5, 7, 8}

/-- The mode indices for all 24 individual samples. -/
def times : Finset ℕ := (Finset.range 36).filter fun n ↦ n % 3 ≠ 0

/-- Hamming distance counted in single complex samples. -/
def sampleDistance (p q : E[X]) : ℕ := by
  classical
  exact (times.filter fun (t : ℕ) ↦ sample 512 (mapped p) t ≠ sample 512 (mapped q) t).card

/-- The cube of the phase at start `s`, in the coefficient field. -/
def cubicPhase (s : ℕ) : E :=
  ⟨(z ^ 3) ^ s, pow_mem (mem_adjoin_simple_self _ _) _⟩

/-- The degree-eight ambiguity for the stride-three class of `s`. -/
def pencil (s : ℕ) : E[X] := X ^ 8 - C (cubicPhase s) * X

private theorem phase_power (i : ℕ) : z ^ i = root 2 9 i := by
  have he (a h : ℕ) : root a h 1 ^ i = root a h i := by
    simpa [term, mode, node, root] using (term_mode_add (a ^ h) a 0 i).symm
  exact he 2 9

private theorem phase_cubed (i : ℕ) : root 2 9 i ^ 3 = (z ^ 3) ^ i := by
  rw [← phase_power, ← pow_mul, ← pow_mul, Nat.mul_comm]

private theorem primitive_cubic_eq (s : ℕ) (hs : s ∈ starts) :
    minpoly E (root 2 9 s) = X ^ 3 - C (cubicPhase s) := by
  have hi : IsIntegral E (root 2 9 s) := integral_root E (by decide) (by decide) s
  have hidx : indices 9 ({(s, 9)} : Finset Row) = {s} := by
    have h : ∀ k ∈ starts, indices 9 ({(k, 9)} : Finset Row) = {k} := by decide
    exact h s hs
  have hfield : E ≤ ℚ⟮root 2 9 s⟯ := by
    apply adjoin_simple_le_iff.mpr
    have hmod : ∀ k ∈ starts, (k * (3 * k)) % 9 = 3 := by decide
    have he : root 2 9 s ^ (3 * s) = z ^ 3 := by
      rw [← phase_power, ← pow_mul, phase_power, ← root_mod (by decide) (by decide),
        hmod s hs, phase_power]
    rw [← he]
    exact pow_mem (mem_adjoin_simple_self _ _) _
  have hquad : Module.finrank ℚ E = 2 := by
    change Module.finrank ℚ ℚ⟮z ^ 3⟯ = 2
    rw [phase_power, adjoin.finrank (integral_root ℚ (by decide) (by decide) 3), root,
      ← phase_minpoly (show 2 ≤ 2 by decide) (show 0 < 9 by decide), natDegree_cyclotomic]
    decide
  have htot : ∀ k ∈ starts, (9 / Nat.gcd 9 k).totient = 6 := by decide
  have hc := card_mul_degree (show 2 ≤ 2 by decide) (show 0 < 9 by decide) hidx hfield
  rw [hquad, htot s hs, card_singleton E (by decide) (by decide) hidx, adjoin.finrank hi] at hc
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) (monic_X_pow_sub_C _ (by decide))
  · apply minpoly.dvd
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
    exact phase_cubed s
  · rw [natDegree_X_pow_sub_C]
    omega

private theorem total_eq_coeff_at_cap {p : ℂ[X]} (hp : p.natDegree ≤ 8) {m : ℕ} (hm : 0 < m) :
    total 512 p m = p.coeff m := by
  rw [total_eq_sum (by decide) hm hp, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    apply coeff_eq_zero_of_natDegree_lt
    have hpow := Nat.pow_le_pow_right (show 512 > 0 by decide) (Nat.pos_of_ne_zero hj)
    exact hp.trans_lt ((show 8 < 512 ^ 1 by decide).trans_le
      (hpow.trans (Nat.le_mul_of_pos_left _ hm)))
  · simp

private theorem block_at_cap {p : ℂ[X]} (hp : p.natDegree ≤ 8)
    (m : ℕ) (hm : m ∈ classHeads 2 8) :
    (block 2 9 p m).natDegree ≤ (if m = 1 then 3 else 1) := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  have hm2 := (Finset.mem_filter.mp hm).2
  have hm0 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1
  intro i hi
  rw [coeff_block]
  split
  · change total 512 p (m * 2 ^ i) = 0
    rw [total_eq_coeff_at_cap hp (Nat.mul_pos hm0 (by positivity))]
    apply coeff_eq_zero_of_natDegree_lt
    apply hp.trans_lt
    split at hi
    · rename_i he
      subst m
      have h4 : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) hi
      simpa only [one_mul] using (show 8 < 2 ^ 4 by decide).trans_le h4
    · have h2 : 2 ^ 2 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
      have hm3 : m ≥ 3 := by
        by_contra! hn
        interval_cases m <;> simp_all
      exact (show 8 < 3 * 2 ^ 2 by decide).trans_le (Nat.mul_le_mul hm3 h2)
  · rfl

private theorem block_one_eq {p : ℂ[X]} (hp : p.natDegree ≤ 8) {x : ℂ}
    (hd : X ^ 3 - C x ∣ block 2 9 p 1) :
    block 2 9 p 1 = C (p.coeff 8) * (X ^ 3 - C x) := by
  obtain ⟨r, hr⟩ := hd
  have hb := block_at_cap hp 1 (by decide)
  simp only [↓reduceIte] at hb
  have hc : (X ^ 3 - C x : ℂ[X]).natDegree = 3 := natDegree_X_pow_sub_C x
  have hm := monic_X_pow_sub_C x (show 3 ≠ 0 by decide)
  have hdg : r.natDegree = 0 := by
    by_cases h : r = 0
    · simp [h]
    · rw [hr, natDegree_mul hm.ne_zero h, hc] at hb
      omega
  have he := congrArg (fun f : ℂ[X] ↦ f.coeff 3) hr
  rw [coeff_block, ite_eq_left (by decide), show (2 ^ 9 : ℕ) = 512 by decide,
    show (1 * 2 ^ 3 : ℕ) = 8 by decide, total_eq_coeff_at_cap hp (by decide),
    eq_C_of_natDegree_eq_zero hdg, coeff_mul_C, coeff_sub, coeff_X_pow, ite_eq_left rfl,
    coeff_C, ite_eq_right (by decide), sub_zero, one_mul] at he
  rw [hr, eq_C_of_natDegree_eq_zero hdg, ← he, mul_comm]

private theorem valid_mapped {p : E[X]} (hp : Valid 8 p) : Valid 8 (mapped p) := by
  exact ⟨by simp [hp.1], natDegree_map_le.trans hp.2⟩

private theorem valid_sub {p q : E[X]} (hp : Valid 8 p) (hq : Valid 8 q) : Valid 8 (p - q) :=
  ⟨by simp [hp.1, hq.1], (natDegree_sub_le _ _).trans (max_le hp.2 hq.2)⟩

theorem difference_eq_zero_iff (p q : E[X]) (t : ℕ) :
    sample 512 (mapped (p - q)) t = 0 ↔ sample 512 (mapped p) t = sample 512 (mapped q) t := by
  simp only [mapped, Polynomial.map_sub, sample_sub, sub_eq_zero]

private theorem whole_row_kernel {p : E[X]} {s : ℕ} (hp : Valid 8 p) (hs : s ∈ starts)
    (hz : ∀ j : Fin 4, sample 512 (mapped p) (s + 9 * (j : ℕ)) = 0) :
    p = C (p.coeff 8) * pencil s := by
  have hrow : ∀ k ∈ starts, (k, 9) ∈ menu := by decide
  have ht : Tests 2 9 8 {(s, 9)} (mapped p) := by
    intro u hu j hj
    obtain rfl : u = (s, 9) := Finset.mem_singleton.mp hu
    have hj' : j < 4 := by simpa [phasePeriod] using hj
    exact_mod_cast hz ⟨j, hj'⟩
  have hg : ∀ u ∈ ({(s, 9)} : Finset Row), 0 < u.2 ∧ Good 2 (u.2 / Nat.gcd 9 u.2) := by
    intro u hu
    obtain rfl : u = (s, 9) := Finset.mem_singleton.mp hu
    exact good_menu _ (hrow s hs)
  have hidx : ∀ k ∈ starts, indices 9 ({(k, 9)} : Finset Row) = {k} := by decide
  have hd := (Relative.tests_iff_dvd (by decide) (by decide) hg hp.1 hp.2).mp ht
  simp only [annihilator, factors, hidx s hs, Finset.image_singleton, Finset.prod_singleton,
    primitive_cubic_eq _ hs, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C] at hd
  have hp' := valid_mapped hp
  have hb1 := block_one_eq hp'.2 (hd 1 (by decide))
  have hb (m : ℕ) (hm : m ∈ classHeads 2 8) (hm1 : m ≠ 1) : block 2 9 (mapped p) m = 0 := by
    by_contra hn
    have hdeg := natDegree_le_of_dvd (hd m hm) hn
    rw [natDegree_X_pow_sub_C] at hdeg
    have hbound := block_at_cap hp'.2 m hm
    rw [ite_eq_right hm1] at hbound
    exact (by decide : ¬ 3 ≤ 1) (hdeg.trans hbound)
  apply Polynomial.map_injective _ (algebraMap E ℂ).injective
  ext n
  by_cases hn : n ≤ 8
  · interval_cases n
    · simp [hp.1, pencil]
    · have he := congrArg (fun f : ℂ[X] ↦ f.coeff 0) hb1
      simpa [pencil, coeff_block, total_eq_coeff_at_cap hp'.2 (by decide : 0 < 1),
        coeff_C_mul, coeff_X_pow, coeff_mul_X] using he
    · have he := congrArg (fun f : ℂ[X] ↦ f.coeff 1) hb1
      simpa [pencil, coeff_block, total_eq_coeff_at_cap hp'.2 (by decide : 0 < 2),
        coeff_C_mul, coeff_X_pow, coeff_mul_X] using he
    · have he := congrArg (fun f : ℂ[X] ↦ f.coeff 0) (hb 3 (by decide) (by decide))
      simpa [pencil, coeff_block, total_eq_coeff_at_cap hp'.2 (by decide : 0 < 3),
        coeff_C_mul, coeff_X_pow, coeff_mul_X] using he
    · have he := congrArg (fun f : ℂ[X] ↦ f.coeff 2) hb1
      simpa [pencil, coeff_block, total_eq_coeff_at_cap hp'.2 (by decide : 0 < 4),
        coeff_C_mul, coeff_X_pow, coeff_mul_X] using he
    · have he := congrArg (fun f : ℂ[X] ↦ f.coeff 0) (hb 5 (by decide) (by decide))
      simpa [pencil, coeff_block, total_eq_coeff_at_cap hp'.2 (by decide : 0 < 5),
        coeff_C_mul, coeff_X_pow, coeff_mul_X] using he
    · have he := congrArg (fun f : ℂ[X] ↦ f.coeff 1) (hb 3 (by decide) (by decide))
      simpa [pencil, coeff_block, total_eq_coeff_at_cap hp'.2 (by decide : 0 < 6),
        coeff_C_mul, coeff_X_pow, coeff_mul_X] using he
    · have he := congrArg (fun f : ℂ[X] ↦ f.coeff 0) (hb 7 (by decide) (by decide))
      simpa [pencil, coeff_block, total_eq_coeff_at_cap hp'.2 (by decide : 0 < 7),
        coeff_C_mul, coeff_X_pow, coeff_mul_X] using he
    · simp [pencil, coeff_C_mul, coeff_X_pow, coeff_mul_X]
  · rw [coeff_eq_zero_of_natDegree_lt (hp'.2.trans_lt (Nat.lt_of_not_ge hn))]
    have hdeg : (C (p.coeff 8) * pencil s).natDegree ≤ 8 := by
      apply (natDegree_C_mul_le _ _).trans
      exact natDegree_sub_le _ _ |>.trans
        (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    exact (coeff_eq_zero_of_natDegree_lt
      ((natDegree_map_le.trans hdeg).trans_lt (Nat.lt_of_not_ge hn))).symm

/-- At this cap each nonzero coefficient is its own chain total. -/
theorem totals_at_cap_iff {p q : E[X]} (hp : Valid 8 p) (hq : Valid 8 q) :
    totals 512 (mapped p) = totals 512 (mapped q) ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext n
  by_cases hn : n ≤ 8
  · by_cases hn0 : n = 0
    · simp [hn0, hp.1, hq.1]
    · have hm : 0 < n := Nat.pos_of_ne_zero hn0
      have hd : ¬ 512 ∣ n := Nat.not_dvd_of_pos_of_lt hm (hn.trans_lt (by decide))
      have he := congrFun h ⟨n, hm, hd⟩
      change total 512 (mapped p) n = total 512 (mapped q) n at he
      rw [total_eq_coeff_at_cap (valid_mapped hp).2 hm,
        total_eq_coeff_at_cap (valid_mapped hq).2 hm] at he
      simpa [mapped] using he
  · rw [coeff_eq_zero_of_natDegree_lt (hp.2.trans_lt (Nat.lt_of_not_ge hn)),
      coeff_eq_zero_of_natDegree_lt (hq.2.trans_lt (Nat.lt_of_not_ge hn))]

/-- The degree cap for every member of either obstruction family. -/
theorem valid_pencil (c : E) (s : ℕ) : Valid 8 (C c * pencil s) := by
  refine ⟨by simp [pencil], (natDegree_C_mul_le _ _).trans ?_⟩
  unfold pencil
  exact (natDegree_sub_le _ _).trans (max_le (by simp)
    ((natDegree_C_mul_le _ _).trans (by simp)))

private theorem root_cube_eq_iff (s t : ℕ) :
    root 2 9 s ^ 3 = root 2 9 t ^ 3 ↔ s % 3 = t % 3 := by
  rw [← phase_power s, ← phase_power t, ← pow_mul, ← pow_mul, phase_power, phase_power,
    ← root_mod (by decide) (by decide) (s * 3), ← root_mod (by decide) (by decide) (t * 3)]
  constructor
  · intro h
    have he := root_injOn (by decide : 2 ≤ 2) (by decide : 0 < 9)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h
    omega
  · intro h
    congr 1
    omega

/-- Expand a degree-eight sample in the eight Dirichlet frequencies. -/
theorem sample_at_cap {p : ℂ[X]} (hp : Valid 8 p) (t : ℕ) :
    sample 512 p t = (∑ n ∈ Finset.range 9, p.coeff n * node 512 n ^ t) / Real.log 512 := by
  rw [sample_eq_sum hp.2, Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [residue, dirichlet_X_pow, mul_div_assoc]
  have h := term_mode_add 512 n 0 t
  have hz : term n (mode 512 0) = 1 := by simp [mode, term]
  rw [hz, zero_add, one_mul] at h
  rw [h]
  norm_num

private theorem pencil_sample_zero {c : E} (hc : c ≠ 0) (s t : ℕ) :
    sample 512 (mapped (C c * pencil s)) t = 0 ↔ t % 3 = s % 3 := by
  rw [sample_at_cap (valid_mapped (valid_pencil c s)), div_eq_zero_iff,
    or_iff_left (by exact log_ne_zero (show 2 ≤ 512 by decide))]
  simp only [mapped, pencil, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_C,
    map_X, coeff_C_mul, coeff_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single 8, Finset.sum_eq_single 1]
  · have hnode : node 512 2 ^ t = root 2 9 t := phase_power t
    have hnode8 : node 512 8 ^ t = root 2 9 t ^ 3 := by
      have h := term_pow 2 3 (mode 512 1)
      change node 512 8 = node 512 2 ^ 3 at h
      rw [h, ← pow_mul, Nat.mul_comm, pow_mul, hnode]
    have hnode1 : node 512 1 = 1 := by simp [node, term]
    rw [coeff_X_pow_self, coeff_X_one, hnode8, hnode1, one_pow]
    simp only [mul_one, ← mul_sub, mul_eq_zero, sub_eq_zero]
    have hc' : algebraMap E ℂ c ≠ 0 := (map_ne_zero_iff _ (algebraMap E ℂ).injective).mpr hc
    rw [or_iff_right hc']
    change root 2 9 t ^ 3 = (z ^ 3) ^ s ↔ _
    rw [← phase_cubed, root_cube_eq_iff]
  · intro n _ hn
    simp [coeff_X, hn.symm]
  · intro h
    exact (h (by decide)).elim
  · intro n _ hn
    rw [coeff_X_pow, ite_eq_right hn, mul_zero, zero_mul]
  · intro h
    exact (h (by decide)).elim

private theorem difference_count (p q : E[X]) (s : ℕ) (hs : s ∈ starts) {c : E} (hc : c ≠ 0)
    (he : p - q = C c * pencil s) :
    sampleDistance p q = 12 := by
  classical
  have hcard : ∀ s ∈ starts, (times.filter fun t ↦ t % 3 ≠ s % 3).card = 12 := by decide
  rw [sampleDistance, ← hcard s hs]
  congr 1
  ext t
  rw [Finset.mem_filter, Finset.mem_filter]
  apply and_congr_right
  intro _
  have hzero : sample 512 (mapped (p - q)) t = 0 ↔ t % 3 = s % 3 :=
    he ▸ pencil_sample_zero hc s t
  exact (difference_eq_zero_iff p q t).not.symm.trans hzero.not

/-- One agreeing whole row forces the degree-eight pencil. A nonzero difference then
agrees on exactly the twelve readings in the start's stride-three class. -/
theorem whole_row_dichotomy {p q : E[X]} {s : ℕ}
    (hp : Valid 8 p) (hq : Valid 8 q) (hs : s ∈ starts)
    (he : ∀ j : Fin 4, sample 512 (mapped p) (s + 9 * (j : ℕ)) =
      sample 512 (mapped q) (s + 9 * (j : ℕ))) :
    ∃ c : E, p - q = C c * pencil s ∧ sampleDistance p q = if c = 0 then 0 else 12 := by
  have hn : p - q = C ((p - q).coeff 8) * pencil s :=
    whole_row_kernel (valid_sub hp hq) hs fun j ↦ (difference_eq_zero_iff _ _ _).mpr (he j)
  refine ⟨(p - q).coeff 8, hn, ?_⟩
  split
  · rename_i hc
    rw [hc, map_zero, zero_mul] at hn
    have heq : p = q := sub_eq_zero.mp hn
    simp [heq, sampleDistance]
  · rename_i hc
    exact difference_count p q s hs hc hn

/-- Every nonzero pencil member disagrees with zero on exactly twelve readings. -/
theorem pencil_distance {s : ℕ} (hs : s ∈ starts) {c : E} (hc : c ≠ 0) :
    sampleDistance (C c * pencil s) 0 = 12 :=
  difference_count _ _ s hs hc (sub_zero _)

/-- A nonzero pencil member vanishes at precisely the modes in the chosen class. -/
theorem pencil_zero_iff {s t : ℕ} {c : E} (hc : c ≠ 0) :
    sample 512 (mapped (C c * pencil s)) t = 0 ↔ t % 3 = s % 3 :=
  pencil_sample_zero hc s t

end TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512

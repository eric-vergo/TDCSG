/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ExceptionalReadingExample

/-!
# Arbitrarily many crossings of principal rows

Multiply the level of the currently leading row by sufficiently large prime factors.
At any finite list of old weights the strict signs persist. At a fresh weight near one
the new density reverses the last comparison.
-/

@[expose] public section

noncomputable section

namespace TDCSG.Continuation.ExceptionalReading

open Filter Topology

variable {a : ℝ} {n m k B u v : ℕ}

/-- Obtain a level by introducing only factors coprime to all positive indices through `B`. -/
def Refines (B u n : ℕ) : Prop :=
  ∃ d : ℕ, n = u * d ∧ 0 < d ∧ ∀ i, 0 < i → i ≤ B → Nat.Coprime i d

theorem Refines.refl (B u : ℕ) : Refines B u u :=
  ⟨1, (mul_one u).symm, by decide, fun i _ _ ↦ Nat.coprime_one_right i⟩

theorem Refines.trans (hu : Refines B u n) (hn : Refines B n m) : Refines B u m := by
  obtain ⟨d, rfl, hd, h⟩ := hu
  obtain ⟨e, rfl, he, h'⟩ := hn
  exact ⟨d * e, mul_assoc _ _ _, Nat.mul_pos hd he,
    fun i hi hi' ↦ (h i hi hi').mul_right (h' i hi hi')⟩

theorem Refines.dvd (h : Refines B u n) : u ∣ n := by
  obtain ⟨d, he, _⟩ := h
  exact ⟨d, he⟩

/-- The entire prefix of both divisibility and coprimality tests survives. -/
theorem Refines.tests (h : Refines B u n) {i : ℕ} (hi : 0 < i) (hi' : i ≤ B) :
    (i ∣ n ↔ i ∣ u) ∧ (i.Coprime n ↔ i.Coprime u) := by
  obtain ⟨d, rfl, _, hd⟩ := h
  exact ⟨⟨(hd i hi hi').dvd_of_dvd_mul_right, fun hu ↦ dvd_mul_of_dvd_left hu d⟩,
    Nat.coprime_mul_iff_right.trans (and_iff_left (hd i hi hi'))⟩

/-- Thin the leading row at the first sample while preserving every old sign change. -/
private theorem extend_signs (B : ℕ) (hn : 0 < n) (hm : 0 < m)
    {x : Fin (k + 1) → ℝ} (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1)
    (h₀ : principal m (x 0) < principal n (x 0))
    (hs : ∀ i : Fin k, (principal n (x i.castSucc) - principal m (x i.castSucc)) *
      (principal n (x i.succ) - principal m (x i.succ)) < 0) :
    ∃ l : ℕ, 0 < l ∧ Refines B n l ∧ density l < density m ∧
      principal m (x 0) < principal l (x 0) ∧
      ∀ i : Fin k, (principal m (x i.castSucc) - principal l (x i.castSucc)) *
        (principal m (x i.succ) - principal l (x i.succ)) < 0 := by
  choose d hd hc he using fun R ↦ thin_units hn R (density_pos hm)
  have ht (i : Fin (k + 1)) := tendsto_multiples hn hd hc (hx i)
  have ht' (i : Fin (k + 1)) := (ht i).const_sub (principal m (x i))
  have hkeep : ∀ᶠ R in atTop, ∀ i : Fin k,
      (principal m (x i.castSucc) - principal (n * d R) (x i.castSucc)) *
      (principal m (x i.succ) - principal (n * d R) (x i.succ)) < 0 := by
    refine eventually_all.mpr fun i ↦ ((ht' i.castSucc).mul (ht' i.succ)).eventually
      (gt_mem_nhds ?_)
    nlinarith only [hs i]
  obtain ⟨R, hB, hR, hR'⟩ := ((eventually_ge_atTop B).and
    (((ht 0).eventually (lt_mem_nhds h₀)).and hkeep)).exists
  exact ⟨_, Nat.mul_pos hn (hd R), ⟨d R, rfl, hd R,
    fun i hi hi' ↦ hc R i hi (hi'.trans hB)⟩, he R, hR, hR'⟩

/-- Two principal rows can alternate strictly at any prescribed number of successive
samples chosen arbitrarily close to the right endpoint. The samples run from right to left. -/
theorem alternating_prescribed (hu : 0 < u) (hv : 0 < v) (B k : ℕ) (ha : 0 ≤ a) (ha' : a < 1) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ Refines B u n ∧ Refines B v m ∧
      ∃ x : Fin (k + 1) → ℝ, StrictAnti x ∧
      (∀ i, x i ∈ Set.Ioo a 1) ∧ principal m (x 0) < principal n (x 0) ∧
      ∀ i : Fin k, (principal n (x i.castSucc) - principal m (x i.castSucc)) *
        (principal n (x i.succ) - principal m (x i.succ)) < 0 := by
  induction k generalizing u v with
  | zero =>
    obtain ⟨d, hd, hc, he⟩ := thin_units hv B (density_pos hu)
    have ht := eventually_lt_of_density_lt (Nat.mul_pos hv hd) hu he
    obtain ⟨r, hr, hr'⟩ := (ht.and (Ioo_mem_nhdsLT ha')).exists
    exact ⟨u, v * d, hu, Nat.mul_pos hv hd, Refines.refl B u, ⟨d, rfl, hd, hc⟩, fun _ ↦ r,
      Fin.strictAnti_iff_succ_lt.mpr (fun i ↦ i.elim0), fun _ ↦ hr', hr, fun i ↦ i.elim0⟩
  | succ k ih =>
    obtain ⟨n, m, hn, hm, hvn, hum, x, hanti, hx, h₀, hs⟩ := ih hv hu
    obtain ⟨l, hl, hnl, he, hp, hs'⟩ := extend_signs B hn hm (x := x)
      (fun i ↦ ⟨ha.trans_lt (hx i).1, (hx i).2⟩) h₀ hs
    obtain ⟨r, hr, hr'⟩ := ((eventually_lt_of_density_lt hl hm he).and
      (Ioo_mem_nhdsLT (hx 0).2)).exists
    let y : Fin (k + 1 + 1) → ℝ := Fin.cons r x
    have hy : y 0 = r := Fin.cons_zero ..
    have hy' (i : Fin (k + 1)) : y i.succ = x i := Fin.cons_succ ..
    refine ⟨m, l, hm, hl, hum, hvn.trans hnl, y, Fin.strictAnti_iff_succ_lt.mpr ?_, ?_,
      by rw [hy]; exact hr, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rw [Fin.castSucc_zero, hy, hy']; exact hr'.1
      | succ i =>
        rw [Fin.castSucc_succ, hy', hy']
        exact hanti Fin.castSucc_lt_succ
    · intro i
      cases i using Fin.cases with
      | zero => rw [hy]; exact ⟨(hx 0).1.trans hr'.1, hr'.2⟩
      | succ i => rw [hy']; exact hx i
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.castSucc_zero, hy, hy']
        exact mul_neg_of_pos_of_neg (sub_pos.mpr hr) (sub_neg.mpr hp)
      | succ i =>
        rw [Fin.castSucc_succ, hy', hy']
        exact hs' i

/-- Without prescribing the levels, the same strict sign alternation holds. -/
theorem alternating (k : ℕ) (ha : 0 ≤ a) (ha' : a < 1) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ ∃ x : Fin (k + 1) → ℝ, StrictAnti x ∧
      (∀ i, x i ∈ Set.Ioo a 1) ∧ principal m (x 0) < principal n (x 0) ∧
      ∀ i : Fin k, (principal n (x i.castSucc) - principal m (x i.castSucc)) *
        (principal n (x i.succ) - principal m (x i.succ)) < 0 := by
  obtain ⟨n, m, hn, hm, _, _, hx⟩ := alternating_prescribed (u := 1) (v := 1)
    (by decide) (by decide) 0 k ha ha'
  exact ⟨n, m, hn, hm, hx⟩

/-- Any number of distinct algebraic irrational samples can simultaneously fail to
distinguish two inequivalent principal rows, even in a prescribed interval `(a, 1)`. -/
theorem unbounded_prescribed (hu : 0 < u) (hv : 0 < v) (B k : ℕ) (ha : 0 ≤ a) (ha' : a < 1) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ Refines B u n ∧ Refines B v m ∧
      Inequivalent (1 : DirichletCharacter ℂ n) (1 : DirichletCharacter ℂ m) ∧
      ∃ z : Fin k → ℝ, StrictAnti z ∧ ∀ i, z i ∈ Set.Ioo a 1 ∧
        principal n (z i) = principal m (z i) ∧ IsAlgebraic ℚ (z i) ∧ Irrational (z i) := by
  obtain ⟨n, m, hn, hm, hun, hvm, x, hanti, hx, h₀, hs⟩ :=
    alternating_prescribed hu hv B k ha ha'
  have hi := inequivalent_of_ne (χ := (1 : DirichletCharacter ℂ n))
    (ψ := (1 : DirichletCharacter ℂ m)) (r := x 0) h₀.ne'
  have hc (i : Fin k) := crossing hn hm (ha.trans_lt (hx i.succ).1) (hx i.castSucc).2
    (hanti Fin.castSucc_lt_succ) (by rw [mul_comm]; exact hs i)
  choose z hz he using hc
  refine ⟨n, m, hn, hm, hun, hvm, hi, z, ?_, ?_⟩
  · intro i j hij
    have hle : i.succ ≤ j.castSucc := hij
    exact (hz j).2.trans_le ((hanti.antitone hle).trans (hz i).1.le)
  intro i
  have hl := (hx i.succ).1.trans (hz i).1
  have hu := (hz i).2.trans (hx i.castSucc).2
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero m := ⟨hm.ne'⟩
  exact ⟨⟨hl, hu⟩, he i, algebraic_irrational hi ⟨⟨ha.trans_lt hl, hu⟩, he i⟩⟩

/-- The number of ties has no bound independent of the two levels. -/
theorem unbounded_ties (k : ℕ) (ha : 0 ≤ a) (ha' : a < 1) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧
      Inequivalent (1 : DirichletCharacter ℂ n) (1 : DirichletCharacter ℂ m) ∧
      ∃ z : Fin k → ℝ, StrictAnti z ∧ ∀ i, z i ∈ Set.Ioo a 1 ∧
        principal n (z i) = principal m (z i) ∧ IsAlgebraic ℚ (z i) ∧ Irrational (z i) := by
  obtain ⟨n, m, hn, hm, _, _, hi, hz⟩ := unbounded_prescribed (u := 1) (v := 1)
    (by decide) (by decide) 0 k ha ha'
  exact ⟨n, m, hn, hm, hi, hz⟩

end TDCSG.Continuation.ExceptionalReading

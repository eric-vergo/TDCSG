/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.MahlerField

/-!
# Exact row distance for finite Mahler records

Each coordinate contains the prescribed initial block on one arithmetic progression.
The messages are vectors of positive chain totals.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance

/-- A progression is specified by its starting index and stride. -/
abbrev Row := ℕ × ℕ

/-- Each row contains precisely the samples specified by `Phase.Tests`. -/
def Record (a h D : ℕ) := (s : Row) → Fin (phasePeriod h s.2 * (D - D / a)) → ℂ

/-- The finite sample tuple for each progression. A menu specifies which tuples are read. -/
def record (a h D : ℕ) (p : ℂ[X]) : Record a h D :=
  fun s j ↦ sample (a ^ h) p (s.1 + ↑(s.2 * (j : ℕ)))

/-- Totals at the positive heads of base-`b` chains. -/
def totals (b : ℕ) (p : ℂ[X]) : {m : ℕ // 0 < m ∧ ¬ b ∣ m} → ℂ :=
  fun m ↦ total b p m

/-- Hamming distance on the observed menu, in whole rows. -/
def rowDistance {a h D : ℕ} (M : Finset Row) (x y : Record a h D) : ℕ := by
  classical
  exact (M.filter fun s ↦ x s ≠ y s).card

/-- The relative phase count permits a nonzero invisible vector of chain totals. -/
def Blind (K : Type*) [Field K] [Algebra K ℂ] (a h D : ℕ) (T : Finset Row) : Prop :=
  (orbitSet K a h T).card < h ∧ a ^ (orbitSet K a h T).card ≤ D

/-- The largest number of rows that can agree between records with distinct totals. -/
def maxAgreement (K : Type*) [Field K] [Algebra K ℂ] (a h D : ℕ) (M : Finset Row) : ℕ := by
  classical
  exact (M.powerset.filter (Blind K a h D)).sup Finset.card

/-- The size of the menu minus the largest number of potentially agreeing rows. -/
def distance (K : Type*) [Field K] [Algebra K ℂ] (a h D : ℕ) (M : Finset Row) : ℕ :=
  M.card - maxAgreement K a h D M

variable {K : Type*} [Field K] [Algebra K ℂ] {a h D e f : ℕ} {M T : Finset Row}

/-- Input polynomials have zero constant term and the specified degree cap. -/
def Valid (D : ℕ) (p : K[X]) : Prop := p.coeff 0 = 0 ∧ p.natDegree ≤ D

/-- The complex image of an input polynomial. -/
abbrev mapped (p : K[X]) := p.map (algebraMap K ℂ)

theorem blind_empty (hh : 0 < h) (hD : 1 ≤ D) : Blind K a h D ∅ := by
  simpa [Blind, orbitSet, factors, indices] using And.intro hh hD

theorem le_maxAgreement (hTM : T ⊆ M) (hT : Blind K a h D T) :
    T.card ≤ maxAgreement K a h D M := by
  classical
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTM, hT⟩)

theorem maxAgreement_le {n : ℕ} (hn : ∀ T ⊆ M, Blind K a h D T → T.card ≤ n) :
    maxAgreement K a h D M ≤ n := by
  classical
  apply Finset.sup_le_iff.mpr
  intro T hT
  exact hn T (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) (Finset.mem_filter.mp hT).2

private theorem exists_maxAgreement (hh : 0 < h) (hD : 1 ≤ D) :
    ∃ T ⊆ M, Blind K a h D T ∧ T.card = maxAgreement K a h D M := by
  classical
  let S := M.powerset.filter (Blind K a h D)
  have hS : S.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), blind_empty hh hD⟩⟩
  obtain ⟨T, hT, hmax⟩ := S.exists_mem_eq_sup hS Finset.card
  exact ⟨T, Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1, (Finset.mem_filter.mp hT).2,
    hmax.symm⟩

private theorem recover_of_agreement (ha : 2 ≤ a) (hh : 0 < h)
    (hd : ∀ s ∈ T, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2))
    (hT : ¬ Blind K a h D T) {p q : K[X]} (hp : Valid D p) (hq : Valid D q)
    (he : ∀ s ∈ T, record a h D (mapped p) s = record a h D (mapped q) s) :
    totals (a ^ h) (mapped p) = totals (a ^ h) (mapped q) := by
  have hc : h ≤ (orbitSet K a h T).card ∨ D < a ^ (orbitSet K a h T).card := by
    simpa only [Blind, not_and_or, not_lt, not_le] using hT
  funext m
  apply Relative.total_eq_of_samples ha hh hd hc hp.1 hq.1 hp.2 hq.2 _ m.2.1 m.2.2
  exact fun s hs j hj ↦ congrFun (he s hs) ⟨j, hj⟩

/-- The codeword depends only on the vector of positive chain totals. -/
theorem record_eq_of_totals_eq (ha : 2 ≤ a) (hh : 0 < h)
    {p q : K[X]} (hp : Valid D p) (hq : Valid D q)
    (he : totals (a ^ h) (mapped p) = totals (a ^ h) (mapped q)) :
    record a h D (mapped p) = record a h D (mapped q) := by
  have hb (m : ℕ) (hm : m ∈ classHeads a D) :
      block a h (mapped p) m = block a h (mapped q) m := by
    have hm0 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1
    ext i
    rw [coeff_block, coeff_block]
    split_ifs with hi
    · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_lt hi
      have hn : ¬ a ^ h ∣ m * a ^ i := by
        intro hd
        rw [hl, add_assoc, add_comm, pow_add,
          mul_dvd_mul_iff_right (by positivity : a ^ i ≠ 0)] at hd
        exact (Finset.mem_filter.mp hm).2 (dvd_trans (dvd_pow_self a (by omega)) hd)
      exact congrFun he ⟨m * a ^ i, by positivity, hn⟩
    · rfl
  funext s j
  have hdeg := natDegree_map_eq_of_injective (algebraMap K ℂ).injective
  simp only [record]
  rw [sample_grouped ha hh (by simp [hp.1]) ((hdeg p).trans_le hp.2),
    sample_grouped ha hh (by simp [hq.1]) ((hdeg q).trans_le hq.2)]
  congr 1
  exact Finset.sum_congr rfl fun m hm ↦ by rw [hb m hm]

private theorem record_zero (a h D : ℕ) (s : Row) (j : Fin (phasePeriod h s.2 * (D - D / a))) :
    record a h D 0 s j = 0 := by
  simp [record, sample]

/-- An invisible input with algebraic integer coefficients agrees with zero on these rows. -/
theorem exists_agreement_of_blind (ha : 2 ≤ a) (hh : 0 < h) (hT : Blind K a h D T) :
    ∃ p : K[X], Valid D p ∧ (∀ n, IsIntegral ℤ (p.coeff n)) ∧
      totals (a ^ h) (mapped p) ≠ totals (a ^ h) 0 ∧
      ∀ s ∈ T, record a h D (mapped p) s = record a h D 0 s := by
  obtain ⟨hi, hp, he, ht, _, hz⟩ := Relative.blind ha hh hT.1
  refine ⟨obstruction K a h T, ⟨hp, he.trans_le hT.2⟩, hi, ?_, ?_⟩
  · intro heq
    let m : {m : ℕ // 0 < m ∧ ¬ a ^ h ∣ m} :=
      ⟨a ^ (orbitSet K a h T).card, by positivity, Nat.not_dvd_of_pos_of_lt
        (by positivity) (Nat.pow_lt_pow_right ha hT.1)⟩
    have heval := congrFun heq m
    change total (a ^ h) (mapped (obstruction K a h T)) m.1 = total (a ^ h) 0 m.1 at heval
    rw [show m.1 = a ^ (orbitSet K a h T).card from rfl, ht] at heval
    simp [total] at heval
  · intro s hs
    funext j
    rw [record_zero, record]
    simpa using hz s hs (j : ℕ)

private def agreement (M : Finset Row) (x y : Record a h D) : Finset Row := by
  classical
  exact M.filter fun s ↦ x s = y s

private theorem rowDistance_eq_sub (M : Finset Row) (x y : Record a h D) :
    rowDistance M x y = M.card - (agreement M x y).card := by
  classical
  rw [rowDistance, agreement,
    ← Finset.card_filter_add_card_filter_not (s := M) (p := fun s ↦ x s = y s)]
  exact (Nat.add_sub_cancel_left _ _).symm

theorem rowDistance_eq_zero_iff (x y : Record a h D) :
    rowDistance M x y = 0 ↔ ∀ s ∈ M, x s = y s := by
  classical
  simp [rowDistance, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- A specified surviving menu determines the totals exactly when it is outside the blind range. -/
theorem erasure_iff (ha : 2 ≤ a) (hh : 0 < h)
    (hd : ∀ s ∈ T, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2)) :
    ¬ Blind K a h D T ↔
      ∀ p q : K[X], Valid D p → Valid D q →
        rowDistance T (record a h D (mapped p)) (record a h D (mapped q)) = 0 →
        totals (a ^ h) (mapped p) = totals (a ^ h) (mapped q) := by
  refine ⟨fun hT _ _ hp hq he ↦
    recover_of_agreement ha hh hd hT hp hq ((rowDistance_eq_zero_iff _ _).mp he), ?_⟩
  intro hr hT
  obtain ⟨p, hp, _, hn, he⟩ := exists_agreement_of_blind ha hh hT
  apply hn
  simpa using hr p 0 hp (by simp [Valid]) ((rowDistance_eq_zero_iff _ _).mpr (by simpa using he))

/-- Distinct total vectors disagree in at least the asserted number of rows. -/
theorem distance_le (ha : 2 ≤ a) (hh : 0 < h)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2))
    {p q : K[X]} (hp : Valid D p) (hq : Valid D q)
    (hne : totals (a ^ h) (mapped p) ≠ totals (a ^ h) (mapped q)) :
    distance K a h D M ≤ rowDistance M (record a h D (mapped p)) (record a h D (mapped q)) := by
  classical
  let T := agreement M (record a h D (mapped p)) (record a h D (mapped q))
  have hTM : T ⊆ M := Finset.filter_subset _ _
  have hT : Blind K a h D T := by
    by_contra hn
    exact hne (recover_of_agreement ha hh (fun s hs ↦ hd s (hTM hs)) hn hp hq
      fun s hs ↦ (Finset.mem_filter.mp hs).2)
  rw [distance, rowDistance_eq_sub]
  exact Nat.sub_le_sub_left (le_maxAgreement hTM hT) _

/-- The minimum is attained by a polynomial with algebraic integer coefficients paired with zero. -/
theorem exists_at_distance (ha : 2 ≤ a) (hh : 0 < h) (hD : 1 ≤ D)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2)) :
    ∃ p : K[X], Valid D p ∧ (∀ n, IsIntegral ℤ (p.coeff n)) ∧
      totals (a ^ h) (mapped p) ≠ totals (a ^ h) 0 ∧
      rowDistance M (record a h D (mapped p)) (record a h D 0) = distance K a h D M := by
  classical
  obtain ⟨T, hTM, hT, hc⟩ := exists_maxAgreement (K := K) (a := a) (M := M) hh hD
  obtain ⟨p, hp, hi, hn, he⟩ := exists_agreement_of_blind ha hh hT
  refine ⟨p, hp, hi, hn, le_antisymm ?_ ?_⟩
  · rw [distance, rowDistance_eq_sub, ← hc]
    exact Nat.sub_le_sub_left (Finset.card_le_card fun s hs ↦ Finset.mem_filter.mpr
      ⟨hTM hs, he s hs⟩) _
  · simpa using distance_le ha hh hd hp (q := 0) (by simp [Valid]) (by simpa using hn)

/-- Every pattern of at most `e` known erasures is recoverable exactly below the distance. -/
theorem erasure_budget_iff (hh : 0 < h) (hD : 1 ≤ D) :
    e < distance K a h D M ↔ ∀ T ⊆ M, (M \ T).card ≤ e → ¬ Blind K a h D T := by
  constructor
  · intro he T hTM hc hT
    have hmax := le_maxAgreement hTM hT
    rw [Finset.card_sdiff_of_subset hTM] at hc
    unfold distance at he
    omega
  · intro he
    by_contra! hdist
    obtain ⟨T, hTM, hT, hc⟩ := exists_maxAgreement (K := K) (a := a) (M := M) hh hD
    exact he T hTM (by rwa [Finset.card_sdiff_of_subset hTM, hc, ← distance]) hT

theorem rowDistance_comm (M : Finset Row) (x y : Record a h D) :
    rowDistance M x y = rowDistance M y x := by
  classical
  unfold rowDistance
  congr 1
  exact Finset.filter_congr fun _ _ ↦ ne_comm

theorem rowDistance_triangle (M : Finset Row) (x y z : Record a h D) :
    rowDistance M x z ≤ rowDistance M x y + rowDistance M y z := by
  classical
  apply le_trans (Finset.card_le_card (t := (M.filter fun s ↦ x s ≠ y s) ∪
    (M.filter fun s ↦ y s ≠ z s)) _) (Finset.card_union_le _ _)
  intro s hs
  obtain ⟨hs, hn⟩ := Finset.mem_filter.mp hs
  by_cases he : x s = y s
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, he ▸ hn⟩)
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, he⟩)

/-- Two row error balls meet precisely when their budgets can cover all differing rows. -/
theorem exists_received_iff (x y : Record a h D) :
    (∃ z, rowDistance M x z ≤ e ∧ rowDistance M y z ≤ f) ↔ rowDistance M x y ≤ e + f := by
  classical
  constructor
  · rintro ⟨z, hx, hy⟩
    have hxy := rowDistance_triangle M x z y
    rw [rowDistance_comm M z y] at hxy
    omega
  · intro he
    let U := M.filter fun s ↦ x s ≠ y s
    obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq (min_le_right e U.card)
    have hSM : S ⊆ M := hS.trans (Finset.filter_subset _ _)
    let z : Record a h D := fun s ↦ if s ∈ S then y s else x s
    have hx : (M.filter fun s ↦ x s ≠ z s) = S := by
      ext s
      by_cases hs : s ∈ S
      · exact iff_of_true (Finset.mem_filter.mpr ⟨hSM hs, by
          simpa [z, hs] using (Finset.mem_filter.mp (hS hs)).2⟩) hs
      · simp [z, hs]
    have hy : (M.filter fun s ↦ y s ≠ z s) = U \ S := by
      ext s
      by_cases hs : s ∈ S <;> simp [U, z, hs, ne_comm]
    refine ⟨z, ?_, ?_⟩
    · rw [rowDistance, hx, hc]
      exact min_le_left _ _
    · rw [rowDistance, hy, Finset.card_sdiff_of_subset hS, hc]
      change U.card ≤ e + f at he
      omega

/-- At overlapping error budgets, an integral input and the zero input can yield
the same received record despite having different positive chain totals. -/
theorem exists_ambiguous_of_distance_le (ha : 2 ≤ a) (hh : 0 < h) (hD : 1 ≤ D)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2))
    (he : distance K a h D M ≤ e + f) :
    ∃ (p : K[X]) (y : Record a h D), Valid D p ∧ (∀ n, IsIntegral ℤ (p.coeff n)) ∧
      totals (a ^ h) (mapped p) ≠ totals (a ^ h) 0 ∧
      rowDistance M (record a h D (mapped p)) y ≤ e ∧ rowDistance M (record a h D 0) y ≤ f := by
  obtain ⟨p, hp, hi, hn, hr⟩ := exists_at_distance (K := K) ha hh hD hd
  obtain ⟨y, hpy, hqy⟩ := (exists_received_iff _ _).mpr (hr ▸ he)
  exact ⟨p, y, hp, hi, hn, hpy, hqy⟩

/-- Exact universal correction threshold for arbitrary replacement of whole rows. -/
theorem corruption_iff (ha : 2 ≤ a) (hh : 0 < h) (hD : 1 ≤ D)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2)) :
    2 * e < distance K a h D M ↔ ∀ (p q : K[X]) (y : Record a h D),
      Valid D p → Valid D q →
      rowDistance M (record a h D (mapped p)) y ≤ e →
      rowDistance M (record a h D (mapped q)) y ≤ e →
      totals (a ^ h) (mapped p) = totals (a ^ h) (mapped q) := by
  constructor
  · intro hdist p q y hp hq hpy hqy
    by_contra hn
    have hl := distance_le ha hh hd hp hq hn
    have hu := (exists_received_iff _ _).mp ⟨y, hpy, hqy⟩
    omega
  · intro hcorrect
    by_contra! hdist
    obtain ⟨p, y, hp, _, hn, hpy, hqy⟩ := exists_ambiguous_of_distance_le (K := K)
      ha hh hD hd (show distance K a h D M ≤ e + e by omega)
    exact hn (by
      simpa using hcorrect p 0 y hp (by simp [Valid]) hpy (by simpa using hqy))

end TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance

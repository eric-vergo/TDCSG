/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareCensusPhase

/-!
# Counting ordered strings by residue and support

Split on the sites in any order. Choosing positions for the next site
costs a binomial factor. Only its residue and whether it occurs matter
for the remaining subproblem.
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift Finset

namespace TDCSG.Physics.ActionReadout.Square.Census

/-- Number of placements of the named residues in k slots using at least d names. -/
def place (k d : ℕ) : List ℕ → ℕ
  | [] => if k = 0 ∧ d = 0 then 1 else 0
  | a :: l => ((List.range (k + 1)).map fun j ↦
      if j % 4 = a then k.choose j * place (k - j) (d - if j = 0 then 0 else 1) l
      else 0).sum

/-- Sum the four possible shifts, each applied to all six sites. -/
def rank (k d : ℕ) (r : List ℕ) : ℕ :=
  ((List.range 4).map fun a ↦ place k d (r.map fun j ↦ (j + a) % 4)).sum

private def test (S : Finset Site) (r : Counts) (d : ℕ) (p : Counts) : ℕ :=
  if (∀ i ∈ S, p i % 4 = r i) ∧ d ≤ #{i ∈ S | p i ≠ 0} then 1 else 0

private theorem test_cons (S : Finset Site) (r : Counts) (d j : ℕ)
    {a : Site} (ha : a ∉ S) (p : Counts) (hp : p a = 0) :
    test (cons a S ha) r d (p + fun i ↦ if i = a then j else 0) =
      if j % 4 = r a then test S r (d - if j = 0 then 0 else 1) p else 0 := by
  let q := p + fun i ↦ if i = a then j else 0
  have hq (i : Site) (hi : i ∈ S) : q i = p i := by
    simp [q, ne_of_mem_of_not_mem hi ha]
  have hqa : q a = j := by simp [q, hp]
  have hf : S.filter (fun i ↦ q i ≠ 0) = S.filter (fun i ↦ p i ≠ 0) :=
    filter_congr fun i hi ↦ by rw [hq i hi]
  have hr : (∀ i ∈ S, q i % 4 = r i) ↔ (∀ i ∈ S, p i % 4 = r i) :=
    forall_congr' fun i ↦ forall_congr' fun hi ↦ by rw [hq i hi]
  change test (cons a S ha) r d q = _
  simp only [test, cons_eq_insert, forall_mem_insert, hqa, hr, filter_insert, hf]
  have ha' : a ∉ S.filter (fun i ↦ p i ≠ 0) := by simp [ha]
  by_cases hj : j = 0 <;> by_cases he : j % 4 = r a <;>
    simp only [he, ite_false, ite_true, true_and, false_and] <;> simp [hj, ha']

private theorem place_eq (r : Counts) (l : List Site) (hl : l.Nodup) (k d : ℕ) :
    place k d (l.map r) =
      ∑ p ∈ piAntidiag l.toFinset k, Nat.multinomial l.toFinset p * test l.toFinset r d p := by
  induction l generalizing k d with
  | nil => cases k <;> simp [place, test]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    have ha' : a ∉ l.toFinset := by simpa using ha
    rw [List.map_cons, place, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
      List.toFinset_cons, ← cons_eq_insert _ _ ha', piAntidiag_cons, sum_disjiUnion]
    simp only [Nat.antidiagonal_eq_map, sum_map, addRightEmbedding_apply]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [ih hl, mul_sum, ite_sum_zero]
    refine sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hs, hz⟩ := mem_piAntidiag.mp hp
    change l.toFinset.sum p = k - j at hs
    have hpa : p a = 0 := not_imp_comm.mp (hz _) ha'
    have he : Nat.multinomial (cons a l.toFinset ha') (p + fun i ↦ if i = a then j else 0) =
        k.choose j * Nat.multinomial l.toFinset p := by
      rw [Nat.multinomial_cons]
      have hg (i : Site) (hi : i ∈ l.toFinset) :
          (p + fun t ↦ if t = a then j else 0) i = p i := by
        simp [ne_of_mem_of_not_mem hi ha']
      rw [sum_congr rfl hg, Nat.multinomial_congr hg, Pi.add_apply, ite_eq_left rfl,
        hpa, zero_add, hs, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
    erw [he, test_cons _ _ _ j ha' _ hpa]
    split <;> simp [mul_assoc]

private theorem shifts (n m : Counts) (d : ℕ) :
    (∑ a : Fin 4, test univ (fun i ↦ (m i + a.val) % 4) d n) =
      (open scoped Classical in
        if phase n = phase m ∧ d ≤ #{i | n i ≠ 0} then 1 else 0) := by
  classical
  by_cases he : phase n = phase m
  · obtain ⟨a, ha⟩ := (phase_eq_iff n m).mp he
    rw [sum_eq_single a]
    · simp [test, he, show ∀ i, n i % 4 = (m i + a.val) % 4 from ha]
    · intro b _ hba
      have hb : ¬Shift n m b := fun h ↦ hba (shift_unique h ha)
      simp [test, show ¬∀ i, n i % 4 = (m i + b.val) % 4 from hb]
    · simp
  · have hn := mt (phase_eq_iff n m).mpr he
    push Not at hn
    rw [sum_eq_zero]
    · simp [he]
    · intro a _
      simp [test, show ¬∀ i, n i % 4 = (m i + a.val) % 4 from hn a]

open scoped Classical in
/-- Exact number of strings for a diagonal character with a lower bound
on the number of occupied sites, in any ordering of the sites. -/
theorem rank_eq (k d : ℕ) (m : Counts) (l : List Site)
    (hl : l.Nodup) (hu : l.toFinset = univ) :
    rank k d (l.map m) =
      #{y : Slots k | phase (occ y) = phase m ∧ d ≤ #{i | occ y i ≠ 0}} := by
  rw [rank, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    ← Fin.sum_univ_eq_sum_range, card_filter]
  have hp (a : Fin 4) :
      place k d ((l.map m).map (fun j ↦ (j + a.val) % 4)) =
        ∑ y : Slots k, test univ (fun i ↦ (m i + a.val) % 4) d (occ y) := by
    rw [List.map_map, place_eq _ _ hl, hu, sum_occ_eq]
    rfl
  simp_rw [hp]
  rw [sum_comm]
  exact sum_congr rfl fun y _ ↦ shifts _ _ _

variable {k : ℕ} {B : Erasure} {x : Slots k} {ψ : Frequency B} {m : Counts}

theorem mem_sector_iff (h : phase m = extended B x ψ) (y : Slots k) :
    y ∈ sector B x ψ ↔ phase (occ y) = phase m := by
  classical
  rw [h, sector, mem_filter, and_iff_right (mem_univ _)]
  exact ⟨fun hy ↦ AddChar.ext _ _ fun d ↦ (phase_occ y d).trans (hy d),
    fun he d ↦ (phase_occ y d).symm.trans (DFunLike.congr_fun he d)⟩

/-- All strings of an extension, including the nonfree ones. -/
theorem card_sector (h : phase m = extended B x ψ) (l : List Site) (hl : l.Nodup)
    (hu : l.toFinset = univ) : (sector B x ψ).card = rank k 0 (l.map m) := by
  classical
  rw [rank_eq _ _ _ _ hl hu]
  apply congrArg Finset.card
  ext y
  simp [mem_sector_iff h]

/-- Free strings in an extension, usable in the joint coding theorem. -/
theorem card_freeSector (h : phase m = extended B x ψ) (l : List Site) (hl : l.Nodup)
    (hu : l.toFinset = univ) : (freeSector B x ψ).card = rank k 3 (l.map m) := by
  classical
  rw [rank_eq _ _ _ _ hl hu]
  apply congrArg Finset.card
  ext y
  simp [freeSector, mem_sector_iff h, free_iff]

end TDCSG.Physics.ActionReadout.Square.Census

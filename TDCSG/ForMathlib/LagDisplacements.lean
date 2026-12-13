/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Finite
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Abel

/-!
# Lag displacements of an additive sequence

A finite set of successive displacements guarantees finiteness at every lag. A uniform
bound at a positive proportion of lags along arbitrarily long prefixes then gives a
uniform bound at every lag. The graph of a sequence with such a bound has finite
prefixes with difference sets of size at most a fixed multiple of their length.
-/

@[expose] public section

open scoped Finset Pointwise

namespace TDCSG

variable {G : Type*} [AddCommGroup G]

/-- All displacements between terms of a sequence separated by a given lag. -/
def lagDisplacements (a : ℕ → G) (j : ℕ) : Set G :=
  Set.range fun i ↦ a (i + j) - a i

/-- The number of displacements at a fixed lag has a finite bound independent of the lag. -/
def HasBoundedLagDisplacements (a : ℕ → G) : Prop :=
  ∃ C : ℕ, ∀ j, (lagDisplacements a j).Finite ∧ (lagDisplacements a j).ncard ≤ C

private theorem lagDisplacements_add_subset (a : ℕ → G) (j k : ℕ) :
    lagDisplacements a (j + k) ⊆ lagDisplacements a j + lagDisplacements a k := by
  rintro _ ⟨i, rfl⟩
  refine Set.mem_add.mpr ⟨_, Set.mem_range_self (i + k), _, Set.mem_range_self i, ?_⟩
  change a (i + k + j) - a (i + k) + (a (i + k) - a i) = a (i + (j + k)) - a i
  rw [Nat.add_left_comm i j k, ← Nat.add_assoc]
  abel_nf

private theorem lagDisplacements_sub_subset (a : ℕ → G) {j k : ℕ} (hkj : k ≤ j) :
    lagDisplacements a (j - k) ⊆ lagDisplacements a j - lagDisplacements a k := by
  rintro _ ⟨i, rfl⟩
  -- Both displacements end at the same term.
  refine Set.mem_sub.mpr ⟨_, Set.mem_range_self i, _, Set.mem_range_self (i + (j - k)), ?_⟩
  change a (i + j) - a i - (a (i + (j - k) + k) - a (i + (j - k))) = a (i + (j - k)) - a i
  rw [Nat.add_assoc, Nat.sub_add_cancel hkj]
  abel

/-- Finiteness of the successive displacements implies finiteness at every lag. -/
theorem finite_lagDisplacements {a : ℕ → G} (h : (lagDisplacements a 1).Finite) (j : ℕ) :
    (lagDisplacements a j).Finite := by
  induction j with
  | zero => simp [lagDisplacements]
  | succ j ih => exact (ih.add h).subset (lagDisplacements_add_subset a j 1)

private theorem exists_separated_lags {a : ℕ → G}
    (hfinite : ∀ j, (lagDisplacements a j).Finite)
    (hunbounded : ∀ M, ∃ j, M < (lagDisplacements a j).ncard) (B : ℕ) (r : ℕ) :
    ∃ S : Finset ℕ, #S = r ∧
      ∀ s ∈ S, ∀ u ∈ S, u < s → B < (lagDisplacements a (s - u)).ncard := by
  induction r with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ r ih =>
    obtain ⟨S, hcard, hsep⟩ := ih
    let m := S.sup id
    let M := (Finset.range (m + 1)).sup fun j ↦ (lagDisplacements a j).ncard
    have hle (j : ℕ) (hj : j ≤ m) : (lagDisplacements a j).ncard ≤ M :=
      Finset.le_sup (f := fun j ↦ (lagDisplacements a j).ncard)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    obtain ⟨s, hs⟩ := hunbounded (max M (B * M))
    have hms : m < s := lt_of_not_ge fun hsm ↦ ((le_max_left _ _).trans_lt hs).not_ge (hle s hsm)
    have hus (u : ℕ) (hu : u ∈ S) : u < s :=
      (show u ≤ m from Finset.le_sup (f := id) hu).trans_lt hms
    have hssep (u : ℕ) (hu : u ∈ S) : B < (lagDisplacements a (s - u)).ncard := by
      have hsu := (hus u hu).le
      apply lt_of_not_ge
      intro hbound
      have hsum : (lagDisplacements a s).ncard ≤
          (lagDisplacements a (s - u)).ncard * (lagDisplacements a u).ncard := calc
        (lagDisplacements a s).ncard = (lagDisplacements a ((s - u) + u)).ncard := by
          rw [Nat.sub_add_cancel hsu]
        _ ≤ (lagDisplacements a (s - u) + lagDisplacements a u).ncard :=
          Set.ncard_le_ncard (lagDisplacements_add_subset a (s - u) u)
            ((hfinite _).add (hfinite _))
        _ ≤ _ := Set.ncard_image2_le (hfinite _) (hfinite _)
      exact ((le_max_right _ _).trans_lt hs).not_ge
        (hsum.trans (Nat.mul_le_mul hbound (hle u (Finset.le_sup (f := id) hu))))
    have hns : s ∉ S := fun hsS ↦ (hus s hsS).false
    refine ⟨insert s S, by rw [Finset.card_insert_of_notMem hns, hcard], ?_⟩
    intro t ht u hu hut
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hssep u ((Finset.mem_insert.mp hu).resolve_left (ne_of_lt hut))
    · exact hsep t ht u ((Finset.mem_insert.mp hu).resolve_left
        fun h ↦ ((h ▸ hus t ht).trans hut).false) hut

/-- If the successive displacements form a finite set, it suffices to bound the number of
displacements on subfamilies containing a fixed positive proportion of arbitrarily long
prefixes of the lags. -/
theorem hasBoundedLagDisplacements_iff_exists_dense_lags {a : ℕ → G}
    (h : (lagDisplacements a 1).Finite) :
    HasBoundedLagDisplacements a ↔
      ∃ C K : ℕ, ∀ m : ℕ, ∃ N ≥ m, ∃ J : Finset ℕ,
        J ⊆ Finset.range (N + 1) ∧ (∀ j ∈ J, (lagDisplacements a j).ncard ≤ C) ∧
          N + 1 ≤ K * #J := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, 1, fun m ↦ ⟨m, le_rfl, Finset.range (m + 1), subset_rfl,
      fun j _ ↦ (hC j).2, by simp⟩⟩
  · rintro ⟨C, K, hdense⟩
    have hfinite := finite_lagDisplacements h
    unfold HasBoundedLagDisplacements
    by_contra! hunbounded
    have hlarge (M : ℕ) : ∃ j, M < (lagDisplacements a j).ncard := by
      obtain ⟨j, hj⟩ := hunbounded M
      exact ⟨j, hj (hfinite j)⟩
    obtain ⟨S, hcard, hsep⟩ := exists_separated_lags hfinite hlarge (C ^ 2) (2 * K + 1)
    obtain ⟨N, hN, J, hJ, hgood, hdensity⟩ := hdense (S.sup id)
    -- If two translates overlap, their shift is a difference of two good lags.
    have hdistinct (s u j k : ℕ) (hs : s ∈ S) (hu : u ∈ S) (hj : j ∈ J) (hk : k ∈ J)
        (hus : u < s) (heq : s + j = u + k) : False := by
      have hdiff : s - u = k - j := by omega
      have hjk : j ≤ k := by omega
      have hbound : (lagDisplacements a (k - j)).ncard ≤ C ^ 2 := calc
        _ ≤ (lagDisplacements a k - lagDisplacements a j).ncard :=
          Set.ncard_le_ncard (lagDisplacements_sub_subset a hjk)
            ((hfinite k).sub (hfinite j))
        _ ≤ (lagDisplacements a k).ncard * (lagDisplacements a j).ncard :=
          Set.ncard_image2_le (hfinite k) (hfinite j)
        _ ≤ C ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul (hgood k hk) (hgood j hj)
      exact (hsep s hs u hu hus).not_ge (by rwa [hdiff])
    have hpacking : #S * #J ≤ 2 * N + 1 := by
      rw [← Finset.card_product, ← Finset.card_range (2 * N + 1)]
      refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ ↦ p.1 + p.2) ?_ ?_
      · intro p hp
        obtain ⟨hs, hj⟩ := Finset.mem_product.mp hp
        have hsN : p.1 ≤ N := (Finset.le_sup (f := id) hs).trans hN
        have hjN := Finset.mem_range.mp (hJ hj)
        exact Finset.mem_range.mpr (by dsimp; omega)
      · intro p hp q hq heq
        obtain ⟨hs, hj⟩ := Finset.mem_product.mp hp
        obtain ⟨hu, hk⟩ := Finset.mem_product.mp hq
        rcases lt_trichotomy p.1 q.1 with hpq | hpq | hpq
        · exact (hdistinct _ _ _ _ hu hs hk hj hpq heq.symm).elim
        · exact Prod.ext hpq (by dsimp at heq; omega)
        · exact (hdistinct _ _ _ _ hs hu hj hk hpq heq).elim
    have hbound := (Nat.mul_le_mul_right #J (Nat.le_succ (2 * K))).trans (hcard ▸ hpacking)
    have hlower := Nat.mul_le_mul_left 2 hdensity
    rw [← Nat.mul_assoc] at hlower
    omega

/-- Every finite set in the graph of a sequence with at most `C` displacements at each lag
extends to a finite prefix whose difference set has size at most `2 * C + 1` times its
number of heights. -/
theorem exists_small_difference_extension_of_lagDisplacements [DecidableEq G]
    {a : ℕ → G} {C : ℕ}
    (h : ∀ j, (lagDisplacements a j).Finite ∧ (lagDisplacements a j).ncard ≤ C)
    {T : Finset (ℤ × G)}
    (hT : (↑T : Set (ℤ × G)) ⊆ Set.range (fun i : ℕ ↦ ((i : ℤ), a i))) :
    ∃ A : Finset (ℤ × G), T ⊆ A ∧ #(A - A) ≤ (2 * C + 1) * #(A.image Prod.fst) := by
  let m := T.sup fun p ↦ p.1.toNat
  let A := (Finset.range (m + 1)).image fun i : ℕ ↦ ((i : ℤ), a i)
  let I := Finset.Icc (-(m : ℤ)) (m : ℤ)
  let F (k : ℤ) : Finset (ℤ × G) := ((h k.natAbs).1.toFinset).image fun x ↦
    (k, if 0 ≤ k then x else -x)
  have hA : T ⊆ A := by
    intro p hp
    obtain ⟨i, rfl⟩ := hT hp
    have hi : i ≤ m := by simpa using (Finset.le_sup (f := fun p ↦ p.1.toNat) hp)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩
  have hsub : A - A ⊆ I.biUnion F := by
    intro p hp
    obtain ⟨_, hi, _, hj, rfl⟩ := Finset.mem_sub.mp hp
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j, hj', rfl⟩ := Finset.mem_image.mp hj
    have hi := Finset.mem_range.mp hi'
    have hj := Finset.mem_range.mp hj'
    change ((i : ℤ) - j, a i - a j) ∈ I.biUnion F
    refine Finset.mem_biUnion.mpr
      ⟨(i : ℤ) - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    by_cases hji : j ≤ i
    · have hcast : (i : ℤ) - j = ((i - j : ℕ) : ℤ) := (Int.ofNat_sub hji).symm
      rw [hcast]
      apply Finset.mem_image.mpr
      refine ⟨a i - a j, (Set.Finite.mem_toFinset _).mpr ?_, ?_⟩
      · rw [Int.natAbs_natCast]
        exact ⟨j, by simp only [Nat.add_sub_of_le hji]⟩
      · simp
    · have hij : i ≤ j := (lt_of_not_ge hji).le
      have hcast : (i : ℤ) - j = -((j - i : ℕ) : ℤ) := by rw [Int.ofNat_sub hij]; omega
      rw [hcast]
      apply Finset.mem_image.mpr
      refine ⟨a j - a i, (Set.Finite.mem_toFinset _).mpr ?_, ?_⟩
      · rw [Int.natAbs_neg, Int.natAbs_natCast]
        exact ⟨i, by simp only [Nat.add_sub_of_le hij]⟩
      · rw [ite_eq_right (by omega : ¬ 0 ≤ -((j - i : ℕ) : ℤ)), neg_sub]
  have hI : #I = 2 * m + 1 := by
    dsimp [I]
    rw [Int.card_Icc]
    omega
  have hheight : #(A.image Prod.fst) = m + 1 := by
    rw [Finset.image_image, Finset.card_image_of_injective, Finset.card_range]
    exact Int.ofNat_injective
  refine ⟨A, hA, ?_⟩
  calc
    #(A - A) ≤ #(I.biUnion F) := Finset.card_le_card hsub
    _ ≤ #I * C := Finset.card_biUnion_le_card_mul I F C fun k _ ↦
      Finset.card_image_le.trans (by simpa only [Set.ncard_eq_toFinset_card _ (h k.natAbs).1]
        using (h k.natAbs).2)
    _ ≤ (2 * C + 1) * #(A.image Prod.fst) := by
      rw [hI, hheight]
      calc
        (2 * m + 1) * C ≤ (2 * (m + 1)) * C := Nat.mul_le_mul_right C (by omega)
        _ = (2 * C) * (m + 1) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)

end TDCSG

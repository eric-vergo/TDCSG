/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ErasureBoundCollision
public import TDCSG.Walls.FoldStabilizer
import TDCSG.Walls.FoldSyndrome
import TDCSG.CriticalRadius.Basic

/-!
# Sharp threshold for a binary alphabet with no singleton overlap

A block of two sites has equal point stabilizers. At and above the necklace
threshold this forces equality of the two sites in the closed disk union.
Below the threshold the common syndrome segment supplies a block pair.
-/

@[expose] public section

open Set Metric TDCSG.Supercritical

namespace TDCSG.Five

variable {r : ℝ} {A B : ℂ}

private theorem fixes_other {g : Equiv.Perm ℂ} (hAB : A ≠ B)
    (hb : g '' ({A, B} : Set ℂ) = {A, B} ∨ Disjoint (g '' ({A, B} : Set ℂ)) {A, B})
    (ha : g A = A) : g B = B := by
  rcases hb with he | hd
  · have hm : g B ∈ ({A, B} : Set ℂ) := he ▸ mem_image_of_mem g (by simp)
    exact mem_singleton_iff.mp ((mem_insert_iff.mp hm).resolve_left fun h ↦
      hAB (g.injective (ha.trans h.symm)))
  · exact (Set.disjoint_left.mp hd (mem_image_of_mem g (by simp : A ∈ ({A, B} : Set ℂ)))
      (by simp [ha])).elim

/-- At and above the necklace radius no two distinct sites of the disk
union can form a block, including sites on its boundary. -/
theorem erasureSingleton_of_necklaceRadius_le (hr : necklaceRadius 5 ≤ r)
    (hA : A ∈ closedUnion r) (hB : B ∈ closedUnion r) (hAB : A ≠ B) :
    ErasureSingleton r A B := by
  by_contra hn
  apply hAB
  apply stabilizer_injective hr hA hB
  intro g
  have he := (not_erasureSingleton_iff hAB).mp hn g 1
  change g.val '' ({A, B} : Set ℂ) = id '' ({A, B} : Set ℂ) ∨
    Disjoint (g.val '' ({A, B} : Set ℂ)) (id '' ({A, B} : Set ℂ)) at he
  rw [image_id] at he
  refine ⟨fixes_other hAB he, fixes_other hAB.symm ?_⟩
  rwa [pair_comm B A]

/-- Below the threshold two sites can be chosen in the open left disk
whose translates are either identical or disjoint. -/
theorem exists_not_erasureSingleton (hr : 0 < r) (hlt : r < necklaceRadius 5) :
    ∃ A ∈ ball leftCenter r, ∃ B ∈ ball leftCenter r, A ≠ B ∧ ¬ ErasureSingleton r A B := by
  obtain ⟨p, P, hP, hs⟩ := exists_common_syndrome hr hlt 2
  have hne : P 0 ≠ P 1 := fun he ↦ zero_ne_one ((hs 1 1 0 1).mp he).1
  refine ⟨_, hP 0, _, hP 1, hne, (not_erasureSingleton_iff hne).mpr ?_⟩
  intro g h
  rw [image_insert_eq, image_insert_eq, image_singleton, image_singleton]
  by_cases he : g.val p = h.val p
  · left
    rw [(hs g h 0 0).mpr ⟨rfl, he⟩, (hs g h 1 1).mpr ⟨rfl, he⟩]
  · right
    rw [Set.disjoint_left]
    intro z hz hz'
    simp only [mem_insert_iff, mem_singleton_iff] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with hz' | hz' <;>
      exact he ((hs g h _ _).mp hz').2

private theorem not_erasureSingleton_zero : ¬ ErasureSingleton 0 leftCenter rightCenter := by
  have hne : leftCenter ≠ rightCenter := by norm_num [leftCenter, rightCenter]
  have he (g : GG 5 5 0 0) : g.val = 1 := by
    have ht : GG 5 5 0 0 = ⊥ := GG_eq_bot_of_eq_one
      (diskPerm_eq_one_of_nonpos _ _ le_rfl)
      (diskPerm_eq_one_of_nonpos _ _ le_rfl)
    exact Subgroup.mem_bot.mp (ht ▸ g.property : g.val ∈ (⊥ : Subgroup (Equiv.Perm ℂ)))
  refine (not_erasureSingleton_iff hne).mpr fun g g' ↦ .inl ?_
  rw [he g, he g']

/-- The exact two-site block threshold, including the two fixed centres at radius zero. -/
theorem exists_not_erasureSingleton_iff (hr : 0 ≤ r) :
    (∃ A ∈ closedUnion r, ∃ B ∈ closedUnion r, A ≠ B ∧ ¬ ErasureSingleton r A B) ↔
      r < necklaceRadius 5 := by
  constructor
  · rintro ⟨A, hA, B, hB, hAB, hn⟩
    exact lt_of_not_ge fun h ↦ hn (erasureSingleton_of_necklaceRadius_le h hA hB hAB)
  · intro hlt
    rcases hr.eq_or_lt with h | hr
    · subst r
      exact ⟨leftCenter, .inl (mem_closedBall_self le_rfl),
        rightCenter, .inr (mem_closedBall_self le_rfl),
        by norm_num [leftCenter, rightCenter], not_erasureSingleton_zero⟩
    obtain ⟨A, hA, B, hB, hAB, hn⟩ := exists_not_erasureSingleton hr hlt
    exact ⟨A, .inl (ball_subset_closedBall hA), B, .inl (ball_subset_closedBall hB), hAB, hn⟩

/-- At the necklace threshold the upper bound drops by at least one
logical dimension for every choice of two sites inside the disks. -/
theorem ErasureKL.le_of_necklaceRadius_le {n K : ℕ} {V : Fin K → (Fin (n + 1) → Bool) → ℂ}
    (h : ErasureKL r A B V) (hAB : A ≠ B) (hv : ErasureIsometry V) (hn : 2 ≤ n)
    (hr : necklaceRadius 5 ≤ r) (hA : A ∈ closedUnion r) (hB : B ∈ closedUnion r) :
    K ≤ 2 ^ (n - 1) - 1 :=
  h.le_of_singleton hAB hv hn (erasureSingleton_of_necklaceRadius_le hr hA hB hAB)

end TDCSG.Five

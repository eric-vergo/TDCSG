/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PhaseSeparation
public import TDCSG.Walls.FiniteErrors
public import TDCSG.Supercritical.GoldenFrame
import TDCSG.Supercritical.Domains
import TDCSG.Supercritical.GoldenBridge

/-!
# Tenfold point separation from the overlap threshold onward

A conjugated generator fixes any prescribed point while cycling a distinct
active seed. In particular, at radius two all pairs in the closed union
separate, even though neither centre has a dense strict orbit.
-/

public section

open Set Metric TDCSG.CriticalRadius TDCSG.Family
open scoped Real

namespace TDCSG.Supercritical

open GoldenBridge

variable {r : ℝ} {p q : ℂ}

private theorem one_lt_of_ten (hr : overlapSuperRadius 10 10 ≤ r) : 1 < r := by
  rw [overlapSuperRadius_ten] at hr
  exact lt_of_lt_of_le ((by norm_num : (1 : ℝ) < 1.64).trans TenCover.radius_bounds.1) hr

private theorem overlapSuperRadius_ten_le_of_two_le (hr : 2 ≤ r) :
    overlapSuperRadius 10 10 ≤ r := by
  rw [overlapSuperRadius_ten]
  exact TenCover.radius_bounds.2.le.trans ((by norm_num : (1.7 : ℝ) ≤ 2).trans hr)

/-- The short-step subgroup has dense cosets. The auxiliary ball can contain
both the seed and an arbitrary neighbourhood of the target. -/
private theorem dense_coset (p : ℂ) :
    Dense {u | u - p ∈ AddSubgroup.closure (range fun j : ℕ ↦ 2 * η ^ j)} := by
  intro y
  let R := max (2 * √(4 - √5)) (max ‖p‖ (‖y‖ + 1))
  have hx : ‖p‖ ≤ R := (le_max_left ..).trans (le_max_right ..)
  have hy : ‖y‖ < R := lt_of_lt_of_le (by linarith : ‖y‖ < ‖y‖ + 1)
    ((le_max_right ..).trans (le_max_right ..))
  refine mem_closure_of_short transport (le_max_left ..) ?_ hx (by simp) hy
  intro u j _ _ hu
  rw [add_sub_right_comm]
  exact add_mem hu (AddSubgroup.subset_closure ⟨j, rfl⟩)

/-- From any active seed, the translations landing in the closed overlap
have endpoints dense in that overlap, including its rim. -/
theorem dense_overlap_translations_ten (hr : overlapSuperRadius 10 10 ≤ r)
    (hp : p ∈ activeCore 10 10 r) :
    overlap r ⊆ closure (overlap r ∩ frameEndpoints 10 r p 1) := by
  nth_rw 1 [← closure_open_overlap (one_lt_of_ten hr)]
  refine closure_minimal (((dense_coset p).open_subset_closure_inter
    (isOpen_ball.inter isOpen_ball)).trans (closure_mono ?_)) isClosed_closure
  rintro y ⟨⟨hl, hr'⟩, hy⟩
  have hm : y ∈ overlap r := ⟨ball_subset_closedBall hl, ball_subset_closedBall hr'⟩
  refine ⟨hm, (mem_frameEndpoints_iff_reachableFrame (by decide : 10 ≠ 0)).mpr
    ((reachableFrame_ten_iff hr hp).mpr ⟨?_, ⟨0, (pow_zero _).symm⟩, ?_⟩)⟩
  · simpa using overlap_subset_activeCore 10 10 r hm
  · simpa using hy

private theorem avoids_centres {n : ℕ} (hr : r < 2) (hp : p ∈ activeCore n n r) :
    ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), c ∉ orbit n n r r p := by
  have hd : dist leftCenter rightCenter = 2 := by
    rw [dist_comm]
    norm_num [dist_eq_norm, rightCenter, leftCenter, ← two_mul]
  intro c hc hm
  obtain ⟨y, ⟨hl, hu⟩, hy⟩ := orbit_subset_activeCore hp hm
  have h₁ := mem_closedBall.mp hl
  have h₂ := mem_closedBall.mp hu
  rcases hc with rfl | rfl <;> rcases hy with hy | hy
  · have he := dist_of_mem_rotOrbit hy
    rw [dist_self, eq_comm, dist_eq_zero] at he
    rw [he, hd] at h₂
    exact hr.not_ge h₂
  · exact hr.not_ge (hd ▸ (dist_of_mem_rotOrbit hy).trans_le h₂)
  · rw [dist_comm] at hd
    exact hr.not_ge (hd ▸ (dist_of_mem_rotOrbit hy).trans_le h₁)
  · have he := dist_of_mem_rotOrbit hy
    rw [dist_self, eq_comm, dist_eq_zero] at he
    rw [he, dist_comm, hd] at h₁
    exact hr.not_ge h₁

/-- Any distinct point can be held fixed while an active seed cycles through
ten sites under powers of a single conjugated disk generator. -/
theorem exists_conjugate_cycle_ten (hr : overlapSuperRadius 10 10 ≤ r)
    (hp : p ∈ activeCore 10 10 r) (hne : p ≠ q) :
    ∃ g : GG 10 10 r r, IsConjugateTurn g ∧ g.val q = q ∧ g.val p ≠ p ∧
      Function.Injective (fun i : Fin 10 ↦ (g ^ i.val).val p) := by
  refine exists_conjugate_cycle_of_overlap (by decide) (one_lt_of_ten hr) ?_
    (dense_overlap_translations_ten hr hp) hne
  rcases lt_or_ge r 2 with h | h
  · exact .inr (avoids_centres h hp)
  · left
    rw [DenseOrbit, closure_orbit_eq_activeCore_ten hr hp,
      activeCore_eq_closedUnion (by decide) (by decide) h]

/-- In particular the whole closed union separates at radius two. -/
theorem exists_conjugate_cycle_ten_of_two_le (hr : 2 ≤ r)
    (hp : p ∈ closedUnion r) (hne : p ≠ q) :
    ∃ g : GG 10 10 r r, IsConjugateTurn g ∧ g.val q = q ∧ g.val p ≠ p ∧
      Function.Injective (fun i : Fin 10 ↦ (g ^ i.val).val p) := by
  apply exists_conjugate_cycle_ten (overlapSuperRadius_ten_le_of_two_le hr) _ hne
  rwa [activeCore_eq_closedUnion (by decide) (by decide) hr]

variable {ι : Type*} [Nontrivial ι] {P : ι → ℂ}

open Classical in
/-- A point alphabet with at least two symbols and one active site fails the
Knill–Laflamme equations for the identity and one additional error. -/
theorem exists_not_kl_ten (hr : overlapSuperRadius 10 10 ≤ r)
    (hP : ∃ i, P i ∈ activeCore 10 10 r) :
    ∃ g : GG 10 10 r r, ¬ FiniteErrors.KL {1, g} P := by
  by_contra! hkl
  obtain ⟨i, hi⟩ := hP
  obtain ⟨j, hj⟩ := exists_ne i
  have hne : P i ≠ P j := by
    have hs := (FiniteErrors.kl_iff_common_syndrome i).mp (hkl 1)
    exact fun he ↦ hj ((hs 1 (by simp) 1 (by simp) i j).mp he).1.symm
  obtain ⟨g, -, hg, hm, -⟩ := exists_conjugate_cycle_ten hr hi hne
  exact hm (((hkl g).same_fixing (by simp) (by simp) j i).mp hg)

/-- Some finite word budget already detects the obstruction for a fixed alphabet. -/
theorem exists_wordBall_not_kl_ten (hr : overlapSuperRadius 10 10 ≤ r)
    (hP : ∃ i, P i ∈ activeCore 10 10 r) :
    ∃ B, ¬ FiniteErrors.KL (FiniteErrors.wordBall 10 r B) P := by
  classical
  obtain ⟨g, hg⟩ := exists_not_kl_ten hr hP
  obtain ⟨B, hB⟩ := FiniteErrors.exists_subset_wordBall {1, g}
  exact ⟨B, fun h ↦ hg (h.mono hB)⟩

/-- At and above radius two no fixed point alphabet with at least two symbols
in the closed union satisfies the equations for every word budget. -/
theorem exists_wordBall_not_kl_ten_of_two_le (hr : 2 ≤ r) (hP : ∀ i, P i ∈ closedUnion r) :
    ∃ B, ¬ FiniteErrors.KL (FiniteErrors.wordBall 10 r B) P := by
  apply exists_wordBall_not_kl_ten (overlapSuperRadius_ten_le_of_two_le hr)
  rw [activeCore_eq_closedUnion (by decide) (by decide) hr]
  exact ⟨Classical.arbitrary ι, hP _⟩

end TDCSG.Supercritical

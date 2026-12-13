/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.EntropyGeometry
public import TDCSG.CriticalRadius.OrbitRankGrowth

/-!
# Entanglement on orbit windows

The vertical cut entropy on a word ball of radius m is at least ⌊m/(4n)⌋ on each infinite
orbit. Below the critical radius the group order bounds all cuts on all orbit windows.
Membership in the rotating disk gives zero entropy. Membership in the opposite disk
can give two bits even for a two-point window.
-/

@[expose] public section

open TDCSG.PermutationWires

namespace TDCSG.CriticalRadius

private theorem disjoint_sides (s : Finset ℂ) :
    Disjoint (orbitWindowLeft s) (orbitWindowRight s) := by
  simp [Finset.disjoint_left, orbitWindowLeft, orbitWindowRight]
  grind

theorem renyiTwo_orbitCutTensor (n : ℕ) (r : ℝ) (s : Finset ℂ) :
    renyiTwo (orbitCutTensor n r s) =
      crossings (permA n r) (orbitWindowLeft s) (orbitWindowRight s) :=
  renyiTwo_tensor _ (disjoint_sides s)

theorem le_renyiTwo_wordBall {n : ℕ} {r : ℝ} {p : ℂ}
    (hinf : (orbit n n r r p).Infinite) (m : ℕ) :
    (↑(m / (4 * n)) : ℝ) ≤ renyiTwo (orbitCutTensor n r (orbitWordBall n r m p)) := by
  have h := two_pow_le_rank_orbitCutTensor_wordBall hinf m
  rw [rank_orbitCutTensor_eq, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at h
  rw [renyiTwo_orbitCutTensor, crossings]
  exact_mod_cast h

theorem infinite_orbit_iff_unbounded_renyiTwo (n : ℕ) (r : ℝ) (p : ℂ) :
    (orbit n n r r p).Infinite ↔
      ∀ M : ℕ, ∃ m, (M : ℝ) < renyiTwo (orbitCutTensor n r (orbitWordBall n r m p)) := by
  constructor
  · intro hinf M
    have hn : 0 < 4 * n := by have := two_lt_of_infinite_orbit hinf; omega
    have h := le_renyiTwo_wordBall hinf (4 * n * (M + 1))
    rw [Nat.mul_div_cancel_left _ hn] at h
    exact ⟨_, lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self M) h⟩
  · intro h
    apply (infinite_orbit_iff_unbounded_rank_orbitCutTensor_wordBall n r p).mpr
    intro M
    obtain ⟨m, hm⟩ := h M
    rw [renyiTwo_orbitCutTensor, crossings, Nat.cast_lt] at hm
    refine ⟨m, ?_⟩
    rw [rank_orbitCutTensor_eq]
    exact hm.trans Nat.lt_two_pow_self

theorem criticalRadius_le_iff_unbounded_renyiTwo {n : ℕ}
    (hn : (infiniteRadii n).Nonempty) (r : ℝ) :
    criticalRadius n ≤ r ↔ ∃ p, ∀ M : ℕ, ∃ m,
      (M : ℝ) < renyiTwo (orbitCutTensor n r (orbitWordBall n r m p)) := by
  simp_rw [← infinite_orbit_iff_unbounded_renyiTwo, ← infinite_GG_iff_exists_infinite_orbit,
    ← mem_infiniteRadii, infiniteRadii_eq_Ici hn, Set.mem_Ici]

/-- A uniform subcritical bound for every cut and any permutation wiring on the window. -/
theorem renyiTwo_le_group_order {n : ℕ} {r : ℝ} (hr : r < criticalRadius n)
    {p : ℂ} {A B : Finset ℂ} (h : Disjoint A B) (hs : ↑(A ∪ B) ⊆ orbit n n r r p)
    (f : Equiv.Perm ℂ) :
    renyiTwo (tensor f A B) ≤ Nat.card (GG n n r r) := by
  let := finite_GG_of_lt_criticalRadius hr
  have he := (Set.encard_le_encard hs).trans (encard_orbit_le_card n n r r p)
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_union_of_disjoint h] at he
  have hc : A.card + B.card ≤ Nat.card (GG n n r r) := by exact_mod_cast he
  rw [renyiTwo_tensor f h, Nat.cast_le, crossings, crossingSources, crossingSources]
  exact (Nat.add_le_add (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)).trans hc

end TDCSG.CriticalRadius

namespace TDCSG.PermutationWires

variable {X : Type*}

open Classical in
/-- Use membership in D after transport by g as the point label for the cut. -/
noncomputable def transportedEntropy (f g : Equiv.Perm X) (s : Finset X) (D : Set X) : ℝ :=
  renyiTwo (tensor f (s.filter fun x ↦ g x ∈ D) (s.filter fun x ↦ g x ∉ D))

/-- Moving the labels and conjugating the wires gives the same entropy. -/
theorem transportedEntropy_eq (f g : Equiv.Perm X) (s : Finset X) (D : Set X) :
    transportedEntropy f g s D =
      transportedEntropy (g * f * g⁻¹) 1 (s.map g.toEmbedding) D := by
  classical
  unfold transportedEntropy
  rw [Finset.filter_map, Finset.filter_map]
  symm
  apply renyiTwo_map
  · simp [Finset.disjoint_left]
    grind
  · intro i _ j _
    simp [multiplicity]

theorem transportedEntropy_eq_zero (f g : Equiv.Perm X) (s : Finset X) (D : Set X)
    (h : ∀ x, g (f x) ∈ D ↔ g x ∈ D) :
    transportedEntropy f g s D = 0 := by
  classical
  unfold transportedEntropy
  rw [renyiTwo_eq_sum _ (by simp [Finset.disjoint_left]; grind)]
  refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  have h₁ : f i ≠ j := fun e ↦ hj' (e ▸ (h i).mpr hi')
  have h₂ : f j ≠ i := fun e ↦ hj' ((h j).mp (e.symm ▸ hi'))
  simp [multiplicity, h₁, h₂]

/-- A disk's own membership cut sees no entanglement in its rotation wires. -/
theorem diskPerm_entropy_zero (n : ℕ) (c : ℂ) (r : ℝ) (s : Finset ℂ) :
    transportedEntropy (diskPerm n c r) 1 s (Metric.closedBall c r) = 0 := by
  apply transportedEntropy_eq_zero
  intro x
  by_cases hx : x ∈ Metric.closedBall c r
  · exact iff_of_true (mapsTo_diskRotation n c r hx) hx
  · simp [diskRotation_of_notMem hx]

private theorem half_turn (z : ℂ) (hz : z ∈ leftDisk 1) :
    permA 2 1 z = -2 - z := by
  rw [permA_apply, genA, diskRotation_of_mem hz, rotation, leftCenter,
    show (2 * Real.pi * Complex.I / (↑(2 : ℕ) : ℂ)) = Real.pi * Complex.I by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num
  ring

/-- The two endpoints of the left half-turn at tangency lie in a single orbit.
Right-disk membership separates them and counts the two opposite wires. -/
theorem opposite_disk_two_bits :
    (↑({0, -2} : Finset ℂ) ⊆ orbit 2 2 1 1 0) ∧
      transportedEntropy (permA 2 1) 1 {0, -2} (rightDisk 1) = 2 := by
  classical
  have h₁ : permA 2 1 0 = -2 := by
    rw [half_turn _ (by norm_num [leftDisk, Metric.mem_closedBall, leftCenter, dist_eq_norm]),
      sub_zero]
  have h₂ : permA 2 1 (-2) = 0 := by
    rw [half_turn _ (by norm_num [leftDisk, Metric.mem_closedBall, leftCenter, dist_eq_norm]),
      sub_self]
  have h₃ : (0 : ℂ) ∈ rightDisk 1 := by
    norm_num [rightDisk, Metric.mem_closedBall, rightCenter, dist_eq_norm]
  have h₄ : (-2 : ℂ) ∉ rightDisk 1 := by
    norm_num [rightDisk, Metric.mem_closedBall, rightCenter, dist_eq_norm]
  constructor
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_orbit_self ..
    · rw [← h₁]
      exact apply_mem_orbit (permA_mem_GG 2 2 1 1) (mem_orbit_self ..)
  · unfold transportedEntropy
    have hL : ({0, -2} : Finset ℂ).filter (fun x ↦ (1 : Equiv.Perm ℂ) x ∈ rightDisk 1) =
        {0} := by ext x; simp; grind
    have hR : ({0, -2} : Finset ℂ).filter (fun x ↦ (1 : Equiv.Perm ℂ) x ∉ rightDisk 1) =
        {-2} := by ext x; simp; grind
    rw [hL, hR]
    rw [renyiTwo_eq_sum _ (by simp)]
    simp only [Finset.sum_singleton, multiplicity, h₁, h₂]
    norm_num

end TDCSG.PermutationWires

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SpinSites
public import TDCSG.Walls.GoldenIsotropy
public import TDCSG.Family.SpinReturn

/-!
# Spin phases of lifts between prescribed sites

Inside the closed union, each reachable affine frame admits both square
roots of its slope as spin phases. At order ten, the six exceptional dense
orbits therefore have phase groups of orders 20, 4, 4, 4, 10 and 10.
Every other active site has both signs and no other return phases.
-/

public section

open Set Metric Equiv TDCSG.CriticalRadius TDCSG.Family

namespace TDCSG.Supercritical

variable {n : ℕ} {r : ℝ} {p q : ℂ}

/-- Both phase choices lift a given frame. A full turn about a centre whose
closed disk contains the initial point changes the sign of the phase. -/
theorem exists_spinLiftPhase_iff (hn : n ≠ 0) (hr : 0 < r) (hp : p ∈ closedUnion r) (s : ℂ) :
    (∃ G ∈ spinLiftGroup n r, G.1 p = q ∧ spinLiftPhase G p = s) ↔
      ReachableFrame n r p (s ^ 2, q - s ^ 2 * p) := by
  constructor
  · rintro ⟨G, hG, rfl, rfl⟩
    exact reachableFrame_spinLift hn hr hG
  intro hf
  obtain ⟨G, hG, he, hs⟩ := hf.exists_spinLift hn hr
  have he' : G.1 p = q := by simpa using he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · exact ⟨G, hG, he', h⟩
  obtain ⟨c, hc, hm⟩ : ∃ c ∈ ({leftCenter, rightCenter} : Set ℂ), p ∈ closedBall c r := by
    rcases hp with hl | hr'
    · exact ⟨leftCenter, by simp, hl⟩
    · exact ⟨rightCenter, by simp, hr'⟩
  have ht : (1, signPerm (closedBall c r)) ∈ spinLiftGroup n r :=
    signPerm_preimage_mem_spinLiftGroup hn hr (GG n n r r).one_mem hc
  refine ⟨_, (spinLiftGroup n r).mul_mem hG ht, he', ?_⟩
  rw [spinLiftPhase_mul hn hr hG ht]
  have hs' : spinLiftPhase (1, signPerm (closedBall c r)) p = -1 := by
    simp [spinLiftPhase, signPerm_apply, hm]
  rw [hs']
  change spinLiftPhase G p * -1 = s
  simp [h]

namespace GoldenIsotropy

open GoldenBridge

variable (hr : overlapSuperRadius 10 10 ≤ r)
include hr

private theorem ten_pos : 0 < r := by
  rw [overlapSuperRadius_ten] at hr
  exact lt_of_lt_of_le ((by norm_num : (0 : ℝ) < 1.64).trans TenCover.radius_bounds.1) hr

/-- The endpoint and phase condition on the active core in terms of the golden module. -/
theorem exists_spinLiftPhase_ten_iff (hp : p ∈ activeCore 10 10 r) (s : ℂ) :
    (∃ G ∈ spinLiftGroup 10 r, G.1 p = q ∧ spinLiftPhase G p = s) ↔
      q ∈ activeCore 10 10 r ∧ (∃ i : ℕ, s ^ 2 = η ^ i) ∧
        q - s ^ 2 * p + s ^ 2 - 1 ∈ AddSubgroup.closure (range fun j : ℕ ↦ 2 * η ^ j) := by
  rw [exists_spinLiftPhase_iff (by decide) (ten_pos hr) (activeCore_subset_closedUnion _ _ _ hp),
    reachableFrame_ten_iff hr hp, add_sub_cancel]

/-- The spin return phases on an exceptional orbit are exactly the roots of unity
of twice the order of its affine return group. -/
theorem spin_return_iff (i : Fin 6) (hp : p ∈ orbit 10 10 r r (seed i)) (s : ℂ) :
    (∃ G ∈ spinLiftGroup 10 r, G.1 p = p ∧ spinLiftPhase G p = s) ↔
      s ^ (2 * multiplicity i) = 1 := by
  have hc := orbit_subset_activeCore (seed_mem_activeCore hr i) hp
  rw [exists_spinLiftPhase_iff (by decide) (ten_pos hr) (activeCore_subset_closedUnion _ _ _ hc),
    (six_orbits hr).2.2.1 i p hp, pow_mul]

/-- Off the exceptional orbits an active point has precisely the two signs. -/
theorem spin_return_iff_of_other (hp : p ∈ activeCore 10 10 r)
    (ho : ∀ i, p ∉ orbit 10 10 r r (seed i)) (s : ℂ) :
    (∃ G ∈ spinLiftGroup 10 r, G.1 p = p ∧ spinLiftPhase G p = s) ↔ s ^ 2 = 1 := by
  rw [exists_spinLiftPhase_iff (by decide) (ten_pos hr) (activeCore_subset_closedUnion _ _ _ hp),
    (six_orbits hr).2.2.2 p hp ho]

/-- The exact number of distinct spin phases on an exceptional return orbit. -/
theorem ncard_spin_returns (i : Fin 6) (hp : p ∈ orbit 10 10 r r (seed i)) :
    {s : ℂ | ∃ G ∈ spinLiftGroup 10 r, G.1 p = p ∧ spinLiftPhase G p = s}.ncard =
      2 * multiplicity i := by
  have h : 0 < 2 * multiplicity i := by fin_cases i <;> decide
  have he : {s : ℂ | ∃ G ∈ spinLiftGroup 10 r, G.1 p = p ∧ spinLiftPhase G p = s} =
      (Polynomial.nthRootsFinset (2 * multiplicity i) (1 : ℂ) : Set ℂ) := by
    ext s
    exact (spin_return_iff hr i hp s).trans (Polynomial.mem_nthRootsFinset h 1).symm
  rw [he, Set.ncard_coe_finset]
  exact (Complex.isPrimitiveRoot_exp _ h.ne').card_nthRootsFinset

end GoldenIsotropy

end TDCSG.Supercritical

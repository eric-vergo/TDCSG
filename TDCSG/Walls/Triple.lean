/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.BlockCone
public import TDCSG.Walls.FoldKnillLaflamme
public import TDCSG.Walls.TripleShift
import TDCSG.Walls.StarLowerAffine
import TDCSG.Walls.FiniteErrors

/-!
# Three points with the same stabilizer

At every disk radius, three distinct sites with identical point
stabilizers can visit only finitely many ordered configurations.
-/

@[expose] public section

open Set TDCSG.CriticalRadius

namespace TDCSG.Five

variable {r : ℝ}

namespace Label

variable {p q t : ℂ}

private theorem sync_three (hq : SameStabilizer r p q) (ht : SameStabilizer r p t) :
    Triple.Sync 5 r ![p, q, t] := by
  intro g i j
  have h (k : Fin 3) : g.val p = p ↔ g.val (![p, q, t] k) = ![p, q, t] k := by
    fin_cases k
    · exact Iff.rfl
    · exact hq g
    · exact ht g
  exact (h i).symm.trans (h j)

private theorem injective_three (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t) :
    Function.Injective ![p, q, t] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hpq, hpt, hqt, hpq.symm, hpt.symm, hqt.symm]

/-- A point sharing its stabilizer with two other distinct sites has finite orbit. -/
theorem finite_orbit_of_three (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t)
    (hq : SameStabilizer r p q) (ht : SameStabilizer r p t) :
    (orbit 5 5 r r p).Finite :=
  (sync_three hq ht).finite_orbit (by decide) (injective_three hpq hpt hqt) 0

/-- The entire ordered triple visits only finitely many configurations. -/
theorem finite_triple_orbit (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t)
    (hq : SameStabilizer r p q) (ht : SameStabilizer r p t) :
    (range fun g : GG 5 5 r r ↦ (g.val p, g.val q, g.val t)).Finite := by
  have hf := (sync_three hq ht).finite_range (by decide) (injective_three hpq hpt hqt)
  refine (hf.image fun X ↦ (X 0, X 1, X 2)).subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨_, ⟨g, rfl⟩, rfl⟩

/-- A swap would require the linear part of a fivefold word to be `-1`. -/
theorem SameStabilizer.not_swap (h : SameStabilizer r p q) (hpq : p ≠ q)
    (g : GG 5 5 r r) (hg : g.val p = q) : g.val q ≠ p := by
  intro hg'
  obtain ⟨w, rfl⟩ := FiniteErrors.exists_wordPerm_eq g
  rw [FiniteErrors.wordPerm_apply] at hg hg'
  obtain ⟨v, -, hp, hq⟩ := h.exists_common_globalWord w
  obtain ⟨d, a, -, he, -, -⟩ := globalWord_affine_bound v
  rw [he, hg] at hp
  rw [he, hg'] at hq
  have hd : dir d = -1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hpq)
    linear_combination hp - hq
  have hpow : dir d ^ 5 = 1 := by
    rw [dir, ← pow_mul, Nat.mul_comm, pow_mul, zeta_pow_five, one_pow]
  rw [hd] at hpow
  norm_num at hpow

/-- Distinct sites with equal stabilizers and infinite orbits can never meet. -/
theorem SameStabilizer.disjoint_of_infinite (h : SameStabilizer r p q) (hpq : p ≠ q)
    (hi : (orbit 5 5 r r p).Infinite) : Disjoint (orbit 5 5 r r p) (orbit 5 5 r r q) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
  let g : GG 5 5 r r := (⟨v, hv⟩ : GG 5 5 r r)⁻¹ * ⟨u, hu⟩
  have hg : g.val p = q := Equiv.Perm.inv_eq_iff_eq.mpr he.symm
  have h' := h.map g
  rw [hg] at h'
  apply hi
  refine finite_orbit_of_three hpq (h.not_swap hpq g hg).symm ?_ h
    (fun f ↦ (h f).trans (h' f))
  simpa only [hg] using g.val.injective.ne hpq

end Label

namespace FoldKnillLaflamme

variable {N : ℕ} {P : Fin N → ℂ}

/-- For a point code with at least one infinite orbit, injectivity and
common stabilizers already imply all Knill–Laflamme conditions. -/
theorem kl_iff_injective_and_same_stabilizers_of_infinite
    (i : Fin N) (hi : (orbit 5 5 r r (P i)).Infinite) :
    KL (r := r) P ↔ Function.Injective P ∧ SameStabilizers (r := r) P := by
  rw [kl_iff_disjoint_orbits_and_same_stabilizers P i]
  constructor
  · rintro ⟨hd, hs⟩
    refine ⟨fun j k hjk ↦ ?_, hs⟩
    by_contra hne
    apply Set.disjoint_left.mp (hd hne) (mem_orbit_self _ _ _ _ _)
    rw [hjk]
    exact mem_orbit_self _ _ _ _ _
  · rintro ⟨hp, hs⟩
    have h (j) : Label.SameStabilizer r (P i) (P j) := fun g ↦ hs g i j
    refine ⟨?_, hs⟩
    intro j k hjk
    by_cases hij : i = j
    · subst j
      exact (h k).disjoint_of_infinite (hp.ne hjk) hi
    by_cases hik : i = k
    · subst k
      exact ((h j).disjoint_of_infinite (hp.ne hij) hi).symm
    exact (hi (Label.finite_orbit_of_three (hp.ne hij) (hp.ne hik) (hp.ne hjk)
      (h j) (h k))).elim

/-- At most two logical symbols fit in any such one-register point code. -/
theorem KL.le_two_of_infinite_orbit (h : KL (r := r) P)
    (i : Fin N) (hi : (orbit 5 5 r r (P i)).Infinite) : N ≤ 2 := by
  obtain ⟨hp, hs⟩ := (kl_iff_injective_and_same_stabilizers_of_infinite i hi).mp h
  by_contra! hN
  have hc : 1 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp hc
  have hij := (Finset.mem_erase.mp hj).1.symm
  have hik := (Finset.mem_erase.mp hk).1.symm
  exact hi (Label.finite_orbit_of_three (hp.ne hij) (hp.ne hik) (hp.ne hjk)
    (fun g ↦ hs g i j) (fun g ↦ hs g i k))

/-- For two distinct symbols with one infinite orbit it suffices to test
whether exactly the same words fix their physical sites. -/
theorem kl_pair_iff_sameStabilizer_of_infinite {p q : ℂ}
    (hpq : p ≠ q) (hi : (orbit 5 5 r r p).Infinite) :
    KL (r := r) ![p, q] ↔ Label.SameStabilizer r p q := by
  rw [kl_iff_injective_and_same_stabilizers_of_infinite (P := ![p, q]) 0 hi]
  constructor
  · exact fun h g ↦ h.2 g 0 1
  · intro h
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [hpq, hpq.symm]
    · intro g i j
      fin_cases i <;> fin_cases j
      · exact Iff.rfl
      · exact h g
      · exact (h g).symm
      · exact Iff.rfl

end FoldKnillLaflamme

end TDCSG.Five

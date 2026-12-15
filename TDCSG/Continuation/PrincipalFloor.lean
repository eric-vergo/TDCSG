/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.PrincipalFloorParity
public import TDCSG.Continuation.PrincipalFloorSharp

/-!
# The unattained infimum of principal ties

Up to the unique crossing of the dyadic and odd series, one real reading
determines the prime support of every positive level. Genuine ties occur
arbitrarily close above that weight, even with one level fixed to two.
-/

@[expose] public section

noncomputable section

namespace TDCSG.Continuation.PrincipalFloor

open ExceptionalReading

variable {x : ℝ} {n m : ℕ}

/-- The geometric weights giving equality for some pair of inequivalent principal rows. -/
def collisions : Set ℝ := {x | ∃ n m : ℕ, collision n m x}

theorem threshold_lt_of_mem (h : x ∈ collisions) : threshold < x := by
  obtain ⟨n, m, hn, hm, hi, hx, he⟩ := h
  by_contra! hl
  by_cases hp : 2 ∣ n ↔ 2 ∣ m
  · exact same_parity hn hm hi hp ⟨hx.1, hl.trans (bounds.2.le.trans (by norm_num))⟩ he
  exact different_parity hn hm hp ⟨hx.1, hl⟩ he

/-- Sharpness and nonattainment together, over all positive levels. -/
theorem sharp : IsGLB collisions threshold ∧ threshold ∉ collisions :=
  isGLB_of_crossings (fun _ ↦ threshold_lt_of_mem) (fun B _ h ↦ ⟨oddLevel B, 2, h⟩)

theorem sInf_collisions : sInf collisions = threshold := by
  apply sharp.1.csInf_eq
  obtain ⟨B, x, _, h⟩ := (eventually_crossing
    ⟨bounds.2, by norm_num⟩).exists
  exact ⟨x, oddLevel B, 2, h⟩

private theorem differing_prime (p : ℕ) (hp : p.Prime) (hn : p ∣ n) (hm : ¬p ∣ m) :
    Inequivalent (1 : DirichletCharacter ℂ n) (1 : DirichletCharacter ℂ m) := by
  have h₁ : (1 : DirichletCharacter ℂ n) p = 0 :=
    (1 : DirichletCharacter ℂ n).map_nonunit
      (mt (ZMod.isUnit_iff_coprime _ _).mp (hp.dvd_iff_not_coprime.mp hn))
  have h₂ : (1 : DirichletCharacter ℂ m) p = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr (hp.coprime_iff_not_dvd.mpr hm))
  rintro (he | he) <;> simpa [h₁, h₂] using he p

/-- One weight in the full initial interval recovers exactly the prime support. -/
theorem principal_eq_iff (hn : 0 < n) (hm : 0 < m) (hx : x ∈ Set.Ioc (0 : ℝ) threshold) :
    principal n x = principal m x ↔ ∀ p : ℕ, p.Prime → (p ∣ n ↔ p ∣ m) := by
  constructor
  · intro he p hp
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_lt threshold_mem.2⟩
    constructor
    · intro hd
      by_contra h
      exact hx.2.not_gt (threshold_lt_of_mem
        ⟨n, m, hn, hm, differing_prime p hp hd h, hx', he⟩)
    intro hd
    by_contra h
    exact hx.2.not_gt (threshold_lt_of_mem
      ⟨m, n, hm, hn, differing_prime p hp hd h, hx', he.symm⟩)
  intro h
  by_contra he
  have hi := inequivalent_of_ne (χ := (1 : DirichletCharacter ℂ n))
    (ψ := (1 : DirichletCharacter ℂ m)) (r := x) he
  obtain ⟨p, hp | hp⟩ := first_index hn hm hi
  · exact hp.prime.coprime_iff_not_dvd.mp hp.left ((h p hp.prime).mpr
      (hp.prime.dvd_iff_not_coprime.mpr hp.right))
  exact hp.prime.coprime_iff_not_dvd.mp hp.left ((h p hp.prime).mp
    (hp.prime.dvd_iff_not_coprime.mpr hp.right))

/-- A conditional reduction to Mahler's transcendence theorem for the dyadic series. -/
theorem transcendental_of_mahler (h : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
    IsAlgebraic ℚ x → Transcendental ℚ (dyadic x)) : Transcendental ℚ threshold := by
  intro ha
  apply h _ threshold_mem ha
  rw [threshold_eq]
  exact mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℝ).div_mem
    (mem_algebraicClosure_iff.mpr ha)
    (mem_algebraicClosure_iff.mpr (isAlgebraic_one.sub (ha.pow 2))))

end TDCSG.Continuation.PrincipalFloor

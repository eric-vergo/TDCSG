/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.MahlerDistance

/-!
# Six primitive Mahler rows at base 512

Over the quadratic cyclotomic field the two triples of primitive ninth phases
have different cubic minimal polynomials.
-/

@[expose] public section

open Polynomial IntermediateField

noncomputable section

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512

/-- The primitive ninth phase underlying the menu. -/
def z : ℂ := root 2 9 1

/-- The field generated over the rationals by the primitive third phase. -/
abbrev E := ℚ⟮z ^ 3⟯

private def ω : E := ⟨z ^ 3, mem_adjoin_simple_self _ _⟩

/-- The three progressions with starts congruent to one modulo three. -/
def first : Finset Row := {(1, 9), (4, 9), (7, 9)}

/-- The three progressions with starts congruent to two modulo three. -/
def second : Finset Row := {(2, 9), (5, 9), (8, 9)}

/-- The six primitive phases, one per progression. -/
def menu : Finset Row := first ∪ second

/-- A triple containing rows from both relative phase classes. -/
def mixed : Finset Row := {(1, 9), (2, 9), (4, 9)}

private theorem phase_pow (i : ℕ) : z ^ i = root 2 9 i := by
  have he (a h : ℕ) : root a h 1 ^ i = root a h i := by
    simpa [term, mode, node, Phase.root] using (term_mode_add (a ^ h) a 0 i).symm
  exact he 2 9

private theorem quadratic : Module.finrank ℚ E = 2 := by
  change Module.finrank ℚ ℚ⟮z ^ 3⟯ = 2
  rw [phase_pow, adjoin.finrank (integral_root ℚ (by decide) (by decide) 3), Phase.root,
    ← phase_minpoly (show 2 ≤ 2 by decide) (show 0 < 9 by decide), natDegree_cyclotomic]
  decide

private theorem phase_cubic (k : ℕ) (hk : k = 1 ∨ k = 2) :
    minpoly E (root 2 9 k) = X ^ 3 - C (ω ^ k) := by
  have hi : IsIntegral E (root 2 9 k) := integral_root E (by decide) (by decide) k
  have hfield : E ≤ ℚ⟮root 2 9 k⟯ := by
    apply adjoin_simple_le_iff.mpr
    rcases hk with rfl | rfl
    · exact pow_mem (mem_adjoin_simple_self _ _) _
    · rw [← show z ^ (12 : ℕ) = z ^ 3 from by
        rw [show (12 : ℕ) = 9 + 3 by decide, pow_add, z, root_pow (by decide) (by decide), one_mul],
        show (12 : ℕ) = 2 * 6 by decide, pow_mul, phase_pow 2]
      exact pow_mem (mem_adjoin_simple_self _ _) _
  have hindices : indices 9 ({(k, 9)} : Finset Row) = {k} := by
    rcases hk with rfl | rfl <;> decide
  have hcount := card_mul_degree (show 2 ≤ 2 by decide) (show 0 < 9 by decide) hindices hfield
  have htot : (9 / Nat.gcd 9 k).totient = 6 := by
    rcases hk with rfl | rfl <;> decide
  rw [quadratic, htot, card_singleton E (by decide) (by decide) hindices,
    adjoin.finrank hi] at hcount
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) (monic_X_pow_sub_C _ (by decide))
  · apply minpoly.dvd
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero, ← phase_pow, ← pow_mul]
    change z ^ (k * 3) = (z ^ 3) ^ k
    rw [← pow_mul, Nat.mul_comm k]
  · rw [natDegree_X_pow_sub_C]
    omega

private theorem cubes_eq_iff (i j : ℕ) :
    root 2 9 i ^ 3 = root 2 9 j ^ 3 ↔ i % 3 = j % 3 := by
  rw [← phase_pow i, ← phase_pow j, ← pow_mul, ← pow_mul, phase_pow, phase_pow,
    ← root_mod (by decide) (by decide) (i * 3), ← root_mod (by decide) (by decide) (j * 3)]
  constructor
  · intro he
    have h := root_injOn (by decide : 2 ≤ 2) (by decide : 0 < 9)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) he
    omega
  · intro he
    congr 1
    omega

private theorem minpoly_eq_iff (j i : ℕ) (hj : j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5 ∨ j = 7 ∨ j = 8) :
    minpoly E (root 2 9 j) = minpoly E (root 2 9 i) ↔ j % 3 = i % 3 := by
  let k := j % 3
  have hk : k = 1 ∨ k = 2 := by
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hkj : k % 3 = j % 3 := by simp [k]
  have hi : IsIntegral E (root 2 9 k) := integral_root E (by decide) (by decide) k
  have heval (i : ℕ) : aeval (root 2 9 i) (minpoly E (root 2 9 k)) = 0 ↔
      root 2 9 i ^ 3 = root 2 9 k ^ 3 := by
    rw [phase_cubic _ hk, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero, ← phase_pow k,
      ← pow_mul]
    change root 2 9 i ^ 3 = (z ^ 3) ^ k ↔ root 2 9 i ^ 3 = z ^ (k * 3)
    rw [← pow_mul, Nat.mul_comm k]
  have hmin (i : ℕ) : minpoly E (root 2 9 k) = minpoly E (root 2 9 i) ↔
      k % 3 = i % 3 := by
    rw [eq_comm (a := k % 3), ← cubes_eq_iff, ← heval]
    refine ⟨fun he ↦ he.symm ▸ minpoly.aeval E (root 2 9 i), fun he ↦ ?_⟩
    exact minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) he (minpoly.monic hi)
  rw [← (hmin j).mpr hkj, hmin, hkj]

private theorem indices_primitive {T : Finset Row} (hT : T ⊆ menu) {j : ℕ}
    (hj : j ∈ indices 9 T) : j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5 ∨ j = 7 ∨ j = 8 := by
  obtain ⟨s, hs, n, hn, rfl⟩ := by
    simpa only [indices, Finset.mem_biUnion, Finset.mem_image] using hj
  have hrow : s = (1, 9) ∨ s = (2, 9) ∨ s = (4, 9) ∨ s = (5, 9) ∨ s = (7, 9) ∨ s = (8, 9) := by
    simpa [menu, first, second, or_assoc, or_left_comm, or_comm] using hT hs
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (have hn0 : n = 0 := by simpa [phasePeriod] using hn
     subst n
     decide)

private def closure (T : Finset Row) : Finset ℕ :=
  (Finset.range 9).filter fun i ↦ ∃ j ∈ indices 9 T, j % 3 = i % 3

private theorem orbitSet_eq_closure {T : Finset Row} (hT : T ⊆ menu) :
    orbitSet E 2 9 T = closure T := by
  ext i
  simp only [mem_orbitSet, closure, Finset.mem_filter, Finset.mem_range]
  exact and_congr_right fun _ ↦ exists_congr fun j ↦ and_congr_right fun hj ↦
    minpoly_eq_iff j i (indices_primitive hT hj)

private def computedMax (D : ℕ) : ℕ :=
  (menu.powerset.filter fun T ↦ (closure T).card < 9 ∧ 2 ^ (closure T).card ≤ D).sup Finset.card

private theorem computedMax_eq (D : ℕ) : maxAgreement E 2 9 D menu = computedMax D := by
  classical
  unfold maxAgreement computedMax
  congr 1
  exact Finset.filter_congr fun T hT ↦ by
    rw [Blind, orbitSet_eq_closure (Finset.mem_powerset.mp hT)]

/-- The same six rows have minimum distance six at degree seven and three at degree eight. -/
theorem distances : distance E 2 9 7 menu = 6 ∧ distance E 2 9 8 menu = 3 := by
  simp only [distance, computedMax_eq]
  decide

/-- Two sets of three survivors give different recovery results at the same degree cap. -/
theorem erasure_control : first ⊆ menu ∧ mixed ⊆ menu ∧ first.card = 3 ∧ mixed.card = 3 ∧
    Blind E 2 9 8 first ∧ ¬ Blind E 2 9 8 mixed := by
  have hfirst : first ⊆ menu := by decide
  have hmixed : mixed ⊆ menu := by decide
  refine ⟨hfirst, hmixed, by decide, by decide, ?_, ?_⟩
  · rw [Blind, orbitSet_eq_closure hfirst]
    decide
  · rw [Blind, orbitSet_eq_closure hmixed]
    decide

theorem good_menu : ∀ s ∈ menu, 0 < s.2 ∧ Good 2 (s.2 / Nat.gcd 9 s.2) := by
  intro s hs
  have hd : s.2 = 9 := by
    have h : ∀ s ∈ menu, (s : Row).2 = 9 := by decide
    exact h s hs
  simp only [hd, Nat.gcd_self, Nat.reduceDiv, Nat.zero_lt_succ, true_and, Good]
  exact fun _ hq hdiv ↦ (hq.not_dvd_one hdiv).elim

end TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.RepeatFibreSystems
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Recovery on the repeated-weight level
-/

@[expose] public section

namespace TDCSG.Physics.RepeatFibre

open SingleRepeat TorsionSigned MixtureRecovery
open Tetrahedron (Colour)
open Fintype

/-- The three entries have common gcd one and their product is neither zero nor a unit. -/
def PrimitiveNontrivial (x y z : ℤ) : Prop :=
  (x.natAbs.gcd y.natAbs).gcd z.natAbs = 1 ∧
    x * y * z ≠ 0 ∧ x * y * z ≠ 1 ∧ x * y * z ≠ -1

/-- The exponent-seventeen specialization of Darmon and Merel's progression theorem. -/
def ProgressionTheorem : Prop :=
  ∀ x y z : ℤ, x ^ 17 + y ^ 17 = 2 * z ^ 17 → ¬ PrimitiveNontrivial x y z

/-- The exponent-seventeen specialization of Darmon and Merel's square theorem. -/
def SquareTheorem : Prop :=
  ∀ x y z : ℤ, x ^ 17 + y ^ 17 = z ^ 2 → ¬ PrimitiveNontrivial x y z

/-- The first norm system gives a primitive nontrivial progression whenever
its two pure powers differ. -/
theorem progression_of_solution {x y z : ℤ} {B : ℕ} (h : Solution 2 3 x y z B) (hxy : x ≠ y) :
    x ^ 17 + y ^ 17 = 2 * z ^ 17 ∧ PrimitiveNontrivial x y z := by
  obtain ⟨hx, hy, hz, _, hcop, hsum, _⟩ := h
  norm_num at hsum
  have habs : (x * y * z).natAbs ≠ 1 := by
    rw [Int.natAbs_mul, Int.natAbs_mul]
    intro h
    have hxy' := Nat.eq_one_of_mul_eq_one_right h
    have hxa := Nat.eq_one_of_mul_eq_one_right hxy'
    have hya := Nat.eq_one_of_mul_eq_one_left hxy'
    have hyx : y = -x := by omega
    rw [hyx, (show Odd (17 : ℕ) by decide).neg_pow] at hsum
    have he : z ^ 17 = 0 := by omega
    exact hz (eq_zero_of_pow_eq_zero he)
  refine ⟨hsum, by simp [hcop.gcd_eq_one], mul_ne_zero (mul_ne_zero hx hy) hz, ?_, ?_⟩
  · intro h
    exact habs (by simp [h])
  · intro h
    exact habs (by simp [h])

private theorem coprime_of_norm_pow {x y : ℤ} {B : ℕ}
    (hcop : x.natAbs.Coprime y.natAbs)
    (hnorm : x ^ 34 + x ^ 17 * y ^ 17 + y ^ 34 = (B : ℤ) ^ 17) :
    (x * y).natAbs.Coprime B := by
  by_contra h
  obtain ⟨p, hp, hpdiv, hpB⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  let : Fact p.Prime := ⟨hp⟩
  have hB : (B : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpB
  have hxy : (x : ZMod p) * y = 0 := by
    rw [← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natCast_dvd.mpr hpdiv
  have hh : (x : ZMod p) ^ 34 + (x : ZMod p) ^ 17 * (y : ZMod p) ^ 17 + (y : ZMod p) ^ 34 =
      (B : ZMod p) ^ 17 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using
      congrArg (fun i : ℤ => (i : ZMod p)) hnorm
  have hb (x : ℤ) (hx : (x : ZMod p) = 0) : p ∣ x.natAbs :=
    Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx)
  rcases mul_eq_zero.mp hxy with hzero | hzero
  · have hy : (y : ZMod p) = 0 := by simpa [hzero, hB] using hh
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hb _ hzero, hb _ hy⟩) hcop
  · have hx : (x : ZMod p) = 0 := by simpa [hzero, hB] using hh
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hb _ hx, hb _ hzero⟩) hcop

/-- Squaring the sum converts the second norm system to a primitive
nontrivial sum of two seventeenth powers equal to a square. -/
theorem square_of_solution {x y z : ℤ} {B : ℕ} (h : Solution 4374 1 x y z B) :
    (x * y) ^ 17 + (B : ℤ) ^ 17 = (4374 * z ^ 17) ^ 2 ∧
      PrimitiveNontrivial (x * y) B (4374 * z ^ 17) := by
  obtain ⟨hx, hy, hz, hB, hcop, hsum, hnorm⟩ := h
  norm_num at hsum hnorm
  have hg := coprime_of_norm_pow hcop hnorm
  have hz' : (4374 : ℤ) * z ^ 17 ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ hz)
  have habs : (x * y * (B : ℤ) * (4374 * z ^ 17)).natAbs ≠ 1 := by
    rw [Int.natAbs_mul, Int.natAbs_mul (4374 : ℤ)]
    intro he
    have hf := Nat.eq_one_of_mul_eq_one_left he
    have := Nat.eq_one_of_mul_eq_one_right hf
    norm_num at this
  refine ⟨?_, ?_, mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) (by exact_mod_cast hB)) hz', ?_, ?_⟩
  · rw [← hsum, mul_pow, ← hnorm]
    ring
  · simp [hg.gcd_eq_one]
  · intro he
    exact habs (by simp [he])
  · intro he
    exact habs (by simp [he])

/-- Given the two exponent-seventeen results, the only positive primitive
direction on the reference level is the repeated pair. -/
theorem direction_eq_of_theorems (hprogression : ProgressionTheorem) (hsquare : SquareTheorem)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (h : OnLevel a b) :
    a = 1 ∧ b = 1 := by
  rcases systems_of_onLevel ha hb hab h with hh | ⟨x, y, z, B, hs, hxy⟩ | ⟨x, y, z, B, hs⟩
  · exact hh
  · obtain ⟨he, hpr⟩ := progression_of_solution hs hxy
    exact (hprogression x y z he hpr).elim
  · obtain ⟨he, hpr⟩ := square_of_solution hs
    exact (hsquare _ _ _ he hpr).elim

/-- The zero-total reference triple whose row and column weights coincide. -/
def reference : Colour → ℚ := weights 1 1 1

@[simp]
theorem invariant_reference : invariant reference = -192 := by
  norm_num [reference, invariant_weights, form, product, SingleRepeat.norm]

@[simp]
theorem total_reference : total reference = 0 := total_weights _ _ _

theorem triple_reference_ne_zero : triple reference ≠ 0 := by
  norm_num [reference, triple, weights]

private theorem scaled_reference_of_invariant {s : ℚ}
    (h : invariant (weights 1 1 s) = -192) : s = 1 := by
  apply (show Odd (17 : ℕ) by decide).pow_injective
  norm_num [invariant_weights, form, product, SingleRepeat.norm] at h ⊢
  linarith

private theorem weights_onLevel {w : Colour → ℚ} (hw : total w = 0)
    (hi : invariant w = -192) :
    ∃ (a b : ℕ) (s : ℚ), 0 < a ∧ 0 < b ∧ a.Coprime b ∧
      SameWeights (weights a b s) w ∧ invariant (weights a b s) = -192 ∧ OnLevel a b := by
  have hp : triple w ≠ 0 := by
    intro h
    simp [invariant, h] at hi
  obtain ⟨a, b, s, ha, hb, hab, hs, hsw⟩ := primitive_representation w hw hp
  have hsw' := (sameWeights_iff _ _).mp hsw
  have hk : invariant (weights a b s) = -192 := by
    simpa only [invariant, hsw'.2.1, hsw'.2.2] using hi
  have hpow : (form a b : ℚ) = 96 * s⁻¹ ^ 17 := by
    rw [invariant_weights] at hk
    rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hs)]
    linear_combination -hk / 2
  exact ⟨a, b, s, ha, hb, hab, hsw, hk, s⁻¹, inv_ne_zero hs, hpow⟩

private theorem eq_reference_of_direction {w : Colour → ℚ} {s : ℚ}
    (hsw : SameWeights (weights 1 1 s) w) (hk : invariant (weights 1 1 s) = -192) :
    SameWeights w reference := by
  obtain rfl := scaled_reference_of_invariant hk
  obtain ⟨ht, he, hp⟩ := (sameWeights_iff _ _).mp hsw
  exact (sameWeights_iff _ _).mpr ⟨ht.symm, he.symm, hp.symm⟩

/-- The two primitive integer systems left after the modular obstruction. -/
def Residual : Prop :=
  (∃ x y z : ℤ, ∃ B : ℕ, Solution 2 3 x y z B ∧ x ≠ y) ∨
    ∃ x y z : ℤ, ∃ B : ℕ, Solution 4374 1 x y z B

/-- A genuinely different rational triple at the reference level supplies
a nonzero primitive solution of one of the two systems. -/
theorem residual_of_collision {w : Colour → ℚ} (hw : total w = 0)
    (hi : invariant w = -192) (hne : ¬ SameWeights w reference) : Residual := by
  obtain ⟨a, b, s, ha, hb, hab, hsw, hk, hL⟩ := weights_onLevel hw hi
  rcases systems_of_onLevel ha hb hab hL with ⟨rfl, rfl⟩ | h
  · exact (hne (eq_reference_of_direction hsw hk)).elim
  · exact h

/-- An equal invariant on the reference level forces equality of unordered
rational weights under the two stated exponent-seventeen results. -/
theorem sameWeights_of_theorems (hprogression : ProgressionTheorem) (hsquare : SquareTheorem)
    {w : Colour → ℚ} (hw : total w = 0) (hi : invariant w = -192) :
    SameWeights w reference := by
  obtain ⟨a, b, s, ha, hb, hab, hsw, hk, hL⟩ := weights_onLevel hw hi
  obtain ⟨rfl, rfl⟩ := direction_eq_of_theorems hprogression hsquare ha hb hab hL
  exact eq_reference_of_direction hsw hk

/-- The same conditional recovery uses the actual normalized tensor gaps
through degree seventeen. -/
theorem all_gaps_iff_sameWeights (hprogression : ProgressionTheorem) (hsquare : SquareTheorem)
    (H : Type*) [Fintype H] [Nonempty H] {w : Colour → ℚ} (hw : total w = 0) :
    (∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E],
      card E ≤ 17 → ∀ g : E → V × V, gap g H w = gap g H reference) ↔
      SameWeights w reference := by
  rw [all_gaps_iff H w reference hw total_reference, invariant_reference]
  refine ⟨sameWeights_of_theorems hprogression hsquare hw, ?_⟩
  intro h
  obtain ⟨_, he, hp⟩ := (sameWeights_iff _ _).mp h
  rw [invariant, he, hp, ← invariant, invariant_reference]


private theorem powers_distinct_from_weighted {M : ℕ} (hM : (M : ZMod 2) = 0)
    {x y z : ℤ} (hc : x.natAbs.Coprime y.natAbs)
    (hs : x ^ 17 + y ^ 17 = (M : ℤ) * z ^ 17) :
    x ^ 17 ≠ -((M : ℤ) * z ^ 17) ∧ y ^ 17 ≠ -((M : ℤ) * z ^ 17) := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hsum : (x : ZMod 2) ^ 17 + (y : ZMod 2) ^ 17 = 0 := by
    simpa [hM] using congrArg (fun i : ℤ => (i : ZMod 2)) hs
  have hd (u : ℤ) (h : (u : ZMod 2) = 0) : 2 ∣ u.natAbs :=
    Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hzero (u : ℤ) (h : u ^ 17 = -((M : ℤ) * z ^ 17)) : (u : ZMod 2) = 0 := by
    have h' : (u : ZMod 2) ^ 17 = 0 := by
      simpa [hM] using congrArg (fun i : ℤ => (i : ZMod 2)) h
    exact eq_zero_of_pow_eq_zero h'
  constructor
  · intro h
    have hx := hzero x h
    have hy : (y : ZMod 2) = 0 := by simpa [hx] using hsum
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, by decide, hd _ hx, hd _ hy⟩) hc
  · intro h
    have hy := hzero y h
    have hx : (x : ZMod 2) = 0 := by simpa [hy] using hsum
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, by decide, hd _ hx, hd _ hy⟩) hc

private theorem exists_collision_of_solution {M C k B : ℕ} {x y z : ℤ}
    (h : Solution M C x y z B) (hM : (M : ZMod 2) = 0)
    (hxy : x ≠ y) (hk : (M : ℚ) ^ 5 * C = 96 * (k : ℚ) ^ 17) (hk₀ : k ≠ 0) :
    ∃ w : Colour → ℚ, total w = 0 ∧ invariant w = -192 ∧ ¬ SameWeights w reference := by
  obtain ⟨hx, hy, hz, hB, hc, hs, hn⟩ := h
  have hsum : (x : ℚ) ^ 17 + (y : ℚ) ^ 17 = (M : ℚ) * (z : ℚ) ^ 17 := by exact_mod_cast hs
  have hnorm : (x : ℚ) ^ 34 + (x : ℚ) ^ 17 * (y : ℚ) ^ 17 + (y : ℚ) ^ 34 =
      (C : ℚ) * (B : ℚ) ^ 17 := by exact_mod_cast hn
  let A : ℚ := (x : ℚ) ^ 17
  let D : ℚ := (y : ℚ) ^ 17
  let T : ℚ := (M : ℚ) * (z : ℚ) ^ 17
  have hsum' : A + D = T := hsum
  have hnorm' : A ^ 2 + A * D + D ^ 2 = (C : ℚ) * (B : ℚ) ^ 17 := by
    simpa only [A, D, ← pow_mul] using hnorm
  let R : ℚ := ((x : ℚ) * y * z) ^ 5 * B
  let S : ℚ := (k : ℚ) * R
  have hS : S ≠ 0 := by
    unfold S R
    exact mul_ne_zero (by exact_mod_cast hk₀)
      (mul_ne_zero (pow_ne_zero _ (mul_ne_zero
        (mul_ne_zero (by exact_mod_cast hx) (by exact_mod_cast hy)) (by exact_mod_cast hz)))
        (by exact_mod_cast hB))
  let w : Colour → ℚ
    | .row => A / S
    | .column => D / S
    | .difference => -T / S
  have ht : total w = 0 := by
    change A / S + D / S + -T / S = 0
    rw [← add_div, ← add_div, hsum']
    simp
  have hprod : triple w = -(M : ℚ) * ((x : ℚ) * y * z) ^ 17 / S ^ 3 := by
    change A / S * (D / S) * (-T / S) = _
    unfold A D T
    ring
  have henergy : energy w = 2 * (C : ℚ) * (B : ℚ) ^ 17 / S ^ 2 := by
    change (A / S) ^ 2 + (D / S) ^ 2 + (-T / S) ^ 2 = _
    simp only [div_pow, ← add_div]
    congr 1
    rw [← hsum']
    linear_combination 2 * hnorm'
  have hi : invariant w = -192 := by
    rw [invariant, hprod, henergy]
    calc
      _ = -2 * ((M : ℚ) ^ 5 * C) * R ^ 17 / S ^ 17 := by unfold R; ring
      _ = -192 * S ^ 17 / S ^ 17 := by rw [hk]; dsimp [S]; rw [mul_pow]; ring
      _ = -192 := mul_div_cancel_right₀ _ (pow_ne_zero _ hS)
  obtain ⟨hxT, hyT⟩ := powers_distinct_from_weighted hM hc hs
  have hAD : A ≠ D := by
    intro he
    have he' : x ^ 17 = y ^ 17 := by dsimp [A, D] at he; exact_mod_cast he
    exact hxy ((show Odd (17 : ℕ) by decide).pow_injective he')
  have hAT : A ≠ -T := by
    intro he
    dsimp [A, T] at he
    exact hxT (by exact_mod_cast he)
  have hDT : D ≠ -T := by
    intro he
    dsimp [D, T] at he
    exact hyT (by exact_mod_cast he)
  have hinj : Function.Injective w := by
    intro a b he
    cases a <;> cases b
    all_goals first
      | rfl
      | simp only [w, div_left_inj₀ hS] at he
        first
          | exact (hAD he).elim | exact (hAD he.symm).elim
          | exact (hAT he).elim | exact (hAT he.symm).elim
          | exact (hDT he).elim | exact (hDT he.symm).elim
  refine ⟨w, ht, hi, ?_⟩
  rintro ⟨σ, hσ⟩
  have he : w (σ.symm .row) = w (σ.symm .column) := by
    simp [hσ, reference, weights]
  exact (by decide : Tetrahedron.Colour.row ≠ Tetrahedron.Colour.column)
    (σ.symm.injective (hinj he))

private theorem second_inputs_ne {x y z : ℤ} {B : ℕ} (h : Solution 4374 1 x y z B) :
    x ≠ y := by
  rintro rfl
  obtain ⟨_, _, _, _, hcop, _, hn⟩ := h
  have hx : x.natAbs = 1 := by simpa [Nat.Coprime] using hcop
  have hxy : x = 1 ∨ x = -1 := by omega
  have hf : B ^ 17 = 3 := by
    have hi : (B : ℤ) ^ 17 = 3 := by
      rcases hxy with rfl | rfl <;> norm_num at hn <;> exact hn.symm
    exact_mod_cast hi
  have he := congrArg (fun n : ℕ => n.factorization 3) hf
  simp [(show Nat.Prime 3 by decide).factorization, Nat.factorization_pow] at he

/-- The exact remaining collision criterion in terms of the two signed
integer systems. -/
theorem collision_iff_residual :
    (∃ w : Colour → ℚ, total w = 0 ∧ invariant w = -192 ∧ ¬ SameWeights w reference) ↔
      Residual := by
  constructor
  · rintro ⟨w, hw, hi, hne⟩
    exact residual_of_collision hw hi hne
  · rintro (⟨x, y, z, B, h, hxy⟩ | ⟨x, y, z, B, h⟩)
    · exact exists_collision_of_solution (k := 1) h (by decide) hxy (by norm_num) one_ne_zero
    · exact exists_collision_of_solution (k := 9) h (by decide) (second_inputs_ne h)
        (by norm_num) (by decide)

/-- Equivalence between the surviving arithmetic systems and genuine ties
of all normalized graph contractions through degree seventeen. -/
theorem graph_collision_iff_residual (H : Type*) [Fintype H] [Nonempty H] :
    (∃ w : Colour → ℚ, total w = 0 ∧ ¬ SameWeights w reference ∧
      ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E],
        card E ≤ 17 → ∀ g : E → V × V, gap g H w = gap g H reference) ↔ Residual := by
  rw [← collision_iff_residual]
  constructor
  · rintro ⟨w, hw, hne, hg⟩
    refine ⟨w, hw, ?_, hne⟩
    simpa only [invariant_reference] using (all_gaps_iff H w reference hw total_reference).mp hg
  · rintro ⟨w, hw, hi, hne⟩
    refine ⟨w, hw, hne, (all_gaps_iff H w reference hw total_reference).mpr ?_⟩
    simpa only [invariant_reference] using hi


/-- Under the two exponent-seventeen results, a different zero-total triple
is separated from the repeated triple at graph degree seventeen. -/
theorem separates_reference_iff (hprogression : ProgressionTheorem) (hsquare : SquareTheorem)
    (H : Type*) [Fintype H] [Nonempty H] {w : Colour → ℚ} (hw : total w = 0) (n : ℕ) :
    (∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E),
      card E ≤ n ∧ ∃ g : E → V × V, gap g H reference ≠ gap g H w) ↔
      17 ≤ n ∧ ¬ SameWeights reference w := by
  have hiff : SameWeights reference w ↔ invariant reference = invariant w := by
    constructor
    · intro h
      obtain ⟨_, he, hp⟩ := (sameWeights_iff _ _).mp h
      simp only [invariant, he, hp]
    · intro h
      have hsame := sameWeights_of_theorems hprogression hsquare hw
        (h.symm.trans invariant_reference)
      obtain ⟨ht, he, hp⟩ := (sameWeights_iff _ _).mp hsame
      exact (sameWeights_iff _ _).mpr ⟨ht.symm, he.symm, hp.symm⟩
  rw [separates_weights_iff H reference w total_reference hw triple_reference_ne_zero]
  constructor
  · rintro (⟨hn, hne⟩ | ⟨hn, hne⟩)
    · exact ⟨hn, fun h => hne (hiff.mp h)⟩
    · exact ⟨by omega, hne⟩
  · rintro ⟨hn, hne⟩
    exact Or.inl ⟨hn, fun h => hne (hiff.mpr h)⟩

end TDCSG.Physics.RepeatFibre

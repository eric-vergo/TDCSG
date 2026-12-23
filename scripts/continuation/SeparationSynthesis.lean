/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Continuation
import TDCSG.Physics.HingeFrames
import TDCSG.Physics.LiftCost
import TDCSG.Physics.MixtureRecovery
import TDCSG.Physics.OrbitAttainment
import TDCSG.Physics.QutritPerfect
import TDCSG.Physics.SingleSwapExamples
import TDCSG.Smoothing.DriftTwoSharp

/-! # Public checks of the separation results -/

namespace SeparationChecks

open TDCSG TDCSG.CriticalRadius TDCSG.CriticalRadius.Sturmian TDCSG.Continuation
open ExceptionalReading OpeningSynthesis SeparationSynthesis
open TDCSG.Walls TDCSG.Walls.FiniteCut TDCSG.Five TDCSG.Physics
open Filter (atTop)

local notation "μ" => SpellingReduction.multiplicity

-- An order pair with this exact level may have either count, even with known degree.
example : Nat.lcm 25 5 = Nat.lcm 25 25 ∧ μ 25 5 = 1 ∧ μ 25 25 = 5 := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [SpellingReduction.multiplicity_prime_power (k := 1)
      (by decide : Nat.Prime 5) (by decide)]
    decide
  · rw [SpellingReduction.multiplicity_prime_power (k := 1)
      (by decide : Nat.Prime 5) (by decide)]
    decide

-- Count one at a level with two prime divisors, even though neither order may be one.
example : ∃ m n : ℕ, 1 < m ∧ 1 < n ∧ m.lcm n = 77 ∧ μ m n = 1 :=
  (multiplicity_level_iff (by decide : 1 < 77)).mpr (one_dvd _)

-- A nontrivial count and an arbitrarily large field with the level-five reading.
example (B : ℕ) :
    ∃ m n : ℕ, 1 < m ∧ 1 < n ∧ principal (m.lcm n) (2 / 3) = principal 5 (2 / 3) ∧
      μ m n = 25 ∧ B < Module.finrank ℚ (cyclotomicField (m.lcm n)) := by
  have hs : Nat.primeFactors 25 ⊆ Nat.primeFactors 5 :=
    (Nat.primeFactors_pow 5 (by decide : 2 ≠ 0)).subset
  simpa using exists_high_degree (r := 2 / 3) (by decide) (by norm_num) (by norm_num)
    (by decide) hs B

example : ¬ ∃ m n : ℕ, 1 < m ∧ 1 < n ∧
    principal (m.lcm n) (1 / 2) = principal 5 (1 / 2) ∧ μ m n = 7 := by
  rintro ⟨m, n, hm, hn, he, hd⟩
  have hs := ((multiplicity_reading_iff (l := 5) (d := 7) (r := 1 / 2)
    (by decide) (by norm_num) (by norm_num)).mp ⟨m, n, hm, hn, by simpa using he, hd⟩).2
  have hf := hs (Nat.mem_primeFactors.mpr
    ⟨(by decide : Nat.Prime 7), dvd_refl _, by decide⟩)
  exact (by decide : ¬ 7 ∣ 5) (Nat.mem_primeFactors.mp hf).2.1

/-- The two exceptional weights at levels 105 and 22 compare these order pairs.
Even the exact residue counts agree. -/
theorem two_weight_orders (B : ℝ) :
    Nat.lcm 15 7 = 105 ∧ Nat.lcm 2 11 = 22 ∧
    μ 15 7 = 1 ∧ μ 2 11 = 1 ∧ GoldenTwoRims 15 7 B ∧ ¬ GoldenTwoRims 2 11 B := by
  have aux {m n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
      (hd : p ∣ m.lcm n) (he : q ∣ m.lcm n) (hl : 1 < m.lcm n) : μ m n = m.gcd n :=
    SpellingReduction.multiplicity_of_not_prime_power hl fun h ↦
      hne ((isPrimePow_iff_unique_prime_dvd.mp h).unique ⟨hp, hd⟩ ⟨hq, he⟩)
  rw [aux (m := 15) (n := 7) (by decide : Nat.Prime 3) (by decide : Nat.Prime 7)
      (by decide) (by decide) (by decide) (by decide),
    aux (m := 2) (n := 11) (by decide : Nat.Prime 2) (by decide : Nat.Prime 11)
      (by decide) (by decide) (by decide) (by decide),
    goldenTwoRims_iff (by decide) (by decide), goldenTwoRims_iff (by decide) (by decide)]
  decide

-- Three coincident readings with the same positive count and opposite contact tests.
example : ∃ m n u v : ℕ, μ m n = 7 ∧ μ u v = 7 ∧ GoldenTwoRims m n 100 ∧
    ¬ GoldenTwoRims u v 100 ∧ ∃ z : Fin 3 → ℝ, StrictAnti z ∧
      ∀ i, z i ∈ Set.Ioo (99 / 100) 1 ∧ principal (m.lcm n) (z i) = principal (u.lcm v) (z i) := by
  obtain ⟨m, n, u, v, _, _, _, _, h₁, h₂, hg, z, ha, hz⟩ :=
    (contrast_iff 7 7 3 (a := 99 / 100) (by constructor <;> norm_num)).mpr (by decide)
  exact ⟨m, n, u, v, h₁, h₂, (hg 100).1, (hg 100).2, z, ha, fun i ↦
    ⟨(hz i).1, (hz i).2.1⟩⟩

-- A count divisible by five already forces the positive test.
example {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (he : μ m n = 5) (B : ℝ) :
    GoldenTwoRims m n B :=
  (goldenTwoRims_iff hm hn B).mpr (he ▸ multiplicity_dvd_level hm hn)

example (h : ℂ) (hh : ‖h‖ ≤ 1 / 1000) :
    let p := PinGerm.y + h
    let t := seedThreshold 5 p
    ¬ Within 5 t p 0 39 ∧ Within 5 t p 0 40 ∧ ¬ Fence 5 t 0 p := by
  obtain ⟨_, hN, hr⟩ := pin_barrier hh (z := 0) (by norm_num)
  exact ⟨mt (hN 39).mp (by decide), (hN 40).mpr le_rfl, hr⟩

example (h : ℂ) (hh : ‖h‖ ≤ 1 / 1000) :
    let p := PinGerm.y + h
    (disks 5).endpoint p (zeta ^ 4 * h) = ENNReal.ofReal (seedThreshold 5 p) := by
  have hz : ‖zeta ^ 4 * h‖ ≤ 1 / 16 := by
    simpa [norm_mul, norm_zeta] using hh.trans (by norm_num : (1 : ℝ) / 1000 ≤ 1 / 16)
  obtain ⟨he, _, hcost⟩ := pin_access hh hz
  exact hcost.mpr (he.mpr ⟨[], rfl⟩)

-- Twice a unit step is covered by the same uniform theorem.
example : ∀ᶠ k : ℕ in atTop, UniformEntry k 2 ∧ UniformShift 4 k 2 := by
  filter_upwards [uniform_cyclotomic 4] with k hk
  have h₂ : (2 : ℂ) ∈ Algebra.adjoin ℤ (Singleton.singleton zeta : Set ℂ) := by
    simp
  exact ⟨hk.1 2 h₂ (by norm_num), hk.2 2 h₂⟩

open Tetrahedron TorsionSigned MixtureRecovery
open Matrix SurplusMemory.JointTail HingeSpin SharedClock PairedLoss Smoothing.DriftBands
open scoped Matrix ComplexOrder

-- Vanishing base readings for zero total do not prevent three-gap recovery.
example (w z : Colour → ℚ) (hw : triple w ≠ 0) (ht : total w = 0)
    (he : readings Unit w = readings Unit z) : (readings Unit w).1 = 0 ∧ SameWeights w z :=
  ⟨by rw [readings_eq, ht, mul_zero], (readings_iff w z Unit hw).mp he⟩

-- Either perfect cut excludes unhalved error one at the other.
example (V : Matrix (Bool × Bool × Bool) (Fin 3) ℂ) (hV : Vᴴ * V = 1)
    (σ τ : Matrix Bool Bool ℂ) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hs : σ.trace = 1) (ht : τ.trace = 1) (he : err V hσ = 0) : 1 < err (other V) hτ := by
  have h := qutrit_perfect_other hV (by simp) (by simp) (by simp) (by simp) hσ hτ hs ht he
  have h₅ : 2 < Real.sqrt 5 := by norm_num [Real.lt_sqrt]
  linarith

example : orbitBound Examples.lost Examples.reflect = 9 ∧
    orbitBound Examples.lost SingleSwap.unswap = 10 := by decide

example : Nat.card (register43.RegisteredLifts (register43.turn true)) = 64 ∧
    Nat.card LiftCost.Code = 32 := by
  rw [register43.card_registeredLifts (register43.turn_mem_positionGroup true), Nat.card_fin]
  decide

example : (LiftCost.spectrum false).sum = 3840 ∧ (LiftCost.spectrum true).sum = 3840 := by
  rw [LiftCost.blocks_spectrum, LiftCost.turns_spectrum]
  decide

example (r : ℕ) (hr : r ≤ 19) : ¬ Merger r 40 :=
  mt (merger_forty_iff (by omega : r ≤ 40)).mp (by omega)

#print axioms multiplicity_dvd_diagonal
#print axioms multiplicity_level_iff
#print axioms multiplicity_dvd_level
#print axioms principal_iff
#print axioms exists_high_degree
#print axioms multiplicity_reading_iff
#print axioms degree_eq_iff
#print axioms pin_barrier
#print axioms pin_suprema
#print axioms pin_access
#print axioms uniform_cyclotomic
#print axioms uniform_penrose
#print axioms conflict
#print axioms golden_contrast
#print axioms alternating_with
#print axioms unbounded_with
#print axioms contrast_with
#print axioms contrast_iff
#print axioms SpellingReduction.ncard_residues
#print axioms SpellingReduction.Shortest.length_lt_exact
#print axioms goldenTwoRims_iff
#print axioms two_weight_orders
#print axioms readings_iff
#print axioms qutrit_perfect_isLeast
#print axioms flagAttainable_iff_le_orbitBound
#print axioms Register.card_registeredLifts
#print axioms DoubleJoint.round_phase_sq
#print axioms LiftCost.bays
#print axioms LiftCost.single_word_iff
#print axioms merger_forty_iff
#print axioms twenty_deletion_witness

end SeparationChecks

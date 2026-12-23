/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Tensor

open TDCSG TDCSG.Tensor TDCSG.Supercritical
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Tensor.Laminar (Recovery)
open TDCSG.Tensor.Laminar.CrossingExample (reading)

namespace CutDiscrepancyChecks

variable {m : ℕ}

/-- At zero copies the empty word is realized, so the cardinality bound needs positivity. -/
theorem zero (z : Fin 0 × Site → ℂ) :
    ∃ v, Realizable z v ∧ ¬ ∃ k : Fin (2 * 0), v = walk (consecutive 0) v k := by
  refine ⟨fun _ ↦ false, ⟨0, 0, fun _ ↦ false, ?_⟩, by simp⟩
  ext x
  exact Fin.elim0 x.1

/-- The universal estimate is sharp even if all the sites must be distinct
and taken from one predetermined orbit. -/
theorem on_orbit (hm : 0 < m) (seed : ℂ) (hs : seed ∈ closedUnion (necklaceRadius 5)) (ρ : ℝ) :
    (∀ z : Fin m × Site → ℂ, Function.Injective z →
      (∀ p, z p ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) seed) →
      Recovery (target m) term (physical z) ρ) ↔
    ρ ≤ if m % 2 = 0 then 1 / 4 else 1 / 2 := by
  constructor
  · intro h
    obtain ⟨z, hi, ho, -, -, -, hz⟩ := exists_sharp_orbit hm seed hs
    exact (hz ρ).mp (h z hi ho)
  · exact fun h z _ _ ↦ (universal_recovery_iff hm ρ).mpr h z

theorem parity (ρ : ℝ) :
    ((∀ z : Fin 4 × Site → ℂ, Recovery (target 4) term (physical z) ρ) ↔ ρ ≤ 1 / 4) ∧
    ((∀ z : Fin 5 × Site → ℂ, Recovery (target 5) term (physical z) ρ) ↔ ρ ≤ 1 / 2) := by
  rw [universal_recovery_iff (by decide), universal_recovery_iff (by decide)]
  norm_num

theorem five (ρ : ℝ) (r : ℕ) :
    ((∀ z : Fin 5 × Site → ℂ, ∃ w : Word 5, ∀ p : Admissible z,
      ρ * reading (target 5) (physical z p) ≤ reading (term w) (physical z p)) ↔
      ρ ≤ 1 / 64) ∧
    ((∀ z : Fin 5 × Site → ℂ, ∃ w : Word 5, ∀ p : Admissible z,
      r ≤ reading (term w) (physical z p)) ↔ r ≤ 16) := by
  rw [universal_raw_iff (by decide), universal_rank_floor_iff (by decide)]
  norm_num

/-- Two copies preclude any improvement of the general discrete estimate. -/
theorem two :
    ¬ ∃ w : Word 2, ∀ i : Fin 4, 1 ≤ mismatches w (Tiling.PatternSynthesis.row i) := by
  rw [maximin_iff (m := 2) (by decide)]
  decide

/-- Distinct real sites, one positive and one negative per pair. -/
noncomputable def line (p : Fin m × Site) : ℂ :=
  let a := (2 : ℂ) * p.1.val + (if p.2.1 then 2 else 1)
  if p.2.2 then -a else a

theorem line_injective : Function.Injective (@line m) := by
  rintro ⟨i, a, b⟩ ⟨j, c, d⟩ h
  have he := congrArg Complex.re h
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [line] at he ⊢ <;> norm_cast at he <;> omega

theorem line_realizable (v : Word m) :
    Realizable line v ↔ v = fun _ ↦ false := by
  constructor
  · rintro ⟨θ, t, b, hb⟩
    funext j
    have h (a c : Bool) : t < proj θ (line (j, a, c)) ↔ c = ((a && v j) ^^ b j) := by
      change (j, a, c) ∈ above line θ t ↔ _
      rw [hb, mem_oriented]
    by_contra hn
    have hv := Bool.eq_true_of_not_eq_false hn
    have h₀ := h false false
    have h₁ := h false true
    have h₂ := h true false
    have h₃ := h true true
    cases hc : b j <;> simp [hc, hv, line, proj] at h₀ h₁ h₂ h₃ <;>
      nlinarith [show 0 ≤ (j.val : ℝ) by positivity]
  · rintro rfl
    refine ⟨0, 0, fun _ ↦ false, ?_⟩
    ext ⟨j, a, c⟩
    change 0 < proj 0 (line (j, a, c)) ↔ _
    rw [mem_oriented]
    cases c <;> cases a <;> simp [line, proj] <;> linarith [show 0 ≤ (j.val : ℝ) by positivity]

/-- A nonempty menu can let one term retain the entire rank. -/
theorem line_full_rank (hm : 0 < m) :
    Function.Injective (@line m) ∧ Nonempty (Admissible (@line m)) ∧
      (∀ p : Admissible (@line m),
        reading (term (fun _ ↦ true)) (physical line p) = reading (target m) (physical line p)) ∧
      ∃ w : Word m, ∀ p : Admissible (@line m),
        4 ^ ((m - 1) / 2) < reading (term w) (physical line p) := by
  refine ⟨line_injective, ?_, ?_, (improvement_iff _).mpr ?_⟩
  · obtain ⟨θ, t, b, hb⟩ := (line_realizable (m := m) _).mpr rfl
    exact ⟨⟨(θ, t), _, b, hb⟩⟩
  · intro p
    obtain ⟨v, b, hb⟩ := p.property
    obtain rfl := (line_realizable v).mp ⟨_, _, b, hb⟩
    rw [physical, hb, (ranks _ b).2, (ranks _ b).1]
    simp [mismatches]
  · intro h
    obtain ⟨v, hv, hd⟩ := h (fun _ ↦ true)
    rw [(line_realizable _).mp hv] at hd
    simp [mismatches] at hd
    omega

end CutDiscrepancyChecks

#print axioms exists_balanced_word
#print axioms walk_floor
#print axioms exists_covering_walk
#print axioms card_realizable_le
#print axioms exists_far_word
#print axioms improvement_iff
#print axioms ExactMenu.universal_iff
#print axioms exists_sharp_orbit
#print axioms universal_rank_floor_iff
#print axioms universal_raw_iff
#print axioms universal_recovery_iff
#print axioms CutDiscrepancyChecks.zero
#print axioms CutDiscrepancyChecks.on_orbit
#print axioms CutDiscrepancyChecks.parity
#print axioms CutDiscrepancyChecks.five
#print axioms CutDiscrepancyChecks.two
#print axioms CutDiscrepancyChecks.line_injective
#print axioms CutDiscrepancyChecks.line_realizable
#print axioms CutDiscrepancyChecks.line_full_rank

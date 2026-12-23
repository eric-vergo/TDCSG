/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Tensor

open TDCSG TDCSG.Tensor TDCSG.Supercritical
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Tensor.CrossingPower.SeparatedMasks (alternating prefixWord)
open TDCSG.Tensor.Laminar (Recovery)
open TDCSG.Tensor.Laminar.CrossingExample (reading)
open TDCSG.Tiling.PatternSynthesis (row)

namespace CutSynthesisRankChecks

variable {m : ℕ} {z : Fin m × Site → ℂ}

/-- Choose two actual lines for the requested bit before seeing the summand. -/
theorem bit_readout (hz : ExactMenu z) (j : Fin m) :
    ∃ p q : Admissible z, ∀ w : Word m,
      reading (term w) (physical z p) < reading (term w) (physical z q) ↔ w j = false := by
  have hr := (forall_row_iff (Nat.zero_le _ |>.trans_lt j.isLt) (Realizable z)).mp
    (fun i ↦ (hz _).mpr ⟨i, rfl⟩)
  have hpref (k : Fin (m + 1)) : ∃ p : Admissible z, ∀ w : Word m,
      reading (term w) (physical z p) = reading (term w) (mask (prefixWord k)) := by
    obtain ⟨θ, t, b, hb⟩ := (hr k).1
    refine ⟨⟨(θ, t), _, _, hb⟩, fun w ↦ ?_⟩
    change reading (term w) (above z θ t) = _
    rw [hb, term, rank_oriented]
  obtain ⟨p, hp⟩ := hpref j.castSucc
  obtain ⟨q, hq⟩ := hpref j.succ
  refine ⟨p, q, fun w ↦ ?_⟩
  rw [hp, hq, SeparatedMasks.term_rank_prefix_lt_iff]

/-- Flipping only the second copy changes the site set while preserving all product ranks. -/
theorem local_flip (T : Fin 2 → (Site → Bool) → ℂ) (v : Word 2) :
    oriented v ![false, true] ≠ mask v ∧
      reading (tensorProduct T) (oriented v ![false, true]) =
        reading (tensorProduct T) (mask v) := by
  refine ⟨fun h ↦ ?_, rank_oriented _ _ _⟩
  have hp : (1, false, false) ∈ mask v := rfl
  rw [← h] at hp
  simp at hp

/-- Strict witnesses allow both orientations of a physical line. The term ranks agree. -/
theorem physical_flip (hm : 0 < m) (hz : StableMenu z) :
    ∃ p q : Admissible z, physical z p ≠ physical z q ∧
      ∀ w : Word m, reading (term w) (physical z p) = reading (term w) (physical z q) := by
  obtain ⟨U, -, hu, -, hs⟩ := hz
  let i : Fin (2 * m) := ⟨0, by omega⟩
  obtain ⟨θ, t, b, hb⟩ := hs i
  have h := hb z hu
  have he : above z (θ + Real.pi) (-t) = (oriented (row i) b)ᶜ := by
    ext x
    have hx := h x
    simp only [above, Set.mem_ofPred_eq, Set.mem_compl_iff, proj,
      Real.sin_add_pi, Real.cos_add_pi] at *
    grind
  have hc : (oriented (row i) b)ᶜ = oriented (row i) (fun j ↦ !b j) := by
    ext ⟨j, a, c⟩
    rw [Set.mem_compl_iff, mem_oriented, mem_oriented]
    cases c <;> cases b j <;> cases (a && row i j) <;> decide
  let p : Admissible z := ⟨(θ, t), _, _, h.above_eq⟩
  let q : Admissible z := ⟨(θ + Real.pi, -t), _, _, he.trans hc⟩
  have hp : physical z p = oriented (row i) b := h.above_eq
  have hq : physical z q = (oriented (row i) b)ᶜ := he
  refine ⟨p, q, ?_⟩
  rw [hp, hq]
  refine ⟨fun e ↦ ?_, fun w ↦ (reading_compl _ _).symm⟩
  let j : Fin m := ⟨0, hm⟩
  have hx : (j, false, b j) ∈ oriented (row i) b := by simp
  exact (e ▸ hx : (j, false, b j) ∈ (oriented (row i) b)ᶜ) hx

/-- The first two sizes have no positive simultaneous mismatch floor. -/
theorem small (d : ℕ) :
    ((∃ w : Word 1, ∀ i : Fin 2, d ≤ mismatches w (row i)) ↔ d = 0) ∧
    ((∃ w : Word 2, ∀ i : Fin 4, d ≤ mismatches w (row i)) ↔ d = 0) := by
  constructor
  · exact (maximin_iff (m := 1) (by decide) d).trans (by omega)
  · exact (maximin_iff (m := 2) (by decide) d).trans (by omega)

/-- One and two copies attain the same sharp thresholds as independent masks. -/
theorem small_recovery {x : Fin 1 × Site → ℂ} {y : Fin 2 × Site → ℂ}
    (hx : ExactMenu x) (hy : ExactMenu y) (ρ : ℝ) :
    (Recovery (target 1) term (physical x) ρ ↔ ρ ≤ 1 / 2) ∧
    (Recovery (target 2) term (physical y) ρ ↔ ρ ≤ 1 / 4) ∧
    (Recovery (target 1) term (@mask 1) ρ ↔ ρ ≤ 1 / 2) ∧
    (Recovery (target 2) term (@mask 2) ρ ↔ ρ ≤ 1 / 4) := by
  rw [hx.recovery_iff (by decide), hy.recovery_iff (by decide), independent_recovery_iff,
    independent_recovery_iff]
  norm_num

/-- Opposite rows give very different ranks of the same alternating summand. -/
theorem opposite_ranks (b c : Word 4) :
    reading (term (alternating 4)) (oriented (row (1 : Fin 8)) b) = 64 ∧
    reading (term (alternating 4)) (oriented (row (5 : Fin 8)) c) = 4 := by
  rw [(ranks _ b).2, (ranks _ c).2]
  decide

/-- Sharp affine, prefix-only and independent guarantees on the same sixteen terms. -/
theorem four (seed : ℂ) (hs : seed ∈ closedUnion (necklaceRadius 5)) :
    ∃ z : Fin 4 × Site → ℂ, Function.Injective z ∧
      (∀ p, z p ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) seed) ∧
      StableMenu z ∧ (∀ ρ : ℝ,
        ((∃ w : Word 4, ∀ p : Admissible z, ρ * reading (target 4) (physical z p) ≤
          reading (term w) (physical z p)) ↔ ρ ≤ 1 / 64) ∧
        (Recovery (target 4) term (physical z) ρ ↔ ρ ≤ 1 / 4) ∧
        (Recovery (target 4) term (fun k : Fin 5 ↦ mask (prefixWord k)) ρ ↔ ρ ≤ 1) ∧
        (Recovery (target 4) term (@mask 4) ρ ↔ ρ ≤ 1 / 16)) := by
  obtain ⟨z, ho, h⟩ := exists_orbit_menu (m := 4) (by decide) seed hs
  have hsaved := h
  obtain ⟨U, -, hu, he, -⟩ := h
  obtain ⟨hi, hz⟩ := he z hu
  refine ⟨z, hi, ho, hsaved, fun ρ ↦ ?_⟩
  rw [hz.raw_iff (by decide), hz.recovery_iff (by decide), independent_recovery_iff]
  have hp := SeparatedMasks.prefix_recovery_iff 4 ρ
  norm_num at hp ⊢
  exact hp

end CutSynthesisRankChecks

#print axioms reading_compl
#print axioms rank_oriented
#print axioms ranks
#print axioms forall_row_iff
#print axioms mismatches_flip
#print axioms row_floor_iff
#print axioms exists_close_row
#print axioms alternating_floor
#print axioms maximin_iff
#print axioms ExactMenu.forall_ranks_iff
#print axioms ExactMenu.profile_injective
#print axioms ExactMenu.rank_test_iff
#print axioms ExactMenu.rank_floor_iff
#print axioms ExactMenu.weighted_iff
#print axioms ExactMenu.raw_iff
#print axioms ExactMenu.recovery_iff
#print axioms CutSynthesisRankChecks.bit_readout
#print axioms CutSynthesisRankChecks.local_flip
#print axioms CutSynthesisRankChecks.physical_flip
#print axioms CutSynthesisRankChecks.small
#print axioms CutSynthesisRankChecks.small_recovery
#print axioms CutSynthesisRankChecks.opposite_ranks
#print axioms CutSynthesisRankChecks.four

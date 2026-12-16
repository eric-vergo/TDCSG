/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.CutDiscrepancyGeometry

/-! # Sharp simultaneous rank recovery over arbitrary planar placements -/

@[expose] public section

namespace TDCSG.Tensor.CrossingPower.CutSynthesis

open Laminar.CrossingExample (reading)
open TDCSG.Supercritical

variable {m : ℕ} {z : Fin m × Site → ℂ}

/-- The same term stays far from every partition word realized anywhere on this placement. -/
theorem exists_far_word (hm : 0 < m) (z : Fin m × Site → ℂ) :
    ∃ w : Word m, ∀ v, Realizable z v → (m - 1) / 2 ≤ mismatches w v := by
  obtain ⟨e, u, h⟩ := exists_covering_walk hm z
  obtain ⟨w, hw⟩ := walk_floor e u
  refine ⟨w, fun v hv ↦ ?_⟩
  obtain ⟨k, rfl⟩ := h v hv
  exact hw k

/-- A strict improvement over the universal rank floor is possible precisely when
the Hamming balls of radius `(m - 1) / 2` about the realized words miss some term. -/
theorem improvement_iff (z : Fin m × Site → ℂ) :
    (∃ w : Word m, ∀ p : Admissible z,
      4 ^ ((m - 1) / 2) < reading (term w) (physical z p)) ↔
    ¬ ∀ w : Word m, ∃ v, Realizable z v ∧ mismatches w v ≤ (m - 1) / 2 := by
  push Not
  apply exists_congr
  intro w
  constructor
  · rintro h v ⟨θ, t, b, hb⟩
    have hp : 4 ^ ((m - 1) / 2) < reading (term w) (above z θ t) :=
      h ⟨(θ, t), v, b, hb⟩
    rw [hb, (ranks v b).2] at hp
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 4)).mp hp
  · intro h p
    obtain ⟨v, b, hb⟩ := p.property
    rw [physical, hb, (ranks v b).2]
    exact Nat.pow_lt_pow_right (by decide) (h v ⟨_, _, b, hb⟩)

/-- Any increasing term-rank test guaranteed on the exact menu transfers to every
planar placement. The chosen term may depend on the placement. -/
theorem ExactMenu.universal_iff (hz : ExactMenu z) (hm : 0 < m) (P : ℕ → ℕ → Prop)
    (hP : ∀ n a b, a ≤ b → P n a → P n b) :
    (∀ y : Fin m × Site → ℂ, ∃ w : Word m, ∀ p : Admissible y,
      P (reading (target m) (physical y p)) (reading (term w) (physical y p))) ↔
    ∃ w : Word m, ∀ p : Admissible z,
      P (reading (target m) (physical z p)) (reading (term w) (physical z p)) := by
  refine ⟨fun h ↦ h z, fun h y ↦ ?_⟩
  obtain ⟨w, hw⟩ := exists_far_word hm y
  refine ⟨w, fun p ↦ ?_⟩
  obtain ⟨v, b, hb⟩ := p.property
  rw [physical, hb, (ranks v b).1, (ranks v b).2]
  exact hP _ _ _ (Nat.pow_le_pow_right (by decide) (hw v ⟨_, _, b, hb⟩))
    ((hz.rank_test_iff hm P hP).mp h)

/-- Each allowed orbit gives a stable placement attaining both extremal bounds. -/
theorem exists_sharp_orbit (hm : 0 < m) (seed : ℂ) (hs : seed ∈ closedUnion (necklaceRadius 5)) :
    ∃ z : Fin m × Site → ℂ, Function.Injective z ∧
      (∀ p, z p ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) seed) ∧
      StableMenu z ∧ ExactMenu z ∧ Nat.card {v : Word m // Realizable z v} = 2 * m ∧
      ∀ ρ : ℝ, Laminar.Recovery (target m) term (physical z) ρ ↔
        ρ ≤ if m % 2 = 0 then 1 / 4 else 1 / 2 := by
  obtain ⟨z, ho, hz⟩ := exists_orbit_menu hm seed hs
  refine ⟨z, ?_, ho, hz, ?_⟩
  · obtain ⟨U, -, h, he, -⟩ := hz
    exact (he z h).1
  · obtain ⟨U, -, h, he, -⟩ := hz
    have H := (he z h).2
    exact ⟨H, H.card, H.recovery_iff hm⟩

private theorem exists_exact (hm : 0 < m) : ∃ z : Fin m × Site → ℂ, ExactMenu z := by
  have hs : leftCenter ∈ closedUnion (necklaceRadius 5) :=
    Or.inl (Metric.mem_closedBall_self (by linarith [two_lt_necklaceRadius_five]))
  obtain ⟨z, -, -, -, hz, -⟩ := exists_sharp_orbit hm leftCenter hs
  exact ⟨z, hz⟩

/-- Greatest term rank guaranteed simultaneously on all admissible lines. -/
theorem universal_rank_floor_iff (hm : 0 < m) (r : ℕ) :
    (∀ z : Fin m × Site → ℂ, ∃ w : Word m, ∀ p : Admissible z,
      r ≤ reading (term w) (physical z p)) ↔ r ≤ 4 ^ ((m - 1) / 2) := by
  obtain ⟨z, hz⟩ := exists_exact hm
  exact (hz.universal_iff hm (fun _ a ↦ r ≤ a) (fun _ _ _ h hr ↦ hr.trans h)).trans
    (hz.rank_floor_iff hm r)

/-- Sharp raw fraction before normalization by the number of terms. -/
theorem universal_raw_iff (hm : 0 < m) (ρ : ℝ) :
    (∀ z : Fin m × Site → ℂ, ∃ w : Word m, ∀ p : Admissible z,
      ρ * reading (target m) (physical z p) ≤ reading (term w) (physical z p)) ↔
      ρ ≤ ((4 : ℝ) ^ (m / 2 + 1))⁻¹ := by
  obtain ⟨z, hz⟩ := exists_exact hm
  exact (hz.universal_iff hm (fun n a ↦ ρ * n ≤ a)
    (fun _ _ _ h hr ↦ hr.trans (Nat.cast_le.mpr h))).trans (hz.raw_iff hm ρ)

/-- Sharp normalized recovery on all physical lines realizing the permitted partitions,
with one term for each placement and the full `2 ^ m` summands counted. -/
theorem universal_recovery_iff (hm : 0 < m) (ρ : ℝ) :
    (∀ z : Fin m × Site → ℂ, Laminar.Recovery (target m) term (physical z) ρ) ↔
      ρ ≤ if m % 2 = 0 then 1 / 4 else 1 / 2 := by
  classical
  obtain ⟨z, hz⟩ := exists_exact hm
  exact (hz.universal_iff hm (fun n a ↦ ρ * n ≤ (Fintype.card (Word m) : ℝ) * a)
    (fun _ _ _ h hr ↦ hr.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h)
      (Nat.cast_nonneg _)))).trans (hz.recovery_iff hm ρ)

end TDCSG.Tensor.CrossingPower.CutSynthesis

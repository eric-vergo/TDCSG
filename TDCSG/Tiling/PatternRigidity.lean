/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.PatternRigidityLoss
public import TDCSG.Tiling.PatternSynthesis

/-! # Optimal encoders on even common tables -/

@[expose] public noncomputable section

open scoped ComplexConjugate Matrix
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tiling.PatternSynthesis
open TDCSG.Tiling.PatternCapacity

namespace TDCSG.Tiling.PatternRigidity

variable {m : ℕ}

variable {V : Fin (m / 2) → (Fin m → Bool) → ℂ}

/-- Exact characterization on the whole physical register. Neither the choice
of parity, relative phases nor a unitary change of basis is restricted. -/
theorem normal_form (hm : 4 ≤ m) (he : m % 2 = 0) :
    (IsCode V ∧ Supported V ∧ ∀ t, Recoverable V {t}) ↔
    ∃ (p : Fin 2) (z : Fin (m / 2) → ℂ) (U : Matrix (Fin (m / 2)) (Fin (m / 2)) ℂ),
      (∀ i, ‖z i‖ = 1) ∧ Uᴴ * U = 1 ∧ V = mix (cat p z) U := by
  constructor
  · rintro ⟨hc, hs, hr⟩
    exact factor hm he hc hs hr
  rintro ⟨p, z, U, hz, hU, rfl⟩
  have : NeZero (m / 2) := ⟨by omega⟩
  have hc := (mix_isCode_iff (cat_isCode p hz)).mpr hU
  refine ⟨hc, mix_supported (cat_supported p z) U, fun t ↦ ?_⟩
  rw [hc.recoverable_iff, mix_detects_iff hU, cat_detects_iff hm he hz]
  simp

/-- Every optimal encoder has the same family of correctable known erasures. -/
theorem recoverable_iff (hm : 4 ≤ m) (he : m % 2 = 0) (hc : IsCode V)
    (hs : Supported V) (hr : ∀ t, Recoverable V {t}) (s : Finset (Fin m)) :
    Recoverable V s ↔ s.card ≤ 1 := by
  have : NeZero (m / 2) := ⟨by omega⟩
  obtain ⟨p, z, U, hz, hU, rfl⟩ := factor hm he hc hs hr
  rw [hc.recoverable_iff, mix_detects_iff hU, cat_detects_iff hm he hz]

open Set Metric TDCSG.CriticalRadius TDCSG.CriticalRadius.Sturmian TDCSG.Physics TDCSG.Suspension
open TDCSG.Five TDCSG.Five.Label TDCSG.Supercritical
open TDCSG.Walls.OrbitMeter TDCSG.Walls.OrbitRow TDCSG.Walls.StarModel TDCSG.Walls.AdaptiveRow

variable {r : ℝ} {E : Set ℂ}

/-- Words witnessed on installed sites inside the prescribed closed packets. -/
def Occurs (r : ℝ) (u : Fin m → ℂ) (w : Fin m → Bool) : Prop :=
  ∃ i : Fin (2 * m), ∃ z ∈ closedBall (seed i) (width r (2 * m)),
    ∀ j, u j ∈ sample z 0 r ↔ w j = true

/-- One and the same support test for seed packets, the complete fivefold
language on a progression, and the periodic comparison. Every optimal code
on these words has the indicated parity and erasure family. -/
theorem installed_rigidity (hm : 4 ≤ m) (he : m % 2 = 0) (hr : necklaceRadius 5 ≤ r)
    (hE : ¬ RelativelyDense E) :
    ∃ (k : ℕ) (u : Fin m → ℂ), 0 < k ∧ Installed r E u ∧ Function.Injective u ∧
      (∀ w, Occurs r u w ↔ w ∈ language alpha (fun j : Fin m ↦ j.val * k)) ∧
      (∀ w, Occurs r u w ↔ w ∈ language (slope m) (fun j : Fin m ↦ j.val * 2)) ∧
      (∀ N : ℕ, ∃ s, (∀ i, N ≤ s i) ∧ Reads m k s (Fibonacci.record 0)) ∧
      ∀ W : Fin (m / 2) → (Fin m → Bool) → ℂ, IsCode W →
        (∀ i w, W i w ≠ 0 → Occurs r u w) → (∀ t, Recoverable W {t}) →
          (∃ p : Fin 2, ∀ t : Fin m, amplitudes W t ≠ 0 ↔ t.val % 2 = p.val) ∧
          ∀ s, Recoverable W s ↔ s.card ≤ 1 := by
  have hm' : 0 < m := by omega
  obtain ⟨a, -, hu⟩ := install hr hE m
  obtain ⟨k, hk, hlang, hreads⟩ := PatternSynthesis.fivefold hm'
  have occ (w : Fin m → Bool) :
      Occurs r (internal ∘ a) w ↔ ∃ i, PatternSynthesis.row i = w := by
    constructor
    · rintro ⟨i, z, hz, h⟩
      exact ⟨i, funext fun j ↦ Bool.eq_iff_iff.mpr ((hu.2 i z hz j).symm.trans (h j))⟩
    rintro ⟨i, rfl⟩
    have h := mem_closedBall_self (x := seed i) (width_pos hr (2 * m)).le
    exact ⟨i, _, h, hu.2 i _ h⟩
  refine ⟨k, _, hk, hu, hu.injective hr, ?_, ?_, hreads, ?_⟩
  · simp [hlang, occ]
  · simp [(periodic_table hm').exhaust hm', occ]
  intro W hc hw hrec
  have hs : Supported W := fun i w h ↦ (occ w).mp (hw i w h)
  exact ⟨parity hm he hc hs hrec, recoverable_iff hm he hc hs hrec⟩

end TDCSG.Tiling.PatternRigidity

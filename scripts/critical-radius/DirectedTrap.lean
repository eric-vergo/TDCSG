/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.CriticalRadius.DirectedTrapTower

/-!
# Closed seams and directed cancellation

Run `lake env lean -DwarningAsError=true scripts/critical-radius/DirectedTrap.lean`.
-/

open Set TDCSG TDCSG.Supercritical TDCSG.CriticalRadius TDCSG.CriticalRadius.IntervalTrap
open TDCSG.Suspension TDCSG.Physics.SpinMask TDCSG.Walls.MixedSpelling Sturmian

namespace DirectedTrapChecks

local notation "a₇" => (Int.fract (2 * Complex.re (Letter.factor 7 Letter.a)) : ℝ)
local notation "S" => (1.623576155884373 : ℝ)

theorem trace_slope : Irrational a₇ ∧ a₇ ∈ Ioo 0 1 ∧ (a₇ : ℂ) ∈ cyclotomicField 7 := by
  have hi : Irrational a₇ := (irrational_two_mul_re_factor (n := 7) (by decide)).sub_intCast _
  have hq : Letter.factor 7 .a ∈ cyclotomicField 7 :=
    IntermediateField.subset_adjoin _ _ (mem_singleton _)
  refine ⟨hi, ⟨(Int.fract_nonneg _).lt_of_ne hi.ne_zero.symm, Int.fract_lt_one _⟩, ?_⟩
  rw [Int.fract, Complex.ofReal_sub, Complex.ofReal_intCast, ← Complex.add_conj,
    ← Complex.inv_eq_conj (Letter.norm_factor 7 .a)]
  exact sub_mem (add_mem hq (inv_mem hq)) (intCast_mem _ _)

/-- The same legal words allow an identity circuit on the seam and an infinite
orbit from that very seam. No one of these five cells can be dropped. -/
theorem seven_seam :
    ∃ (v : ℂ) (w : Fin 5 → Word), 0 < ‖v‖ ∧ ‖v‖ < 10 ^ (-12 : ℤ) ∧
      Certificate 7 7 S 0 v 4 (Tower.left a₇) (Tower.right a₇) (Tower.steps a₇) w ∧
      ¬ Escapes (Tower.steps a₇) ∧
      Routes Tower.edge (Tower.left a₇) (Tower.right a₇) (Tower.steps a₇) ∧
      Acyclic Tower.edge (Tower.steps a₇) ∧
      (∀ i, ∃ x ∈ Ioo (Tower.left a₇ i) (Tower.right a₇ i),
        ∀ j, x ∈ Icc (Tower.left a₇ j) (Tower.right a₇ j) → i = j) ∧
      Active 7 7 S (w 1 ++ (w 2 ++ w 2)) ((4 : ℝ) • v) ∧
      (∀ z, point 7 7 (w 1 ++ (w 2 ++ w 2)) z = z) ∧
      (orbit 7 7 S S ((4 : ℝ) • v)).Infinite := by
  obtain ⟨ha, ha', hk⟩ := trace_slope
  obtain ⟨v, hv, w, H⟩ := Tower.seven (s := S) (ε := 10 ^ (-12 : ℤ))
    (by norm_num) ha ha' hk (by positivity)
  obtain ⟨hw, he⟩ := Tower.seam_cycle H
  refine ⟨v, w, norm_pos_iff.mpr H.ne, hv, H, Tower.not_escapes _, Tower.routes ha',
    Tower.acyclic ha, Tower.indispensable ha', by simpa using hw, he, ?_⟩
  simpa using H.infinite_orbit_of_routes (by decide) (Tower.routes ha') (Tower.acyclic ha)
    (show (4 : ℝ) ∈ Icc 0 4 from ⟨by norm_num, le_rfl⟩)

theorem golden_mixed {ε : ℝ} (hε : 0 < ε) :
    IsGLB {r : ℝ | ∃ p v, ‖v‖ < ε ∧ Tower.Placed 5 10 r p v alpha} (firstRadius 5 10) :=
  Tower.mixed (by unfold Admissible; decide) (by decide) alpha_irrational alpha_mem_Ioo
    ((alpha_mem_iff (by decide)).mpr (by decide)) hε

theorem no_golden_seven (s : ℝ) (p v : ℂ) : ¬ Tower.Placed 7 7 s p v alpha := by
  intro h
  exact (by decide : ¬5 ∣ Nat.lcm 7 7) ((alpha_mem_iff (by decide)).mp (h.slope (by decide)))

/-- Opposite translations on adjacent unit cells must alternate in the interiors.
There is no choice of successors evading this zero-sum walk. -/
theorem forced_cycle {E : Bool → Bool → Prop}
    (h : Routes E (fun i ↦ if i then 1 else 0) (fun i ↦ if i then 2 else 1)
      (fun i ↦ if i then -1 else 1)) :
    ¬ Acyclic E (fun i ↦ if i then -1 else 1) := by
  have h₁ : E false true := by
    obtain ⟨j, he, hj⟩ := h false (3 / 2) (by norm_num)
    cases j
    · norm_num at hj
    · exact he
  have h₂ : E true false := by
    obtain ⟨j, he, hj⟩ := h true (1 / 2) (by norm_num)
    cases j
    · exact he
    · norm_num at hj
  intro ha
  apply ha (false, 1 / 2)
  exact (Relation.TransGen.single (b := (true, 3 / 2)) ⟨h₁, by norm_num⟩).tail ⟨h₂, by norm_num⟩

#print axioms Escapes.acyclic
#print axioms acyclic_of_potential
#print axioms Acyclic.injective
#print axioms Certificate.displacement_mem
#print axioms Certificate.infinite_orbit_of_routes
#print axioms Certificate.eventually_routes
#print axioms Certificate.exists_ne_zero_of_routes
#print axioms Certificate.isAlgebraic_firstRadius_of_routes
#print axioms Certificate.directed_cancellation_seven
#print axioms Tower.not_escapes
#print axioms Tower.routes
#print axioms Tower.acyclic
#print axioms Tower.indispensable
#print axioms Tower.Placed.slope
#print axioms Tower.of_triple
#print axioms Tower.mixed
#print axioms Tower.seven
#print axioms Tower.seam_cycle
#print axioms Tower.reblock
#print axioms trace_slope
#print axioms seven_seam
#print axioms golden_mixed
#print axioms no_golden_seven
#print axioms forced_cycle

end DirectedTrapChecks

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Independent downstream checks for three-tap masks and maximal sensor tables -/

open Metric Set
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label TDCSG.Supercritical
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Walls TDCSG.Walls.AdaptiveRow TDCSG.Walls.StarModel

namespace TDCSG.SensorReview

noncomputable section

/-- Cancellation on a noncollinear triangle of taps is impossible. -/
theorem noncollinear_zero_residual {w c : ℂ → ℂ} (hc : Summable c)
    (h₀ : ‖w 0‖ = 1) (h₁ : ‖w 1‖ = 1) (hI : ‖w Complex.I‖ = Real.sqrt 2)
    (h : ∀ z, MaskPower.mask {0, 1, Complex.I} w c z = 0) : c = 0 := by
  have h01 : (0 : ℂ) ≠ 1 := zero_ne_one
  have h0I : (0 : ℂ) ≠ Complex.I := Ne.symm Complex.I_ne_zero
  have h1I : (1 : ℂ) ≠ Complex.I := by
    intro h'
    have him := congrArg Complex.im h'
    norm_num at him
  funext z
  have hz := MaskRight.mask_bound h01 h0I h1I hc
    (le_rfl : (∑' t, ‖c t‖) ≤ _) (h₁.trans h₀.symm) (by rw [hI, h₀, mul_one])
    (ε := 0) (fun t ↦ by simp [h t]) z
  rw [h₀, one_mul, mul_zero, zero_mul] at hz
  exact norm_eq_zero.mp (by nlinarith only [hz, sq_nonneg ‖c z‖])

/-- If all three taps coincide, a unit-mass point signal survives exact cancellation. -/
theorem coincident_zero_residual :
    ∃ α β : ℂ, ‖α‖ = 1 ∧ ‖β‖ = 1 ∧ ∃ c : ℂ → ℂ, Summable c ∧
      (∑' z, ‖c z‖) = 1 ∧ c 0 = 1 ∧
      ∀ z, α * c z + β * c z - ((Real.sqrt 2 : ℝ) : ℂ) * c z = 0 := by
  obtain ⟨α, β, ha, hb, hab, -⟩ := MaskRight.fixed_lower
  let c : ℂ → ℂ := Pi.single 0 1
  classical
  have hz (z : ℂ) (h : z ≠ 0) : c z = 0 := Pi.single_eq_of_ne h 1
  refine ⟨α, β, ha, hb, c, ?_, ?_, Pi.single_eq_same 0 1, fun z ↦ ?_⟩
  · exact summable_of_ne_finset_zero (s := {0}) (fun z hz' ↦ hz z (by simpa using hz'))
  · rw [tsum_eq_single 0 (fun z h ↦ by rw [hz z h, norm_zero])]
    simp [c]
  · rw [← add_mul, hab, sub_self]

/-- At one repeated tap location, the same fixed coefficients still defeat a linear bound. -/
theorem repeated_no_linear_bound :
    ∃ α β : ℂ, ‖α‖ = 1 ∧ ‖β‖ = 1 ∧
      ∀ K : ℝ, 0 < K → ∃ (c : ℂ → ℂ) (ε : ℝ), (Function.support c).Finite ∧
        Summable c ∧ (∑' z, ‖c z‖) ≤ 1 ∧
        (∀ z, ‖α * c (z - 1) + β * c (z - 1) - (Real.sqrt 2 : ℂ) * c z‖ ≤ ε) ∧
        K * ε < ‖c 0‖ := by
  obtain ⟨α, β, ha, hb, hab, -⟩ := MaskRight.fixed_lower
  refine ⟨α, β, ha, hb, fun K hK ↦ ?_⟩
  have hs : 0 < Real.sqrt 2 := by positivity
  obtain ⟨c, ε, hf, hc, hm, he, hl⟩ :=
    MaskPower.lower (p := 1) (n := 1) le_rfl (show 0 < K * Real.sqrt 2 by positivity)
  refine ⟨c, Real.sqrt 2 * ε, hf, hc, hm, fun z ↦ ?_, by simpa [mul_assoc] using hl⟩
  have h : ‖c z - c (z - 1)‖ ≤ ε := by
    have ht : MaskPower.taps 1 = ({0, 1} : Finset ℂ) := by
      rw [MaskPower.taps, show Finset.range (1 + 1) = ({0, 1} : Finset ℕ) by decide]
      simp
    simpa [ht, MaskPower.mask, MaskPower.weight, sub_eq_add_neg] using he z
  rw [← add_mul, hab, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hs, norm_sub_rev]
  exact mul_le_mul_of_nonneg_left h hs.le

end

namespace Table

/-- The switches are `0 1 2 1 0 2`, labelled by their departing bits. -/
def switchIndex (jb : Fin 3 × Bool) : Fin 6 :=
  (![![0, 4], ![3, 1], ![2, 5]] : Fin 3 → Fin 2 → Fin 6) jb.1 (finTwoEquiv.symm jb.2)

noncomputable def switchOrder : Fin 3 × Bool ≃ Fin (2 * 3) := by
  refine Equiv.ofBijective switchIndex ⟨?_, ?_⟩
  · change ∀ a b : Fin 3 × Bool, switchIndex a = switchIndex b → a = b
    decide
  · change ∀ i : Fin 6, ∃ a : Fin 3 × Bool, switchIndex a = i
    decide

/-- A nonconstant initial word. -/
def initialWord : Word 3 := ![false, true, false]

noncomputable def table (i : Fin (2 * 3)) : Word 3 := walk switchOrder initialWord i.val

theorem table_injective : Function.Injective table := by
  change ∀ i k : Fin 6, table i = table k → i = k
  decide

theorem table_directed : SwitchTable.Directed table switchOrder := by
  change ∀ (i : Fin 6) (j : Fin 3) (b : Bool), switchOrder (j, b) = i ↔
    table i j = b ∧ table i j ≠ table (SwitchTable.next i) j
  decide

theorem singleton_not_relativelyDense : ¬ RelativelyDense ({0} : Set ℂ) := by
  rintro ⟨R, hR, h⟩
  obtain ⟨z, hz, hdist⟩ := h ((R + 1 : ℝ) : ℂ)
  rw [Set.mem_singleton_iff.mp hz, sub_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at hdist
  linarith

/-- One installation survives a nonempty exclusion. Losing its third site gives
exactly two adjacent collisions and also a nonadjacent collision between packets 1 and 4. -/
theorem install_and_lose (r : ℝ) (hr : necklaceRadius 5 ≤ r) :
    ∃ a : Fin 3 → Label, (∀ j, weight (a j) = 0) ∧ Function.Injective (internal ∘ a) ∧
      SwitchTable.Installed r {0} (internal ∘ a) initialWord table ∧
      (∀ i : Fin (2 * 3), ∀ z ∈ closedBall (seed i) (width r 6),
        ∀ w ∈ closedBall (seed (SwitchTable.next i)) (width r 6),
          (∀ j : Fin 3, j ≠ 2 →
            (internal (a j) ∈ sample z 0 r ↔ internal (a j) ∈ sample w 0 r)) ↔
            i = 2 ∨ i = 5) ∧
      (∀ z ∈ closedBall (seed (1 : Fin 6)) (width r 6),
        ∀ w ∈ closedBall (seed (4 : Fin 6)) (width r 6),
          (∀ j : Fin 3, j ≠ 2 →
            (internal (a j) ∈ sample z 0 r ↔ internal (a j) ∈ sample w 0 r)) ∧
          ¬ (internal (a 2) ∈ sample z 0 r ↔ internal (a 2) ∈ sample w 0 r)) := by
  obtain ⟨a, ha, hu, h⟩ :=
    SwitchTable.install hr singleton_not_relativelyDense switchOrder initialWord
  refine ⟨a, ha, hu, h, ?_, ?_⟩
  · intro i z hz w hw
    refine (SwitchTable.Installed.adjacent_iff h 2 hz hw).trans ?_
    change (∃ b, switchIndex (2, b) = i) ↔ i = 2 ∨ i = 5
    simp [Bool.exists_bool, show switchIndex (2, false) = 2 by decide,
      show switchIndex (2, true) = 5 by decide, eq_comm]
  · intro z hz w hw
    constructor
    · refine (SwitchTable.Installed.collision_iff h {j | j ≠ 2}
        (show (1 : Fin 6) ≤ 4 by decide) hz hw).2 ?_
      change ∀ j : Fin 3, j ≠ 2 →
        ((switchIndex (j, false)).val ∈ Ico 1 4 ↔ (switchIndex (j, true)).val ∈ Ico 1 4)
      decide
    · change ¬ ((internal ∘ a) 2 ∈ sample z 0 r ↔ (internal ∘ a) 2 ∈ sample w 0 r)
      rw [h.2 1 z hz 2, h.2 4 w hw 2]
      change ¬ (initialWord 2 ≠ table 1 2 ↔ initialWord 2 ≠ table 4 2)
      decide

/-- Exchanging two rows of an injective table can make it impossible to install. -/
theorem reordered_not_installed {r : ℝ} {E : Set ℂ} (hr : necklaceRadius 5 ≤ r) :
    let reordered : Fin 6 → Word 3 := table ∘ Equiv.swap 1 3
    Function.Injective reordered ∧ ¬ ∃ u v, SwitchTable.Installed (m := 3) r E u v reordered := by
  let reordered : Fin 6 → Word 3 := table ∘ Equiv.swap 1 3
  have hinj : Function.Injective reordered := table_injective.comp (Equiv.swap 1 3).injective
  refine ⟨hinj, ?_⟩
  rintro ⟨u, v, h⟩
  obtain ⟨e, he, -⟩ := SwitchTable.center_switches hr u v
    (fun i ↦ h.2 i _ (mem_closedBall_self (width_pos hr _).le)) hinj
  obtain ⟨j, -, hj⟩ := he.unique_change 0
  have h₀ : reordered 0 0 ≠ reordered (SwitchTable.next (m := 3) 0) 0 := by decide
  have h₁ : reordered 0 1 ≠ reordered (SwitchTable.next (m := 3) 0) 1 := by decide
  have hj₀ := hj 0 h₀
  have hj₁ := hj 1 h₁
  exact (show (0 : Fin 3) ≠ 1 by decide) (hj₀.trans hj₁.symm)

/-- Installation still works when the schedule revisits a row. -/
theorem installed_with_repeated_rows (r : ℝ) (hr : necklaceRadius 5 ≤ r) :
    ∃ u : Fin 3 → ℂ, Function.Injective u ∧
      SwitchTable.Installed r {0} u initialWord
        (fun i ↦ walk (consecutive 3) initialWord i.val) ∧
      walk (consecutive 3) initialWord 0 = walk (consecutive 3) initialWord 2 := by
  obtain ⟨a, -, hu, h⟩ := SwitchTable.install hr singleton_not_relativelyDense
    (consecutive 3) initialWord
  refine ⟨internal ∘ a, hu, h, ?_⟩
  exact (SwitchTable.collision_iff _ _ (by decide)).2 (by decide)

end Table
end TDCSG.SensorReview

set_option linter.hashCommand false

#print axioms TDCSG.Walls.MaskRight.power_iff
#print axioms TDCSG.Walls.MaskRight.mask_bound
#print axioms TDCSG.Walls.SwitchTable.installed_iff
#print axioms TDCSG.Walls.SwitchTable.Installed.adjacent_iff
#print axioms TDCSG.SensorReview.noncollinear_zero_residual
#print axioms TDCSG.SensorReview.coincident_zero_residual
#print axioms TDCSG.SensorReview.repeated_no_linear_bound
#print axioms TDCSG.SensorReview.Table.table_directed
#print axioms TDCSG.SensorReview.Table.install_and_lose
#print axioms TDCSG.SensorReview.Table.reordered_not_installed
#print axioms TDCSG.SensorReview.Table.installed_with_repeated_rows

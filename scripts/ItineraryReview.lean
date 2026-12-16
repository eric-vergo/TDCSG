/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG
import Mathlib.Dynamics.TopologicalEntropy.Semiconj

/-! # Physical periods, reflected entropy and directed seam tests -/

open Set Dynamics
open scoped ComplexConjugate Real

namespace TDCSG.ItineraryReview

noncomputable section

section Smooth

open Smoothing Horseshoe Rim

/-- One switch per four half steps. -/
def pulse (j : ℤ) : Option Bool := if j % 4 = 0 then none else some false

def Doubled (h : ℝ) (n : ℕ) : Prop :=
  ∃ a ∈ layer h, SignedCode h 1 pulse a ∧
    SignedCode h (-1) pulse ((word 1 n h)^[2] a) ∧ Function.minimalPeriod (word 1 n h) a = 4

def Reflected (h : ℝ) (n : ℕ) : Prop :=
  coverEntropy (word (-1) n h) (conj '' layer h) = ENNReal.log 9

end Smooth

section Hard

open CriticalRadius IntervalTrap Tower Supercritical Physics.SpinMask Walls.MixedSpelling

def slope (n : ℕ) := Real.cos (2 * π / n)

def SevenSeam (ε : ℝ) : Prop :=
  ∃ (v : ℂ) (w : Fin 5 → Word), v ≠ 0 ∧ ‖v‖ < ε ∧
    Certificate 7 7 1.624 0 v 4 (left (slope 7)) (right (slope 7)) (steps (slope 7)) w ∧
    Active 7 7 1.624 (w 1 ++ (w 2 ++ w 2)) ((4 : ℝ) • v) ∧
    point 7 7 (w 1 ++ (w 2 ++ w 2)) ((4 : ℝ) • v) = (4 : ℝ) • v ∧
    (orbit 7 7 1.624 1.624 ((4 : ℝ) • v)).Infinite

def MixedLimit (ε : ℝ) : Prop :=
  ∃ r ∈ Ico (firstRadius 5 10) (firstRadius 5 10 + ε),
    ∃ p v, ‖v‖ < ε ∧ Placed 5 10 r p v (slope 10)

def extra (i j : Fin 5) : Prop := edge i j ∨ i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 0

def FormalOnly (α : ℝ) : Prop :=
  Routes extra (left α) (right α) (steps α) ∧ ¬ Acyclic extra (steps α) ∧
  ∀ p q, Step extra (steps α) p q → p.2 ∈ Icc (left α p.1) (right α p.1) →
    q.2 ∈ Icc (left α q.1) (right α q.1) → Step edge (steps α) p q

end Hard

section Smooth

open Smoothing Horseshoe Rim

variable {h : ℝ} {n : ℕ}

theorem doubled (hh : 0 < h) (hs : h ≤ 1 / 100) (hn : n ≠ 0) : Doubled h n := by
  obtain ⟨a, ha, _⟩ := unique_signedCode hh hs (show |(1 : ℝ)| = 1 by norm_num) pulse
  have hp : Function.Periodic pulse ((2 * 2 : ℕ) : ℤ) := by
    intro j
    simp [pulse]
  have hf : sideFactor pulse (2 * 2) = -1 := by
    have he : switches (fun i : Fin 4 ↦ pulse i.val) = 1 := by decide
    change (-1 : ℝ) ^ switches (fun i : Fin 4 ↦ pulse i.val) = -1
    rw [he, pow_one]
  have hb := ha.transport hn hp
  rw [hf, mul_one] at hb
  refine ⟨a, ha.mem_side.1, ha, hb, ?_⟩
  obtain ⟨hr, he⟩ := ha.return_iff hh hs hn hp
  have hr' : Function.IsPeriodicPt (word 1 n h) 4 a := hr
  have hd := hr'.minimalPeriod_dvd
  have hu := Nat.le_of_dvd (by decide : 0 < 4) hd
  have hne : ¬ Function.minimalPeriod (word 1 n h) a ∣ 2 := by
    intro ht
    have h := he.mp ((Function.isPeriodicPt_minimalPeriod _ _).trans_dvd ht)
    norm_num [hf] at h
  generalize Function.minimalPeriod (word 1 n h) a = k at *
  interval_cases k <;> norm_num at *

theorem reflected (hh : 0 < h) (hs : h ≤ 1 / 100) (hn : n ≠ 0) : Reflected h n := by
  have hstep (z : ℂ) : conj (step 1 (turns h) z) = step (-1) (turns h) (conj z) := by
    simp [step, twist, phase, ← Complex.exp_conj, map_ofNat, Complex.exp_neg]
  have hf : Function.Semiconj (conj : ℂ → ℂ) (word 1 n h) (word (-1) n h) := by
    intro z
    simp only [word_eq_cycle hn, cycle, Function.comp_apply, hstep]
  have hg : Function.Semiconj (conj : ℂ → ℂ) (word (-1) n h) (word 1 n h) := by
    intro z
    simpa using (congrArg (conj : ℂ → ℂ) (hf (conj z))).symm
  unfold Reflected
  rw [← entropy_layer hh hs hn]
  refine le_antisymm (coverEntropy_image_le_of_uniformContinuous hf
    Complex.isometry_conj.uniformContinuous _) ?_
  simpa [image_image] using coverEntropy_image_le_of_uniformContinuous hg
    Complex.isometry_conj.uniformContinuous (conj '' layer h)

theorem boundary :
    Doubled (1 / 100) 1 ∧ Reflected (1 / 100) 1 ∧
    Nat.card {a : ℂ // a ∈ layer (1 / 100) ∧ (word 1 1 (1 / 100))^[2] a = a} = 82 := by
  refine ⟨doubled (by norm_num) le_rfl one_ne_zero,
    reflected (by norm_num) le_rfl one_ne_zero, ?_⟩
  rw [card_layer_fixed (by norm_num) le_rfl one_ne_zero (by decide)]
  norm_num

end Smooth

section Hard

open CriticalRadius IntervalTrap Tower Supercritical Physics.SpinMask Walls.MixedSpelling

theorem eligible {n : ℕ} (hn : n = 7 ∨ n = 10) :
    Irrational (slope n) ∧ slope n ∈ Ioo (0 : ℝ) 1 ∧ (slope n : ℂ) ∈ cyclotomicField n := by
  have hi : Irrational (slope n) := by
    have he : (2 * π / n) = ((2 / n : ℚ) : ℝ) * π := by push_cast; ring
    rw [slope, he]
    apply irrational_cos_rat_mul_pi
    rcases hn with rfl | rfl <;> norm_num
  refine ⟨hi, ⟨Real.cos_pos_of_mem_Ioo ?_, (Real.cos_le_one _).lt_of_ne ?_⟩, ?_⟩
  · rcases hn with rfl | rfl <;> norm_num [mem_Ioo] <;> constructor <;> linarith [Real.pi_pos]
  · simpa [slope] using hi.ne_rat 1
  have hf : Letter.factor n .a ∈ cyclotomicField n :=
    IntermediateField.subset_adjoin _ _ (mem_singleton _)
  have h := add_mem hf (conj_mem_cyclotomicField hf)
  have he : (Letter.factor n .a).re = slope n := by
    simp [Letter.factor, Complex.exp_re, slope]
  rw [Complex.add_conj, he, Complex.ofReal_mul, Complex.ofReal_ofNat] at h
  simpa using (cyclotomicField n).div_mem h (show (2 : ℂ) ∈ cyclotomicField n by norm_num)

theorem seven_seam {ε : ℝ} (hε : 0 < ε) : SevenSeam ε := by
  obtain ⟨hi, hi', hk⟩ := eligible (n := 7) (.inl rfl)
  obtain ⟨v, hv, w, hw⟩ := seven (s := 1.624) (by norm_num) hi hi' hk hε
  refine ⟨v, w, hw.ne, hv, hw, ?_, (seam_cycle hw).2 _, ?_⟩
  · simpa using (seam_cycle hw).1
  · simpa using hw.infinite_orbit_of_routes (by decide) (routes hi') (acyclic hi)
      (x := 4) ⟨by norm_num, le_rfl⟩

theorem mixed_limit {ε : ℝ} (hε : 0 < ε) : MixedLimit ε := by
  obtain ⟨hi, hi', hk⟩ := eligible (n := 10) (.inr rfl)
  have had : Admissible 5 10 := by unfold Admissible; decide
  have h := mixed had (by decide) hi hi' hk hε
  obtain ⟨r, hr, hl, hu⟩ := h.exists_between (lt_add_of_pos_right _ hε)
  exact ⟨r, ⟨hl, hu⟩, hr⟩

theorem formal_only {α : ℝ} (ha : α ∈ Ioo 0 1) : FormalOnly α := by
  refine ⟨?_, ?_, ?_⟩
  · intro i x hx
    obtain ⟨j, hj, hx'⟩ := routes ha i x hx
    exact ⟨j, .inl hj, hx'⟩
  · intro hc
    have h₁ : Step extra (steps α) (0, 0) (2, 1) :=
      ⟨.inr (.inl ⟨rfl, rfl⟩), by norm_num [steps]⟩
    have h₂ : Step extra (steps α) (2, 1) (0, 0) :=
      ⟨.inr (.inr ⟨rfl, rfl⟩), by norm_num [steps]⟩
    exact hc _ ((Relation.TransGen.single h₁).tail h₂)
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨he, hd⟩ hx hy
    refine ⟨?_, hd⟩
    change edge i j ∨ i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 0 at he
    rcases he with he | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he
    all_goals
      norm_num [left, right, steps, mem_Icc] at hx hy hd
      linarith

/-- A rational slope admits a directed cycle with all cuts respected. -/
theorem half_cycle :
    let α : ℝ := 1 / 2
    let hop := fun p q ↦ Step edge (steps α) p q ∧ p.2 ∈ Icc (left α p.1) (right α p.1)
    Routes edge (left α) (right α) (steps α) ∧ Relation.TransGen hop (0, 0) (0, 0) := by
  intro α hop
  refine ⟨routes (by norm_num [α, mem_Ioo]), ?_⟩
  refine .head (b := (1, 1)) ?_ <| .head (b := (2, 3)) ?_ <| .head (b := (3, 2)) ?_ <|
    .head (b := (0, 1 / 2)) ?_ <| .head (b := (1, 3 / 2)) ?_ <|
    .head (b := (2, 7 / 2)) ?_ <| .head (b := (4, 5 / 2)) ?_ <| .single ?_
  all_goals norm_num [hop, Step, edge, steps, left, right, α, mem_Icc]

end Hard

#print axioms doubled
#print axioms reflected
#print axioms boundary
#print axioms eligible
#print axioms seven_seam
#print axioms mixed_limit
#print axioms formal_only
#print axioms half_cycle
#print axioms CriticalRadius.IntervalTrap.Certificate.directed_cancellation_seven
#print axioms CriticalRadius.IntervalTrap.Tower.reblock

end

end TDCSG.ItineraryReview

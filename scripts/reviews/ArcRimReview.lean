/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Downstream probes for mechanical arc recognition and sampled rim separation -/

open TDCSG.CriticalRadius.Sturmian TDCSG.Five TDCSG.Supercritical
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Tiling.ArcTest TDCSG.Walls.SwitchTable

namespace ArcRimReview

private def square : Fin (2 * 2) → Word 2 :=
  ![![false, false], ![true, false], ![true, true], ![false, true]]

private def scrambled : Fin (2 * 2) → Word 2 := square ∘ Equiv.swap 1 2

private def squareOrder : Fin 2 × Bool ≃ Fin (2 * 2) where
  toFun p := (if p.2 then ![2, 3] else ![0, 1]) p.1
  invFun := ![(0, false), (1, false), (0, true), (1, true)]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

private theorem square_mean : AtMean square (1 / 2) := by
  refine ⟨fun _ ↦ 1 / 4, fun _ ↦ by norm_num, by norm_num, fun j ↦ ?_⟩
  fin_cases j <;> norm_num [square, Fin.sum_univ_succ]

private theorem half_toggle (x : ℝ) (n : ℕ) :
    bit (1 / 2) x (n + 1) = !bit (1 / 2) x n := by
  have hend : x + (↑(n + 1 + 1 : ℕ) : ℝ) * (1 / 2) = x + n * (1 / 2) + 1 := by
    push_cast
    ring
  have hlo := Int.floor_mono (show x + n * (1 / 2) ≤ x + ↑(n + 1) * (1 / 2) by
    push_cast
    linarith)
  have hhi := Int.floor_mono (show x + ↑(n + 1) * (1 / 2) ≤ x + n * (1 / 2) + 1 by
    push_cast
    linarith)
  rw [Int.floor_add_one] at hhi
  simp only [bit, hend, Int.floor_add_one, ← decide_not, decide_eq_decide]
  omega

/-- Equal positive marginals at a prescribed rational slope need not give a reading. -/
theorem half_slope_counterprobe :
    AtMean square (1 / 2) ∧ ¬ ∃ tap, ReadsAt square (1 / 2) tap := by
  refine ⟨square_mean, ?_⟩
  rintro ⟨tap, h⟩
  choose x hx using h
  have hi : Function.Injective square := by unfold Function.Injective; decide
  have hbit : Function.Injective (fun i ↦ bit (1 / 2) (x i) 0) := by
    intro i j h₀
    have he (k : ℕ) : bit (1 / 2) (x i) k = bit (1 / 2) (x j) k := by
      induction k with
      | zero => exact h₀
      | succ k ih => rw [half_toggle, half_toggle, ih]
    exact hi (funext fun k ↦ (hx i k).symm.trans ((he (tap k)).trans (hx j k)))
  have hc := Fintype.card_le_of_injective _ hbit
  norm_num at hc

/-- Scrambling the two middle rows preserves independent realizability and destroys phase order. -/
theorem scrambled_order_counterprobe :
    (∃ a tap, ReadsAt scrambled a tap) ∧ ∀ a, ¬ Ordered scrambled a := by
  constructor
  · have hw : ∀ i, square i = walk squareOrder (fun _ ↦ false) i.val := by decide
    obtain ⟨a, -, -, h⟩ := (show Balanced square from ⟨1 / 2, square_mean⟩).ordered
      (by decide) squareOrder _ hw
    obtain ⟨tap, ht⟩ := h.reads
    exact ⟨a, tap, fun i ↦ ht ((Equiv.swap 1 2) i)⟩
  · rintro a ⟨tap, x, hmono, hx, hread⟩
    have hi : Function.Injective scrambled := by unfold Function.Injective; decide
    have hmasked : ∀ i j, bit a (x i) (tap j) = masked scrambled (fun _ ↦ false) i j := by
      simpa only [masked, Bool.false_xor] using hread
    obtain ⟨e, he, -⟩ := phase_order hmono.monotone (fun i ↦ ⟨(hx i).1.le, (hx i).2⟩) hmasked hi
    obtain ⟨j, -, hu⟩ := he.unique_change 0
    have h₀ : scrambled 0 0 ≠ scrambled (next 0) 0 := by decide
    have h₁ : scrambled 0 1 ≠ scrambled (next 0) 1 := by decide
    exact (by decide : (0 : Fin 2) ≠ 1) ((hu 0 h₀).trans (hu 1 h₁).symm)

/-- The twelve-row obstruction disappears when weights are allowed to vanish. -/
theorem twelve_weak_balance :
    ∃ w : Fin (2 * 6) → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ j, (∑ i, if twelve i j then w i else 0) = 1 / 3 := by
  let w : Fin (2 * 6) → ℝ := ![0, 1 / 3, 0, 0, 0, 1 / 3, 0, 0, 0, 1 / 3, 0, 0]
  refine ⟨w, fun i ↦ ?_, ?_, fun j ↦ ?_⟩
  · fin_cases i <;> norm_num [w]
  · norm_num [w, Fin.sum_univ_succ]
  · fin_cases j <;> norm_num [w, twelve, order, start, walk, Fin.sum_univ_succ]

open TDCSG.Smoothing.Horseshoe.Rim

private def samples : Finset ℕ := {0, 1, 3}
private noncomputable def thickness : ℝ := 1 / 10000
private noncomputable def fine : ℝ := 1 / 100000

private theorem thickness_pos : 0 < thickness := by norm_num [thickness]

private theorem thickness_small : thickness ≤ 1 / 100 := by norm_num [thickness]

/-- A consecutive pair and an isolated observation distinguish both sample factors. -/
theorem mixed_sample_endpoints (n : ℕ) (hn : n ≠ 0) :
    SampleMaximum thickness (73 * thickness / 100) n samples 448 ∧
    SampleMaximum thickness (76 * thickness / 100) n samples 448 ∧
    SampleMaximum thickness fine n samples 2916 := by
  have hI : samples.Nonempty := ⟨0, by simp [samples]⟩
  have hc : samples.card = 3 := by decide
  have hr : runs samples = 2 := by decide
  have hlow : 73 * thickness / 100 ≤ 76 * thickness / 100 := by norm_num [thickness]
  have ha := sampled_intermediate thickness_pos le_rfl le_rfl hlow hn hI
  have hb := sampled_intermediate thickness_pos le_rfl hlow le_rfl hn hI
  have hf := sampled_fine thickness_pos thickness_small
    (show 134 * thickness ^ 2 < fine by norm_num [thickness, fine])
    (show fine < thickness / 4 by norm_num [thickness, fine]) hn hI
  exact ⟨by simpa [hc, hr] using ha, by simpa [hc, hr] using hb, by simpa [hc, hr] using hf⟩

/-- Prescribing both sides changes the hidden block count by one for any exterior marks. -/
theorem two_word_gap (c : ℤ → Option Bool) :
    Nat.card ↥(gapWords thickness (-3) 2 true true c) = 41 ∧
    Nat.card ↥(gapWords thickness (-3) 2 true false c) = 40 := by
  constructor
  · simpa using card_gapWords thickness_pos thickness_small (-3) 2 true true c
  · simpa using card_gapWords thickness_pos thickness_small (-3) 2 true false c

/-- A switch and a winding-one stay can differ on the incoming mark alone at one sample. -/
theorem incoming_mark_lost :
    ∃ (p q : Itinerary) (z w : ℤ → ℂ), Orbit thickness z ∧ Orbit thickness w ∧
      Reads thickness p z ∧ Reads thickness q w ∧ upper p 0 = upper q 0 ∧
      mark p 0 = mark q 0 ∧ mark p (-1) ≠ mark q (-1) ∧
      fine < dist (z 0) (w 0) ∧ dist (z 0) (w 0) ≤ 73 * thickness / 100 := by
  obtain ⟨p, hp, hpmark⟩ := exists_mark (s := 1) (by norm_num) (fun _ ↦ some true)
  obtain ⟨q, hq, hqmark⟩ := exists_mark (s := 1) (by norm_num)
    (fun j ↦ if j = -1 then none else some true)
  obtain ⟨z, ⟨hz, hzr⟩, -⟩ := unique_orbit thickness_pos thickness_small p.property
  obtain ⟨w, ⟨hw, hwr⟩, -⟩ := unique_orbit thickness_pos thickness_small q.property
  have hside : upper p 0 = upper q 0 := by simp [upper, hp, hq]
  have hout : mark p 0 = mark q 0 := by simp [hpmark, hqmark]
  have hin : mark p (-1) ≠ mark q (-1) := by simp [hpmark, hqmark]
  refine ⟨p, q, z, w, hz, hw, hzr, hwr, hside, hout, hin, ?_, ?_⟩
  · by_contra! hclose
    have hf : fine < thickness / 4 := by norm_num [thickness, fine]
    exact hin (read_of_dist_lt thickness_pos thickness_small hz hw hzr hwr 0
      (hclose.trans_lt hf)).2.1
  · apply (dist_le_iff_largeStay thickness_pos le_rfl le_rfl
      (by norm_num [thickness]) hz hw hzr hwr 0).mpr
    exact ⟨hside, by simp [hpmark, hqmark, largeStay], congrArg largeStay hout⟩

#print axioms half_slope_counterprobe
#print axioms scrambled_order_counterprobe
#print axioms twelve_weak_balance
#print axioms mixed_sample_endpoints
#print axioms two_word_gap
#print axioms incoming_mark_lost

end ArcRimReview

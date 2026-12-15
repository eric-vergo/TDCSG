/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.SlowResonanceLogistic
public import TDCSG.Walls.PulseCutoff
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Order discrimination near the three-quarter resonance
-/

@[expose] public noncomputable section

namespace TDCSG.Smoothing.SlowResonance

open Finset CollarTransport Walls.PulseDuration Walls.EdgeCrossover Walls.PulseCutoff Real

/-- The two candidate orders may choose phases independently. The receiver
may make up to `t` substitutions under either explanation of the same record. -/
def ambiguous (w d : ℝ) (L t : ℕ) : Prop :=
  ∃ (x y : ℝ) (z : ℕ → Bool),
    errors L (flag 1 (seed w (x/4)) 1 (profile w d 3)) z ≤ t ∧
    errors L (flag 1 (seed w (y/8)) 1 (profile w d 6)) z ≤ t

variable {w d : ℝ} {L t : ℕ}

/-- The drift estimate applies to the substitution threshold itself. -/
theorem ambiguity_bounds (hw : 1 / 3 < w) (hw' : w < 1 / 2) (hd : |d| ≤ 1)
    (hne : d ≠ 0) (n t : ℕ) :
    let D := n * |d|
    let C := curve (8*w) D / |d|
    (ambiguous w d (n*8) t → C ≤ 2*t + 8*(D+1)) ∧
      (C + 8*(D+1) ≤ 2*t → ambiguous w d (n*8) t) := by
  have h := crossover (by linarith : 0 ≤ w) hw' hne n
  constructor
  · rintro ⟨x,y,z,hx,hy⟩
    rw [(logistic hw hw' hd x y).1] at hx
    rw [(logistic hw hw' hd x y).2] at hy
    have hxy : mismatch w d n x y ≤ 2*t := by
      unfold mismatch
      exact_mod_cast common_record_iff.mp ⟨z,hx,hy⟩
    exact (h.1 x y).trans (add_le_add hxy le_rfl)
  intro ht
  obtain ⟨y,hy⟩ := h.2
  refine ⟨y,y,?_⟩
  rw [(logistic hw hw' hd y y).1, (logistic hw hw' hd y y).2, common_record_iff]
  have h' := hy.trans ht
  unfold mismatch at h'
  exact_mod_cast h'

/-- The extremal four/eight pair is physically realized at orders three and six. -/
theorem witness :
    flag 1 (seed (9/25) (2/4)) 1 (profile (9/25) 0 3) = pulse 4 2 2 ∧
    flag 1 (seed (9/25) ((69/10)/8)) 1 (profile (9/25) 0 6) = pulse 8 2 6 := by
  have h := logistic (w := 9/25) (d := 0) (by norm_num) (by norm_num) (by norm_num) 2 (69/10)
  rw [h.1, h.2]
  have hc : ∀ j : Fin 8,
      signal (9/25) 2 0 4 j = pulse 4 2 2 j ∧
      signal (9/25) (69/10) 0 8 j = pulse 8 2 6 j := by
    intro j
    fin_cases j <;> norm_num [signal, bit, Int.fract, pulse]
  have hp (a : ℝ) (i : ℕ) (n : ℕ) (hn : n = 4 ∨ n = 8) :
      signal (9/25) a 0 n (i%8) = signal (9/25) a 0 n i := by
    have he : (i:ℝ) = ↑(i%8) + 8*↑(i/8) := by exact_mod_cast (Nat.mod_add_div i 8).symm
    simp only [signal, bit, zero_div, add_zero, mul_one]
    rw [he]
    rcases hn with rfl | rfl
    · rw [show (a + (↑(i%8) + 8*↑(i/8))) / ↑(4:ℕ) =
        (a + ↑(i%8)) / ↑(4:ℕ) + ↑(2 * (i/8) : ℕ) by push_cast; ring,
        Int.fract_add_natCast]
    rw [show (a + (↑(i%8) + 8*↑(i/8))) / ↑(8:ℕ) =
      (a + ↑(i%8)) / ↑(8:ℕ) + ↑(i/8) by push_cast; ring, Int.fract_add_natCast]
  constructor
  · funext i
    rw [← hp _ i _ (.inl rfl), (hc ⟨i%8, by omega⟩).1]
    simp only [pulse]
    congr 2
    omega
  funext i
  rw [← hp _ i _ (.inr rfl), (hc ⟨i%8, by omega⟩).2]
  simp [pulse]

private theorem last_tick (L : ℕ) (a b : ℕ → Bool) :
    errors (L+1) a b ≤ errors L a b + 1 := by
  change count (L+1) (fun i ↦ a i ≠ b i) ≤ count L (fun i ↦ a i ≠ b i) + 1
  rw [count_sum, sum_range_succ, count_sum]
  split_ifs <;> omega

/-- At exact resonance the two smooth orders need precisely the four/eight
branch of the hard cutoff, for arbitrary observation length and error budget. -/
theorem ambiguity_iff : ambiguous (9/25) 0 L t ↔ L < 8*t + 7 := by
  constructor
  · rintro ⟨x,y,z,hx,hy⟩
    have h := logistic (w := 9/25) (d := 0) (by norm_num) (by norm_num) (by norm_num) x y
    rw [h.1] at hx
    rw [h.2] at hy
    have hu := common_record_iff.mp ⟨z,hx,hy⟩
    by_contra! hn
    have hm := (errors_mono hn _ _).trans hu
    have ht := (last_tick _ _ _).trans (Nat.add_le_add_right hm 1)
    rw [show 8*t+7+1 = (t+1)*8 by omega] at ht
    have hl := (resonance (w := 9/25) (by norm_num) (by norm_num) (t+1)).1 x y
    norm_num [mismatch] at hl
    have ht' : (errors ((t+1)*8) (signal (9/25) x 0 4) (signal (9/25) y 0 8) : ℝ) ≤
        2*t + 1 := by exact_mod_cast ht
    linarith
  intro h
  refine ⟨2,69/10,?_⟩
  rw [witness.1, witness.2, common_record_iff, four_eight_witness]
  omega

/-- A substitution budget at the proposed cutoff always distinguishes this pair. -/
theorem cutoff (K t : ℕ) : ¬ambiguous (9/25) 0 (proposed K t) t :=
  fun h ↦ (not_lt_of_ge (le_max_left _ _)) (ambiguity_iff.mp h)

/-- Individual ticks at which the hard arc estimate no longer certifies replay. -/
def risk (L : ℕ) (z : ℂ) (f g : ℝ → ℝ) : Finset ℕ :=
  {i ∈ range L | |dist ((twist 0 f)^[i] z) 1 - 1| ≤
    2 * π * ‖z‖ * (i:ℝ) * |f ‖z‖ - g ‖z‖|}

theorem flips_subset (L : ℕ) (z : ℂ) (f g : ℝ → ℝ) :
    {i ∈ range L | flag 1 z 1 f i ≠ flag 1 z 1 g i} ⊆ risk L z f g := by
  intro i
  simp only [risk, mem_filter]
  exact fun ⟨hi,h⟩ ↦ ⟨hi, le_of_not_gt fun he ↦
    h (OuterEntry.diskFlag_eq ((iterate_distance f g z i).trans_lt he))⟩

/-- At these slowdowns every hard-reference tick from the nominal order
onward is susceptible, even though the two smooth records can be separated. -/
theorem hard_risk (hw : 1 / 3 < w) (hw' : w < 1 / 2) (hd : |d| ≤ 1 / 2)
    (a : ℝ) {n : ℕ} (hn : 0 < n) :
    Ico n L ⊆ risk L (seed w a) (fun _ ↦ 1/n) (profile w d n) := by
  intro i hi
  obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
  refine mem_filter.mpr ⟨mem_range.mpr hi', ?_⟩
  have h : ∀ z : ℂ, |dist z 1 - 1| ≤ ‖z‖ := by
    intro z
    simpa using abs_dist_sub_le z (0:ℂ) 1
  apply (h _).trans
  rw [iterate_twist, sub_zero, zero_add, norm_mul, norm_phase, one_mul, norm_seed hw hw',
    (calibration hw hw' (by linarith : |d| ≤ 1)).2, ← sub_div]
  have hc : 1/6 ≤ 1-speed d := by unfold speed; rw [abs_le] at hd; linarith
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hi'' : (n:ℝ) ≤ i := by exact_mod_cast hi
  rw [abs_of_pos (div_pos (by linarith) hn'), ← mul_div_assoc, le_div_iff₀ hn']
  have hr := (radius_mem hw hw').1
  have hg : 1 ≤ 2 * π * (1-speed d) := by nlinarith [pi_gt_three]
  nlinarith [mul_le_mul_of_nonneg_right hg (show 0 ≤ radius w * i by positivity),
    mul_le_mul_of_nonneg_left hi'' hr.le]

theorem hard_budget_fails (hw : 1 / 3 < w) (hw' : w < 1 / 2) (hd : |d| ≤ 1 / 2)
    (a : ℝ) (K t : ℕ) {n : ℕ} (hn : 0 < n) (hn' : n ≤ 6) :
    t < susceptible (proposed K t) 1 (seed w a) 1 (fun _ ↦ 1/n) (profile w d n) := by
  have h := card_le_card (hard_risk (L := proposed K t) hw hw' hd a hn)
  rw [Nat.card_Ico] at h
  have hl : 8*t+7 ≤ proposed K t := le_max_left _ _
  exact lt_of_lt_of_le (by omega) h

private theorem phase_table (u v : ℝ) (hu : 19 / 10 < u) (hu' : u ≤ 21 / 10)
    (hv : 689 / 100 ≤ v) (hv' : v ≤ 699 / 100) (j : Fin 8) :
    bit (9/25) ((u+j.val)/4) =
      (if u < 2 ∧ j.val = 6 then false else pulse 4 2 2 j) ∧
    bit (9/25) ((v+j.val)/8) = pulse 8 2 6 j ∨ u < 2 ∧ j.val ≠ 6 := by
  by_cases h : u < 2 ∧ j.val ≠ 6
  · exact Or.inr h
  left
  by_cases he : u < 2
  · have hj : j.val = 6 := by by_contra hn; exact h ⟨he,hn⟩
    simp only [bit, Int.fract, hj, pulse]
    rw [show ⌊(u + ↑(6:ℕ))/4⌋ = 1 from Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith),
      show ⌊(v + ↑(6:ℕ))/8⌋ = 1 from Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)]
    norm_num [he]
    constructor <;> linarith
  have hx : ⌊(u+j.val)/4⌋ = ((2+j.val)/4 : ℕ) := by
    rw [Int.floor_eq_iff]
    fin_cases j <;> norm_num <;> constructor <;> linarith
  have hy : ⌊(v+j.val)/8⌋ = ((6+j.val)/8 : ℕ) := by
    rw [Int.floor_eq_iff]
    fin_cases j <;> norm_num <;> constructor <;> linarith
  simp only [bit, Int.fract, hx, hy, pulse]
  fin_cases j <;> norm_num [he] <;> constructor <;> linarith

/-- A negative drift of arbitrarily small size can defeat the exact four/eight
length. The last short hit disappears while all preceding bits are unchanged. -/
theorem detuned_collision {e : ℝ} (he : 0 < e) (ht : (8 * t + 6 : ℝ) * e < 1 / 10) :
    ambiguous (9/25) (-8*e) (8*t+7) t := by
  let x : ℝ := 2 + (8*t+11/2)*e
  let y : ℝ := 699/100
  have h₀ : e < 1/10 := by nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have hc := logistic (w := 9/25) (d := -8*e) (by norm_num) (by norm_num)
    (by rw [abs_le]; constructor <;> linarith) x y
  refine ⟨x,y,?_⟩
  rw [hc.1, hc.2, common_record_iff]
  apply le_trans _ (show errors (8*t+6) (pulse 4 2 2) (pulse 8 2 6) ≤ 2*t by
    rw [four_eight_witness]; omega)
  apply card_le_card
  intro i
  simp only [mem_filter, mem_range]
  rintro ⟨hi,h⟩
  have hi' : (i : ℝ) ≤ 8*t+6 := by exact_mod_cast (show i ≤ 8*t+6 by omega)
  have h₁ := mul_le_mul_of_nonneg_right hi' he.le
  have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) he.le
  have h₃ := mul_nonneg (Nat.cast_nonneg (α := ℝ) t) he.le
  have htable := phase_table (x-i*e) (y-i*e) (by unfold x; linarith) (by unfold x; linarith)
    (by unfold y; linarith) (by unfold y; linarith) ⟨i%8, by omega⟩
  have hmod : (i:ℝ) = ↑(i%8) + 8*↑(i/8) := by exact_mod_cast (Nat.mod_add_div i 8).symm
  have hs : signal (9/25) x (-8*e) 4 i = bit (9/25) ((x-i*e+↑(i%8))/4) := by
    unfold signal bit
    push_cast
    simp only [show (x+i*(1+ -8*e/8))/4 = (x-i*e+↑(i%8))/4 + ↑(2*(i/8):ℕ) by
      push_cast; linarith, Int.fract_add_natCast]
  have hl : signal (9/25) y (-8*e) 8 i = bit (9/25) ((y-i*e+↑(i%8))/8) := by
    unfold signal bit
    push_cast
    simp only [show (y+i*(1+ -8*e/8))/8 = (y-i*e+↑(i%8))/8 + ↑(i/8) by linarith,
      Int.fract_add_natCast]
  rw [hs,hl] at h
  simp only at htable
  by_cases hj : i = 8*t+6
  · have hp : x-i*e < 2 := by rw [hj]; unfold x; push_cast; linarith
    have hq : i%8 = 6 := by omega
    rw [hq] at h htable
    norm_num [hp,pulse] at htable
    exact (h (htable.1.trans htable.2.symm)).elim
  have hp : ¬x-i*e < 2 := by
    have hi'' : (i:ℝ) ≤ 8*t+5 := by exact_mod_cast (show i ≤ 8*t+5 by omega)
    unfold x
    linarith [mul_le_mul_of_nonneg_right hi'' he.le]
  simp only [hp, false_and, ite_false, or_false] at htable
  rw [htable.1, htable.2] at h
  have hr : pulse 4 2 2 (i%8) = pulse 4 2 2 i := by simp only [pulse]; congr 2; omega
  have hr' : pulse 8 2 6 (i%8) = pulse 8 2 6 i := by simp [pulse]
  rw [hr, hr'] at h
  exact ⟨by omega, h⟩

end TDCSG.Smoothing.SlowResonance

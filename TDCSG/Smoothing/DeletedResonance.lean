/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.SlowResonance
public import TDCSG.Walls.DeletedPulseTest
import TDCSG.Walls.DeletedPulseBounds

/-!
# One lost observation at the three-quarter resonance
-/

@[expose] public section

namespace TDCSG.Smoothing.DeletedResonance

open SlowResonance CollarTransport Walls.DeletedPulse Walls.EdgeCrossover Walls.PulseDuration

/-- Each candidate can lose one reading and change at most `t` surviving bits.
The nominal length `L` counts the lost tick. -/
def lost (L t : ℕ) : Prop :=
  ∃ (x y : ℝ) (d e : ℕ) (z : ℕ → Bool), d < L ∧ e < L ∧
    errors (L - 1) (dropTick d (flag 1 (seed (9 / 25) (x / 4)) 1 (profile (9 / 25) 0 3))) z ≤ t ∧
    errors (L - 1) (dropTick e (flag 1 (seed (9 / 25) (y / 8)) 1 (profile (9 / 25) 0 6))) z ≤ t

variable {p a b d e u v t L : ℕ}

private theorem pulse_eq {x : ℝ} (hp : 0 < p) (ha : 0 ≤ x) (hb : x < 1)
    (hl : (u : ℝ) - 1 + x ≤ 9 / 25 * p) (hu : 9 / 25 * p < u + x) (a : ℕ) :
    signal (9 / 25) (a + x) 0 p = pulse p u a := by
  funext i
  simp only [signal, bit, zero_div, add_zero, mul_one, pulse]
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h : (↑(i + a : ℕ) : ℝ) = ↑((i + a) % p) + p * ↑((i + a) / p) := by
    exact_mod_cast (Nat.mod_add_div (i + a) p).symm
  have he : ((a : ℝ) + x + i) / p =
      (↑((i + a) % p) + x) / p + ↑((i + a) / p) := by
    push_cast at h
    field_simp
    linarith
  rw [he, Int.fract_add_natCast, Int.fract_eq_self.mpr ⟨by positivity,
    (div_lt_one hp').mpr (by
      have hm : (↑((i + a) % p) : ℝ) + 1 ≤ p := by exact_mod_cast Nat.mod_lt _ hp
      linarith)⟩]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq, div_le_iff₀ hp']
  constructor
  · intro h'
    by_contra! hh
    have : (u : ℝ) ≤ ↑((i + a) % p) := by exact_mod_cast hh
    linarith
  · intro h'
    have : (↑((i + a) % p) : ℝ) + 1 ≤ u := by exact_mod_cast h'
    linarith

private theorem register (x : ℝ) (hp : 0 < p) :
    ∃ (a : ℕ) (y : ℝ), a < p ∧ 0 ≤ y ∧ y < 1 ∧
      signal (9 / 25) x 0 p = signal (9 / 25) (a + y) 0 p := by
  let t := Int.fract (x / p) * p
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have ht : 0 ≤ t := mul_nonneg (Int.fract_nonneg _) hp'.le
  have hu : t < p := mul_lt_of_lt_one_left hp' (Int.fract_lt_one _)
  refine ⟨⌊t⌋₊, t - ⌊t⌋₊, (Nat.floor_lt ht).mpr hu, sub_nonneg.mpr (Nat.floor_le ht),
    by linarith [Nat.lt_floor_add_one t], ?_⟩
  rw [add_sub_cancel]
  funext i
  simp only [signal, bit, zero_div, add_zero, mul_one]
  rw [show (x + ↑i) / p = (t + ↑i) / p + ↑⌊x / p⌋ by
    unfold t Int.fract
    field_simp
    ring, Int.fract_add_intCast]

private theorem pulses (x y : ℝ) :
    ∃ u v a b : ℕ, (u = 1 ∨ u = 2) ∧ (v = 2 ∨ v = 3) ∧ a < 4 ∧ b < 8 ∧
      signal (9 / 25) x 0 4 = pulse 4 u a ∧ signal (9 / 25) y 0 8 = pulse 8 v b := by
  obtain ⟨a, s, ha, hs, hs', ex⟩ := register x (show 0 < 4 by decide)
  obtain ⟨b, r, hb, hr, hr', ey⟩ := register y (show 0 < 8 by decide)
  let u := if s ≤ 11 / 25 then 2 else 1
  let v := if r ≤ 22 / 25 then 3 else 2
  refine ⟨u, v, a, b, by unfold u; split <;> simp, by unfold v; split <;> simp, ha, hb,
    ex.trans (pulse_eq (by decide) hs hs' ?_ ?_ a),
    ey.trans (pulse_eq (by decide) hr hr' ?_ ?_ b)⟩
  all_goals first | unfold u | unfold v
  all_goals split <;> norm_num <;> linarith

private def baseCheck (t : ℕ) := (List.range 4).all fun a ↦ (List.range 8).all fun b ↦
  [1, 2].all fun u ↦ [2, 3].all fun v ↦
    decide (2 * t < scan (2 * t) (pulse 4 u a) (pulse 8 v b) (8 * t + 12) 0 0 0 0)

private theorem base (ht : t ≤ 1) (hu : u = 1 ∨ u = 2) (hv : v = 2 ∨ v = 3)
    (ha : a < 4) (hb : b < 8) (hd : d < 8 * t + 13) (he : e < 8 * t + 13) :
    2 * t < errors (8 * t + 12) (dropTick d (pulse 4 u a)) (dropTick e (pulse 8 v b)) := by
  have h : baseCheck t = true := by interval_cases t <;> decide +kernel
  simp only [baseCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact (scan_iff _ _ _ _).mp (h a ha b hb u (by simpa) v (by simpa)) d hd e he

private theorem block (hu : u = 1 ∨ u = 2) (hv : v = 2 ∨ v = 3) (a b : ℕ) :
    2 ≤ errors 8 (pulse 4 u a) (pulse 8 v b) := by
  have h : ∀ (i : Fin 4) (j : Fin 8) (k : Fin 2) (l : Fin 2),
      2 ≤ errors 8 (pulse 4 (k.val + 1) i.val) (pulse 8 (l.val + 2) j.val) := by
    decide +kernel
  have period (p w i : ℕ) : pulse p w (i % p) = pulse p w i := by
    funext j
    simp [pulse, Nat.add_mod_mod]
  simpa only [period, Nat.sub_add_cancel (show 1 ≤ u by omega),
    Nat.sub_add_cancel (show 2 ≤ v by omega)] using
    h ⟨a % 4, by omega⟩ ⟨b % 8, by omega⟩ ⟨u - 1, by omega⟩ ⟨v - 2, by omega⟩

private theorem split_errors (x y : ℕ → Bool) (s i : ℕ) :
    errors (s + i) x y = errors s x y + errors i (fun j ↦ x (s + j)) (fun j ↦ y (s + j)) := by
  change count _ _ = count _ _ + count _ _
  rw [count_sum, count_sum, count_sum, Finset.sum_range_add]

private theorem congr_errors {L : ℕ} {x y x' y' : ℕ → Bool} (hx : ∀ i < L, x i = x' i)
    (hy : ∀ i < L, y i = y' i) : errors L x y = errors L x' y' := by
  unfold errors
  congr 1
  apply Finset.filter_congr
  intro j hj
  rw [hx j (Finset.mem_range.mp hj), hy j (Finset.mem_range.mp hj)]

private def shrink (s d : ℕ) := if d ≤ s then d else d - 8

private theorem compress {s : ℕ} (hd : d ≤ s ∨ s + 8 ≤ d) (he : e ≤ s ∨ s + 8 ≤ e)
    (hu : u = 1 ∨ u = 2) (hv : v = 2 ∨ v = 3) (a b r : ℕ) :
    errors (s + r) (dropTick (shrink s d) (pulse 4 u a))
        (dropTick (shrink s e) (pulse 8 v b)) + 2 ≤
      errors (s + 8 + r) (dropTick d (pulse 4 u a)) (dropTick e (pulse 8 v b)) := by
  have first (p u a d : ℕ) (h : d ≤ s ∨ s + 8 ≤ d) (j : ℕ) (hj : j < s) :
      dropTick (shrink s d) (pulse p u a) j = dropTick d (pulse p u a) j := by
    simp only [dropTick, Function.comp_apply, tick, shrink]
    split_ifs <;> first | rfl | omega
  have last (p u a d : ℕ) (hp : p = 4 ∨ p = 8) (h : d ≤ s ∨ s + 8 ≤ d) (j : ℕ) (_ : j < r) :
      dropTick (shrink s d) (pulse p u a) (s + j) = dropTick d (pulse p u a) (s + 8 + j) := by
    simp only [dropTick, Function.comp_apply, tick, shrink, pulse]
    rcases hp with rfl | rfl <;> congr 2 <;> split_ifs <;> omega
  have middle (p u a d : ℕ) (h : d ≤ s ∨ s + 8 ≤ d) (j : ℕ) (hj : j < 8) :
      dropTick d (pulse p u a) (s + j) = pulse p u (tick d s + a) j := by
    simp only [dropTick, Function.comp_apply, tick, pulse]
    congr 3
    split_ifs <;> omega
  rw [split_errors _ _ s r, split_errors _ _ (s + 8) r, split_errors _ _ s 8,
    congr_errors (first 4 u a d hd) (first 8 v b e he),
    congr_errors (last 4 u a d (.inl rfl) hd) (last 8 v b e (.inr rfl) he),
    congr_errors (middle 4 u a d hd) (middle 8 v b e he)]
  have H := block hu hv (tick d s + a) (tick e s + b)
  omega

/-- The four/eight pulses of widths one or two and two or three
always separate at the nominal duration `8 * t + 13`. -/
theorem pulse_bound (hu : u = 1 ∨ u = 2) (hv : v = 2 ∨ v = 3)
    (ha : a < 4) (hb : b < 8) (hd : d < 8 * t + 13) (he : e < 8 * t + 13) :
    2 * t < errors (8 * t + 12) (dropTick d (pulse 4 u a)) (dropTick e (pulse 8 v b)) := by
  induction t generalizing d e with
  | zero => exact base (by decide) hu hv ha hb hd he
  | succ t ih =>
    by_cases ht : t = 0
    · exact base (by omega) hu hv ha hb hd he
    obtain ⟨s, hs, h₁, h₂⟩ : ∃ s ≤ 16, (d ≤ s ∨ s + 8 ≤ d) ∧ (e ≤ s ∨ s + 8 ≤ e) := by
      by_cases h : (d ≤ 0 ∨ 8 ≤ d) ∧ (e ≤ 0 ∨ 8 ≤ e)
      · exact ⟨0, by omega⟩
      by_cases h' : (d ≤ 8 ∨ 16 ≤ d) ∧ (e ≤ 8 ∨ 16 ≤ e)
      · exact ⟨8, by omega⟩
      exact ⟨16, by omega⟩
    have H := ih (d := shrink s d) (e := shrink s e)
      (by unfold shrink; split <;> omega) (by unfold shrink; split <;> omega)
    have C := compress h₁ h₂ hu hv a b (8 * t + 12 - s)
    rw [show s + (8 * t + 12 - s) = 8 * t + 12 by omega,
      show s + 8 + (8 * t + 12 - s) = 8 * (t + 1) + 12 by omega] at C
    omega

private theorem truncate (x y : ℕ → Bool) (d e L : ℕ) :
    errors L (dropTick (min d L) x) (dropTick (min e L) y) =
      errors L (dropTick d x) (dropTick e y) := by
  apply congr_errors <;> intro i hi <;> simp [dropTick, tick, hi]

/-- The exact duration with a single unlocated deletion at zero drift.
The observer receives `L - 1` readings. -/
theorem lost_iff (hL : 0 < L) : lost L t ↔ L < 8 * t + 13 := by
  have h := logistic (w := 9 / 25) (d := 0) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · rintro ⟨x, y, d, e, z, -, -, hx, hy⟩
    obtain ⟨u, v, a, b, hu, hv, ha, hb, h₁, h₂⟩ := pulses x y
    rw [(h x y).1, h₁] at hx
    rw [(h x y).2, h₂] at hy
    by_contra! h'
    have H := pulse_bound hu hv ha hb (t := t) (d := min d (8 * t + 12))
      (e := min e (8 * t + 12)) (by omega) (by omega)
    rw [truncate] at H
    exact H.not_ge ((errors_mono (by omega : 8 * t + 12 ≤ L - 1) _ _).trans
      (common_record_iff.mp ⟨z, hx, hy⟩))
  · intro hl
    let x := (↑(0 : ℕ) : ℝ) + 9 / 10
    let y := (↑(1 : ℕ) : ℝ) + 9 / 10
    have h₁ : signal (9 / 25) x 0 4 = pulse 4 1 0 :=
      pulse_eq (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _
    have h₂ : signal (9 / 25) y 0 8 = pulse 8 2 1 :=
      pulse_eq (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _
    have H := (errors_mono (by omega : L - 1 ≤ 8 * t + 11) _ _).trans (four_eight t).le
    rw [← truncate] at H
    obtain ⟨z, hx, hy⟩ := common_record_iff.mpr H
    refine ⟨x, y, min 4 (L - 1), min 7 (L - 1), z, by omega, by omega, ?_, ?_⟩
    · rwa [(h x y).1, h₁]
    · rwa [(h x y).2, h₂]

end TDCSG.Smoothing.DeletedResonance

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.DetunedLoss
public import TDCSG.Walls.DeletedThreshold

/-!
# Period and order of calibrated disk flags

A closed gate on a rational rotation reads a proper nonempty interval of residues
when the gate spans at least one grid spacing and its complement spans more than one.
Its unique first residue detects every nonzero shift.
-/

@[expose] public section

namespace TDCSG.Smoothing.RegisteredPeriod

open DriftIndices SlowResonance Walls.DeletedPulse

variable {a n : ℕ} {w δ : ℝ}

private theorem perm (b : ℕ) (hn : 0 < n) (ha : a.Coprime n) :
    ((List.range n).map fun i ↦ (b + i * a) % n).Perm (List.range n) := by
  have hd : ((List.range n).map fun i ↦ (b + i * a) % n).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj h
    exact (Nat.ModEq.cancel_right_of_coprime ha.symm
      (Nat.ModEq.add_left_cancel' b h)).eq_of_lt_of_lt (List.mem_range.mp hi) (List.mem_range.mp hj)
  have hs : ((List.range n).map fun i ↦ (b + i * a) % n) ⊆ List.range n := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
    exact List.mem_range.mpr (Nat.mod_lt _ hn)
  obtain ⟨l, hp, hl⟩ := List.subperm_of_subset hd hs
  rw [hl.eq_of_length (by rw [hp.length_eq, List.length_map])] at hp
  exact hp.symm

private theorem grid (hn : 0 < n) (s : ℝ) (a : ℕ) (w : ℝ) :
    ∃ (b : ℕ) (f : ℝ), 0 ≤ f ∧ f < 1 ∧ ∀ i : ℕ,
      bit w (s + i * (a : ℝ) / n) = decide (↑((b + i * a) % n) + f ≤ w * n) := by
  let t := Int.fract s * n
  have ht : 0 ≤ t := by unfold t; positivity
  let b := ⌊t⌋₊
  let f := t - b
  have hf : 0 ≤ f := sub_nonneg.mpr (Nat.floor_le ht)
  have hf' : f < 1 := by unfold f b; linarith [Nat.lt_floor_add_one t]
  refine ⟨b, f, hf, hf', fun i ↦ ?_⟩
  let j := b + i * a
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm : (↑(j % n) : ℝ) + 1 ≤ n := by exact_mod_cast Nat.mod_lt j hn
  have he : s + i * (a : ℝ) / n = (↑(j % n) + f) / n + ↑(j / n) + ↑⌊s⌋ := by
    have hj : (↑(j % n) : ℝ) + n * ↑(j / n) = b + (i : ℝ) * a := by
      exact_mod_cast Nat.mod_add_div j n
    unfold f t Int.fract
    field_simp
    linarith
  rw [bit, he, Int.fract_add_intCast, Int.fract_add_natCast, Int.fract_eq_self.mpr
    ⟨by positivity, (div_lt_one hn').mpr (by linarith)⟩]
  exact decide_eq_decide.mpr (div_le_iff₀ hn')

/-- A reduced rational rotation has the same least period as its closed binary flag
if the gate always contains some, but not all, residues. -/
theorem bit_period_iff (hn : 0 < n) (ha : a.Coprime n)
    (hw : 1 ≤ w * n) (hw' : w * n < (n : ℝ) - 1) (s : ℝ) (k : ℕ) :
    (∀ i : ℕ, bit w (s + ↑(i + k) * a / n) = bit w (s + i * (a : ℝ) / n)) ↔ n ∣ k := by
  obtain ⟨b, f, hf, hf', hgrid⟩ := grid hn s a w
  simp only [hgrid, Nat.add_mul, ← add_assoc]
  constructor
  · intro h
    let r := k * a % n
    have step (j : ℕ) (hj : j < n) :
        ↑((j + r) % n) + f ≤ w * n ↔ ↑j + f ≤ w * n := by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp
        ((perm b hn ha).mem_iff.mpr (List.mem_range.mpr hj))
      unfold r
      rw [Nat.mod_add_mod, Nat.add_mod_mod]
      exact decide_eq_decide.mp (h i)
    apply ha.symm.dvd_of_dvd_mul_right
    apply Nat.dvd_of_mod_eq_zero
    change r = 0
    by_contra hr
    have hr' : r < n := Nat.mod_lt _ hn
    have h₀ := (step 0 hn).mpr (by simp; linarith)
    rw [zero_add, Nat.mod_eq_of_lt hr'] at h₀
    have hm := step (n - 1) (by omega)
    rw [show n - 1 + r = r - 1 + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show r - 1 < n by omega), Nat.cast_sub (show 1 ≤ n by omega)] at hm
    have H := hm.mp ((add_le_add_left (Nat.cast_le.mpr (Nat.sub_le r 1)) f).trans h₀)
    norm_num at H
    linarith
  intro h i
  rw [show (b + i * a + k * a) % n = (b + i * a) % n from
    Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left h a)]

private theorem signal_period (hn : 3 ≤ n) (ha : a.Coprime n) {p : ℕ}
    (hr : (1 + δ / 8) / p = (a : ℝ) / n) (x : ℝ) (k : ℕ) :
    (∀ i, signal (9 / 25) x δ p (i + k) = signal (9 / 25) x δ p i) ↔ n ∣ k := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have he (i : ℕ) : (x + i * (1 + δ / 8)) / p = x / p + i * (a : ℝ) / n := by
    rw [add_div, mul_div_assoc, hr, mul_div_assoc]
  simp only [signal, he]
  exact bit_period_iff (by omega) ha (by linarith) (by linarith) _ _

/-- At a common initial angle, an order-three tick advances by two order-six ticks. -/
theorem matched (hδ : |δ| ≤ 1) (x : ℝ) (i : ℕ) :
    short δ x i = long δ (2 * x) (2 * i) := by
  have h := logistic (w := 9 / 25) (by norm_num) (by norm_num) hδ x (2 * x)
  rw [short, long, h.1, h.2, signal, signal]
  congr 1
  push_cast
  ring

/-- A reduced order-six rate with odd denominator makes both binary periods exact.
Phases need not be matched. -/
theorem periods (hδ : |δ| ≤ 1) (hn : 3 ≤ n) (ho : Odd n) (ha : a.Coprime n)
    (hr : (1 + δ / 8) / 8 = (a : ℝ) / n) (x y : ℝ) (k : ℕ) :
    ((∀ i, short δ x (i + k) = short δ x i) ↔ n ∣ k) ∧
    ((∀ i, long δ y (i + k) = long δ y i) ↔ n ∣ k) := by
  have h := logistic (w := 9 / 25) (by norm_num) (by norm_num) hδ x y
  rw [short, long, h.1, h.2]
  refine ⟨signal_period hn ((Nat.coprime_two_left.mpr ho).mul_left ha) ?_ x k,
    signal_period hn ha ?_ y k⟩
  · push_cast
    rw [mul_div_assoc, ← hr]
    ring
  simpa using hr

/-- At equal initial angles, forgetting the tick labels of a full odd period
makes the two orders indistinguishable. -/
theorem matched_perm (hδ : |δ| ≤ 1) (ho : Odd n) (x : ℝ)
    (hp : ∀ i, long δ (2 * x) (i + n) = long δ (2 * x) i) :
    ((List.range n).map (short δ x)).Perm ((List.range n).map (long δ (2 * x))) := by
  have h : Function.Periodic (long δ (2 * x)) n := hp
  have he : short δ x = fun i ↦ long δ (2 * x) ((0 + i * 2) % n) := by
    funext i
    rw [matched hδ, zero_add, h.map_mod_nat, mul_comm i]
  rw [he]
  simpa only [List.map_map, Function.comp_def] using
    (perm 0 ho.pos (Nat.coprime_two_left.mpr ho)).map (long δ (2 * x))

/-- Negative drift gives reduced rates 56/225 and 28/225. -/
theorem negative_periods (x y : ℝ) (k : ℕ) :
    ((∀ i, short (-8 / 225) x (i + k) = short (-8 / 225) x i) ↔ 225 ∣ k) ∧
    ((∀ i, long (-8 / 225) y (i + k) = long (-8 / 225) y i) ↔ 225 ∣ k) :=
  periods (a := 28) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) x y k

/-- Positive drift gives reduced rates 44/175 and 22/175. -/
theorem positive_periods (x y : ℝ) (k : ℕ) :
    ((∀ i, short (8 / 175) x (i + k) = short (8 / 175) x i) ↔ 175 ∣ k) ∧
    ((∀ i, long (8 / 175) y (i + k) = long (8 / 175) y i) ↔ 175 ∣ k) :=
  periods (a := 22) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) x y k

/-- The ordered sample still separates with one loss and three substitutions,
even though the complete unordered period ties at every matched angle. -/
theorem negative (x : ℝ) :
    ¬ DetunedLoss.lost (-8 / 225) 37 3 ∧
    ((List.range 225).map (short (-8 / 225) x)).Perm
      ((List.range 225).map (long (-8 / 225) (2 * x))) :=
  ⟨mt (DetunedLoss.negative_iff (by decide)).mp (by decide),
    matched_perm (by norm_num) (by decide) x ((negative_periods x (2 * x) 225).2.mpr dvd_rfl)⟩

/-- Positive drift has the same contrast, now with just 33 surviving bits. -/
theorem positive (x : ℝ) :
    ¬ DetunedLoss.lost (8 / 175) 34 3 ∧
    ((List.range 175).map (short (8 / 175) x)).Perm
      ((List.range 175).map (long (8 / 175) (2 * x))) :=
  ⟨mt (DetunedLoss.positive_iff (by decide)).mp (by decide),
    matched_perm (by norm_num) (by decide) x ((positive_periods x (2 * x) 175).2.mpr dvd_rfl)⟩

/-- For a fixed substitution budget the full hard bank through eight and
the resonant smooth pair have the same one-loss threshold exactly from four. -/
theorem threshold_iff (t : ℕ) :
    (∀ L, 0 < L → (Identifies 8 t L ↔ ¬ DeletedResonance.lost L t)) ↔ 4 ≤ t := by
  constructor
  · intro h
    have he := (h (8 * t + 13) (by omega)).mpr
      (mt (DeletedResonance.lost_iff (by omega)).mp (lt_irrefl _))
    rw [eight_threshold_iff, eightDuration, eight] at he
    split_ifs at he <;> omega
  intro ht L hL
  rw [eight_tail_iff ht, DeletedResonance.lost_iff hL, not_lt]

end TDCSG.Smoothing.RegisteredPeriod

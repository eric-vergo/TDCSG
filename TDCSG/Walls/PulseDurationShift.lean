/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PulseDurationBasic

/-!
# Wide pulses at radius two

A shift preserving the short word gives a lower bound using just the width of the long
word. No edge structure or width restriction is needed on the shorter word.
-/

@[expose] public section

namespace TDCSG.Walls.PulseDuration

open Finset

variable {L p n m w a b d K : ℕ} {x y : ℕ → Bool}

private theorem shifted (hx : ∀ i, x (i + p) = x i) {s : ℕ} (hl : s + p ≤ L) :
    errors s y (fun i ↦ y (i + p)) ≤ 2 * errors L x y := by
  let T := {i ∈ range L | x i ≠ y i}
  let S := {i ∈ range s | x (i + p) ≠ y (i + p)}
  have h : #S ≤ #T := by
    apply card_le_card_of_injOn (fun i ↦ i + p)
    · intro i hi
      simp only [S, T, SetLike.mem_coe, mem_filter, mem_range] at hi ⊢
      exact ⟨by omega, hi.2⟩
    exact fun i _ j _ hij ↦ Nat.add_right_cancel hij
  apply le_trans (b := #(T ∪ S)) (card_le_card ?_) ((card_union_le _ _).trans ?_)
  · intro i
    simp only [S, T, mem_filter, mem_range, mem_union, hx]
    grind
  · change #T + #S ≤ 2 * #T
    omega

private theorem one_block (hm : 0 < m) (hy : ∀ i, y i = decide ((i + a) % m < w))
    (hw : d ≤ w) (hw' : w + d ≤ m) (hp : d ≤ p % m) (hp' : p % m + d ≤ m) :
    2 * d ≤ errors m y (fun i ↦ y (i + p)) := by
  let u := min (w - d) (m - p % m - d)
  let v := max w (m - p % m)
  let r (i : ℕ) := if i < d then u + i else v + (i - d)
  let f (i : ℕ) := (r i + (m - a % m)) % m
  have hm' := Nat.mod_lt p hm
  have ha := Nat.mod_lt a hm
  have hr (i : ℕ) (hi : i < 2 * d) :
      (r i < w ∧ w ≤ r i + p % m ∧ r i + p % m < m) ∨
      (w ≤ r i ∧ r i < m ∧ m ≤ r i + p % m ∧ r i + p % m < m + w) := by
    unfold r u v
    split <;> omega
  have hf (i : ℕ) (hi : i < 2 * d) : (f i + a) % m = r i := by
    have := hr i hi
    unfold f
    rw [Nat.mod_add_mod, ← Nat.add_mod_mod, Nat.add_assoc, Nat.sub_add_cancel ha.le,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [← card_range (2 * d)]
  apply card_le_card_of_injOn f
  · intro i hi
    have hil := mem_range.mp hi
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm), ?_⟩
    change y (f i) ≠ y (f i + p)
    rw [hy, hy, add_right_comm, ← Nat.mod_add_mod (f i + a) m p,
      ← Nat.add_mod_mod _ p m, hf i hil]
    rcases hr i hil with h | h
    · rw [Nat.mod_eq_of_lt h.2.2]
      simp [h.1, not_lt.mpr h.2.1]
    · rw [Nat.mod_eq_sub_mod h.2.2.1, Nat.mod_eq_of_lt (by omega)]
      simp [not_lt.mpr h.1, show r i + p % m - m < w by omega]
  · intro i hi j hj hij
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have e : r i = r j := by rw [← hf i hi', ← hf j hj', hij]
    unfold r u v at e
    split_ifs at e <;> omega

/-- Every complete long block left after a short-period shift costs at least `d`
substitutions, provided both runs and both cyclic shift distances are at least `d`. -/
theorem shift_bound (hm : 0 < m) (hx : ∀ i, x (i + p) = x i)
    (hy : ∀ i, y i = decide ((i + a) % m < w))
    (hw : d ≤ w) (hw' : w + d ≤ m) (hp : d ≤ p % m) (hp' : p % m + d ≤ m)
    (hl : b * m + p ≤ L) : b * d ≤ errors L x y := by
  let P := fun i ↦ y i ≠ y (i + p)
  have period (j i : ℕ) : y (j * m + i) = y i := by
    rw [hy, hy i, Nat.add_assoc, Nat.mul_comm j, Nat.mul_add_mod]
  have hc (j : ℕ) : count (j * m) P = j * count m P := by
    induction j with
    | zero => simp [count]
    | succ j ih =>
      rw [Nat.succ_mul, count_sum, sum_range_add, ← count_sum, ih, Nat.succ_mul,
        count_sum m]
      simp only [P, Nat.add_assoc, period]
  have hu : count (b * m) P ≤ 2 * errors L x y := shifted hx hl
  rw [hc] at hu
  have hb : 2 * d ≤ count m P := one_block hm hy hw hw' hp hp'
  have := (Nat.mul_le_mul_left b hb).trans hu
  rw [Nat.mul_left_comm] at this
  omega

private theorem crossing (hd : 0 < d) (hn : 0 < n) (hnm : n < m) (hm : 3 * d ≤ m) :
    ∃ j ≤ d, d ≤ j * n % m ∧ j * n % m + d ≤ m := by
  have small (r : ℕ) (hr : 0 < r) (hr' : r < d) :
      ∃ j ≤ d, d ≤ j * r ∧ j * r + d ≤ m := by
    have he : ∃ j, d ≤ j * r := ⟨d, Nat.le_mul_of_pos_right _ hr⟩
    let j := Nat.find he
    have h : d ≤ j * r := Nat.find_spec he
    refine ⟨j, Nat.find_min' he (Nat.le_mul_of_pos_right _ hr), h, ?_⟩
    have hj : j ≠ 0 := by rintro h'; rw [h', Nat.zero_mul] at h; omega
    have ht : ¬d ≤ (j - 1) * r := Nat.find_min he (by change j - 1 < j; omega)
    rw [Nat.sub_mul, Nat.one_mul] at ht
    omega
  by_cases h : n < d
  · obtain ⟨j, hj, hl, hu⟩ := small n hn h
    exact ⟨j, hj, by rw [Nat.mod_eq_of_lt (by omega : j * n < m)]; exact ⟨hl, hu⟩⟩
  by_cases h' : m - n < d
  · obtain ⟨j, hj, hl, hu⟩ := small (m - n) (by omega) h'
    have he : j * n + j * (m - n) = j * m := by rw [← Nat.mul_add, Nat.add_sub_of_le hnm.le]
    have eq : j * n = (m - j * (m - n)) + (j - 1) * m := by
      rw [Nat.sub_mul, Nat.one_mul]
      have hj' : 0 < j := Nat.pos_of_mul_pos_right (by omega : 0 < j * (m - n))
      have := Nat.le_mul_of_pos_left m hj'
      omega
    refine ⟨j, hj, ?_⟩
    rw [eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨1, hd, ?_⟩
  rw [Nat.one_mul, Nat.mod_eq_of_lt hnm]
  omega

private theorem multiple (hx : ∀ i, x (i + n) = x i) (j i : ℕ) : x (i + j * n) = x i := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_mul, ← Nat.add_assoc, hx, ih]

/-- At radius two both runs of the long word occupy at least one fifth of the cycle.
With `2 * b * K` observations the separation grows quadratically in `b` up to `b = K`,
then linearly in the length. -/
theorem wide_bound (hn : 3 ≤ n) (hnm : n < m) (hm : m ≤ K)
    (hx : ∀ i, x (i + n) = x i) (hy : ∀ i, y i = decide ((i + a) % m < w))
    (hw : m ≤ 5 * w) (hw' : 5 * w ≤ 4 * m) (hl : 2 * (b * K) ≤ L) :
    b * min b K ≤ 10 * errors L x y := by
  by_cases hb : b = 0
  · simp [hb]
  let d := min b ((m + 4) / 5)
  have hd : 0 < d ∧ 3 * d ≤ m ∧ d ≤ w ∧ w + d ≤ m ∧ d ≤ b := by unfold d; omega
  obtain ⟨j, hj, hp, hp'⟩ := crossing hd.1 (by omega : 0 < n) hnm hd.2.1
  have hfix := multiple hx j
  let c := b * K / m
  have hc : c * m ≤ b * K := Nat.div_mul_le_self _ _
  have hbc : b ≤ c := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (Nat.mul_le_mul_left b hm)
  have htime : c * m + j * n ≤ L := by
    have := Nat.mul_le_mul (by omega : j ≤ b) (by omega : n ≤ K)
    omega
  have hu := shift_bound (by omega) hfix hy hd.2.2.1 hd.2.2.2.1 hp hp' htime
  by_cases h : d = b
  · have := Nat.mul_le_mul hbc (show min b K ≤ d by omega)
    omega
  have hcap : m ≤ 5 * d := by unfold d at *; omega
  have hcmp : b * K < c * m + m := Nat.lt_div_mul_add (by omega)
  have hm' : m ≤ c * m := Nat.le_mul_of_pos_left _ (by omega)
  have hmul := Nat.mul_le_mul_left c hcap
  rw [Nat.mul_left_comm] at hmul
  have := Nat.mul_le_mul_left b (min_le_right b K)
  omega

/-- For every long period except five, the aperture forces mismatch density at least
one quarter up to a finite endpoint loss. At five the smallest width is only one. -/
theorem linear_bound (hn : 3 ≤ n) (hnm : n < m) (hm : m ≠ 5)
    (hx : ∀ i, x (i + n) = x i) (hy : ∀ i, y i = decide ((i + a) % m < w))
    (hw : m / 3 ≤ w) (hw' : w ≤ (m + 1) / 2) :
    L ≤ 4 * errors L x y + m / 3 * n + m := by
  obtain ⟨j, hj, hp, hp'⟩ :=
    crossing (by omega : 0 < m / 3) (by omega : 0 < n) hnm (by omega)
  have hjn := Nat.mul_le_mul_right n hj
  by_cases h : L < j * n
  · omega
  let c := (L - j * n) / m
  have h₁ : c * m ≤ L - j * n := Nat.div_mul_le_self _ _
  have h₂ : L - j * n < c * m + m := Nat.lt_div_mul_add (by omega)
  have h₃ := shift_bound (by omega) (multiple hx j) hy hw (by omega) hp hp'
    (by omega : c * m + j * n ≤ L)
  have h₄ := Nat.mul_le_mul_left c (by omega : m ≤ 4 * (m / 3))
  rw [Nat.mul_left_comm] at h₄
  omega

end TDCSG.Walls.PulseDuration

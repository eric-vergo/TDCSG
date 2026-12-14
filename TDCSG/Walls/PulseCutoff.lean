/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PulseCutoffBlocks
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Excluding nonadjacent periods at radius two
-/

@[expose] public section

namespace TDCSG.Walls.PulseCutoff

open PulseDuration EdgeCrossover

variable {L n m u v a b d j k t q : ℕ}

private theorem split_cost (hk : 2 ≤ k) (ht : 4 * t + 1 < (k + 1) ^ 2) :
    2 * t < 4 * (k / 2) * ((k + 1) / 2) := by
  by_cases h : k = 2
  · subst k
    norm_num at ht ⊢
    omega
  have h₁ : k ≤ 2 * (k / 2) + 1 := by omega
  have h₂ : k ≤ 2 * ((k + 1) / 2) := by omega
  by_cases h' : k = 3
  · subst k
    norm_num at ht ⊢
    omega
  have h₃ : 4 ≤ k := by omega
  nlinarith only [ht, Nat.mul_le_mul_right k h₁, Nat.mul_le_mul_left (k / 2) h₂,
    Nat.mul_le_mul_right k h₃]

private theorem crossing_cost_int (m k j d t : ℤ) (hm : 96 ≤ m) (hd : m ≤ 3 * d + 2)
    (hj : 12 * j ≤ m + 9) (hk : 2 * j ≤ k) (hk' : m ≤ 6 * k + 2)
    (ht : 4 * t + 1 < (k + 1) ^ 2) (ht' : 8 * t < (k + 1) * m) :
    2 * t < (k - j) * d := by
  have hl : 12 * k * m - m ^ 2 ≤ 36 * (k - j) * d + 24 * k + 9 * m := by
    nlinarith only [mul_nonneg (show 0 ≤ k - j by omega) (show 0 ≤ 3 * d + 2 - m by omega),
      mul_nonneg (show 0 ≤ m + 9 - 12 * j by omega) (show 0 ≤ m by omega),
      mul_nonneg (show 0 ≤ m + 9 - 12 * j by omega) (show 0 ≤ m - 2 by omega), hm, hj]
  by_cases h : 2 * k ≤ m
  · nlinarith only [hl, h, ht, hm,
      mul_nonneg (show 0 ≤ 6 * k + 2 - m by omega) (show 0 ≤ m - 2 * k by omega),
      mul_nonneg (show 0 ≤ m - 96 by omega) (show 0 ≤ m by omega)]
  · nlinarith only [hl, ht', hm,
      mul_nonneg (show 0 ≤ 2 * k - m by omega) (show 0 ≤ m - 8 by omega),
      mul_nonneg (show 0 ≤ m - 96 by omega) (show 0 ≤ m by omega)]

private theorem tile_cost_int (m k d t : ℤ) (hm : 96 ≤ m) (hd : m ≤ 3 * d + 8)
    (hk : 2 ≤ k) (ht : 4 * t + 1 < (k + 1) ^ 2) (ht' : 8 * t < (k + 1) * m) :
    2 * t < (k - 1) * d := by
  have hl : (k - 1) * (m - 8) ≤ 3 * ((k - 1) * d) := by
    nlinarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ k - 1 by omega)]
  by_cases h : 2 * k ≤ m
  · nlinarith only [hl, ht, hk, hm,
      mul_nonneg (show 0 ≤ m - 2 * k by omega) (show 0 ≤ k - 1 by omega),
      mul_nonneg (show 0 ≤ m - 96 by omega) (show 0 ≤ k - 1 by omega)]
  · nlinarith only [hl, ht', hm,
      mul_nonneg (show 0 ≤ 2 * k - m by omega) (show 0 ≤ m - 32 by omega),
      mul_nonneg (show 0 ≤ m - 96 by omega) (show 0 ≤ m by omega)]

private theorem first_crossing (hd : 0 < d) (hm : 3 * d ≤ m) (hn : 0 < n)
    (hgap : n + 4 ≤ m) (hj : d ≤ 4 * j) :
    ∃ i, i * n ≤ j * m ∧ d ≤ i * n % m ∧ i * n % m + d ≤ m := by
  have hj' : 0 < j := by omega
  have small (r : ℕ) (hr : 0 < r) (hr' : r < d) : ∃ i, d ≤ i * r ∧ i * r < d + r := by
    have he : ∃ i, d ≤ i * r := ⟨d, Nat.le_mul_of_pos_right _ hr⟩
    let i := Nat.find he
    have h : d ≤ i * r := Nat.find_spec he
    have hi : i ≠ 0 := by rintro h'; rw [h', Nat.zero_mul] at h; omega
    have ht : ¬d ≤ (i - 1) * r := Nat.find_min he (by change i - 1 < i; omega)
    rw [Nat.sub_mul, Nat.one_mul] at ht
    exact ⟨i, h, by omega⟩
  by_cases h : n < d
  · obtain ⟨i, hi, hi'⟩ := small n hn h
    have := Nat.le_mul_of_pos_left m hj'
    exact ⟨i, by rw [Nat.mod_eq_of_lt (by omega : i * n < m)]; omega⟩
  by_cases h' : m - n < d
  · obtain ⟨i, hi, hi'⟩ := small (m - n) (by omega) h'
    have hij : i ≤ j := by
      by_contra! hji
      have h₁ := Nat.mul_le_mul_right (m - n) (show j + 1 ≤ i by omega)
      rw [Nat.succ_mul] at h₁
      have h₂ := Nat.mul_le_mul_left j (show 4 ≤ m - n by omega)
      rw [Nat.mul_comm j 4] at h₂
      omega
    have he : i * n + i * (m - n) = i * m := by rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
    have eq : i * n = (m - i * (m - n)) + (i - 1) * m := by
      rw [Nat.sub_mul, Nat.one_mul]
      have hi₀ : 0 < i := Nat.pos_of_mul_pos_right (by omega : 0 < i * (m - n))
      have := Nat.le_mul_of_pos_left m hi₀
      omega
    refine ⟨i, Nat.mul_le_mul hij (by omega), ?_⟩
    rw [eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨1, ?_⟩
  have := Nat.le_mul_of_pos_left m hj'
  rw [Nat.one_mul, Nat.mod_eq_of_lt (by omega : n < m)]
  omega

private theorem wide_gap (hn : 3 ≤ n) (hm : 96 ≤ m) (hg : n + 4 ≤ m)
    (hv : AdmissibleWidth m v) (hk : 2 ≤ k) (hl : k * m ≤ L)
    (ht : 4 * t + 1 < (k + 1) ^ 2) (ht' : 8 * t < (k + 1) * m) :
    2 * t < errors L (pulse n u a) (pulse m v b) := by
  let j := min (k / 2) ((m / 3 + 3) / 4)
  let d := min (4 * (k / 2)) (m / 3)
  obtain ⟨i, hi, hp, hp'⟩ := first_crossing (d := d) (j := j)
    (by unfold d; omega) (by unfold d; omega) (by omega) hg (by unfold d j; omega)
  have hj : j ≤ k := by unfold j; omega
  have hL : (k - j) * m + i * n ≤ L := by
    exact (Nat.add_le_add_left hi _).trans (by rwa [← Nat.add_mul, Nat.sub_add_cancel hj])
  obtain ⟨hv, hv'⟩ := hv
  refine lt_of_lt_of_le ?_ (shift_bound (p := i * n) (by omega : 0 < m)
    (fun x ↦ by simp [pulse, Nat.add_right_comm x (i * n)]) (fun _ ↦ rfl)
    (by unfold d; omega : d ≤ v) (by unfold d; omega) hp hp' hL)
  by_cases h : 4 * (k / 2) ≤ m / 3
  · have hd : d = 4 * (k / 2) := by unfold d; omega
    rw [hd, Nat.mul_comm (k - j)]
    exact (split_cost hk ht).trans_le (Nat.mul_le_mul_left _
      (by unfold j; omega : (k + 1) / 2 ≤ k - j))
  have H := crossing_cost_int m k j d t (by omega) (by unfold d; omega)
    (by unfold j; omega) (by unfold j; omega) (by omega) (by exact_mod_cast ht)
    (by exact_mod_cast ht')
  rw [← Int.ofNat_sub hj] at H
  exact_mod_cast H

private theorem near_gap (hm : 96 ≤ m) (hg : n + 2 ≤ m) (hg' : m ≤ n + 3)
    (hu : AdmissibleWidth n u) (hk : 2 ≤ k) (hl : k * m ≤ L)
    (ht : 4 * t + 1 < (k + 1) ^ 2) (ht' : 8 * t < (k + 1) * m) :
    2 * t < errors L (pulse n u a) (pulse m v b) := by
  let d := (m - 6) / 3
  let g := m - n
  let j := (d + g - 1) / g
  have hg₀ : g = 2 ∨ g = 3 := by unfold g; omega
  have hmod (i : ℕ) (hi : i * g < n) : i * m % n = i * g := by
    have he : i * m = i * g + i * n := by
      unfold g
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    rw [he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  obtain ⟨hu, hu'⟩ := hu
  have hj : 0 < j := by unfold j d; rcases hg₀ with h | h <;> rw [h] <;> omega
  by_cases h : j ≤ k / 2
  · have hp (i : ℕ) (hi : j ≤ i) (hi' : i < 2 * j) :
        d ≤ i * m % n ∧ i * m % n + d ≤ n := by
      have he : d ≤ i * g ∧ i * g + d ≤ n := by
        unfold j at hi hi'
        unfold d at *
        rcases hg₀ with h₀ | h₀ <;> rw [h₀] at hi hi' ⊢ <;> omega
      rw [hmod i (by unfold d at *; omega)]
      exact he
    have hc := tile_cost_int m k d t (by omega) (by unfold d; omega) (by omega)
      (by exact_mod_cast ht) (by exact_mod_cast ht')
    rw [show (k : ℤ) - 1 = ↑(k - 1) by omega] at hc
    have hc' : 2 * t < (k - 1) * d := by exact_mod_cast hc
    refine lt_of_lt_of_le (hc'.trans_le (Nat.mul_le_mul_right d
      (by omega : k - 1 ≤ 2 * (k / 2)))) ?_
    exact tiled (by omega) (by omega) hj h (by unfold d; omega) (by unfold d; omega) hp
      ((Nat.mul_le_mul_right m (by omega : 2 * (k / 2) ≤ k)).trans hl)
  let i := (k + 1) / 2
  have hi : i ≤ j := by unfold i; omega
  have he : 2 * i ≤ u ∧ u + 2 * i ≤ n ∧ 2 * i ≤ i * g ∧ i * g + 2 * i ≤ n := by
    unfold j d at hi
    rcases hg₀ with h₀ | h₀ <;> rw [h₀] at hi ⊢ <;> omega
  have hp := hmod i (by unfold i at *; omega)
  have ht₀ : 2 * t < 2 * (k / 2) * (2 * i) := by
    rw [Nat.mul_left_comm (2 * (k / 2)), ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact split_cost hk ht
  exact ht₀.trans_le (paired (j := i) (by omega) (by omega) (by unfold i; omega) he.1 he.2.1
    (by omega) (by omega) (by rwa [show k / 2 + i = k by unfold i; omega]))

/-- For nonadjacent orders with larger period at least 96, the indicated two
budget inequalities suffice for every width and phase. -/
theorem nonadjacent (hn : 3 ≤ n) (hg : n + 2 ≤ m) (hm : 96 ≤ m)
    (hu : AdmissibleWidth n u) (hv : AdmissibleWidth m v) (hq : 2 ≤ q)
    (ht : 4 * t + 1 < (q + 1) ^ 2) (hl : q * m ≤ L) (hl' : 8 * t + 7 ≤ L) :
    2 * t < errors L (pulse n u a) (pulse m v b) := by
  let k := L / m
  have hk : q ≤ k := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr hl
  have hk' : k * m ≤ L := Nat.div_mul_le_self _ _
  have ht₀ := ht.trans_le (Nat.pow_le_pow_left (Nat.succ_le_succ hk) 2)
  have ht₁ : 8 * t < (k + 1) * m := by
    rw [Nat.succ_mul k m]
    exact lt_trans (by omega : 8 * t < L) (Nat.lt_div_mul_add (by omega : 0 < m))
  by_cases h : n + 4 ≤ m
  · exact wide_gap hn hm h hv (hq.trans hk) hk' ht₀ ht₁
  exact near_gap hm hg (by omega) hu (hq.trans hk) hk' ht₀ ht₁

private theorem phase_injective (hm : 3 ≤ m) (hv : AdmissibleWidth m v)
    (ha : a < m) (hb : b < m)
    (he : ∀ i ≤ (2 * m + 2) / 3, pulse m v a i = pulse m v b i) : a = b := by
  obtain ⟨hw, hw'⟩ := hv
  have sep (x y : ℕ) (hx : x < y) (hy : y < m)
      (h : ∀ i ≤ (2 * m + 2) / 3, pulse m v x i = pulse m v y i) : False := by
    have h₀ := h 0 (by omega)
    simp only [pulse, zero_add, Nat.mod_eq_of_lt (hx.trans hy), Nat.mod_eq_of_lt hy,
      decide_eq_decide] at h₀
    by_cases hvy : y < v
    · have h₁ := h (v - y) (by omega)
      simp only [pulse, Nat.sub_add_cancel hvy.le,
        Nat.mod_eq_of_lt (show v - y + x < m by omega),
        Nat.mod_eq_of_lt (show v < m by omega), decide_eq_decide] at h₁
      omega
    · have h₁ := h (m - y) (by omega)
      simp only [pulse, Nat.sub_add_cancel hy.le,
        Nat.mod_eq_of_lt (show m - y + x < m by omega),
        Nat.mod_self, decide_eq_decide] at h₁
      omega
  rcases lt_trichotomy a b with h | h | h
  · exact (sep a b h hb he).elim
  · exact h
  · exact (sep b a h ha (fun i hi ↦ (he i hi).symm)).elim

/-- A clean ambiguity cannot extend beyond one short cycle and the longest long run.
Only the long candidate needs the aperture condition. -/
theorem clean (hn : 3 ≤ n) (hg : n < m) (hv : AdmissibleWidth m v)
    (hl : n + (2 * m + 2) / 3 < L) :
    0 < errors L (pulse n u a) (pulse m v b) := by
  by_contra! h
  have he (i : ℕ) (hi : i < L) : pulse n u a i = pulse m v b i := by
    by_contra hx
    exact (not_lt_of_ge h) (Finset.card_pos.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hx⟩⟩)
  have hm : 0 < m := by omega
  have eq : (n + b) % m = b % m := by
    apply phase_injective (by omega) hv (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)
    intro i hi
    have he' := he (i + n) (by omega)
    have hper : pulse n u a (i + n) = pulse n u a i := by
      simp [pulse, Nat.add_right_comm i n]
    rw [hper, he i (by omega)] at he'
    simpa only [pulse, Nat.add_mod_mod, Nat.add_assoc] using he'.symm
  have h₀ : n ≡ 0 [MOD m] := Nat.ModEq.add_right_cancel' b (by rw [zero_add]; exact eq)
  change n % m = 0 % m at h₀
  rw [Nat.mod_eq_of_lt hg, Nat.zero_mod] at h₀
  omega

/-- The adjacent-order expression, including the long-width correction. -/
def adjacent (K t : ℕ) : ℕ :=
  let q := (4 * t + 1).sqrt
  let h := (q + 1) / 2
  let n := K - 1
  let e := 2 * (t - q * q / 4)
  if e < h then
    q * n + (2 * n + 2) / 3 + e + 1 - (if q % 2 = 1 ∧ K % 3 = 0 then 1 else 0)
  else (q + 1) * n + e - h + 1

/-- The proposed duration for consecutive ticks with a fixed substitution budget. -/
def proposed (K t : ℕ) : ℕ := max (8 * t + 7) (adjacent K t)

/-- The proposed duration contains enough complete periods for the shift bounds. -/
theorem full_blocks (K t : ℕ) : (4 * t + 1).sqrt * K ≤ proposed K t := by
  unfold proposed
  let q := (4 * t + 1).sqrt
  by_cases h : K ≤ 2 * q
  · apply le_max_of_le_left
    have ht : q * q ≤ 4 * t + 1 := Nat.sqrt_le _
    have := Nat.mul_le_mul_left q h
    rw [Nat.mul_left_comm] at this
    exact this.trans (by omega)
  apply le_max_of_le_right
  have hk : q * K = q * (K - 1) + q := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  unfold adjacent
  change q * K ≤ _
  rw [hk]
  dsimp only
  split
  · split <;> unfold q at * <;> omega
  · rw [Nat.succ_mul]
    unfold q at *
    omega

/-- At the proposed duration, no nonadjacent pair with larger period at least
96 has a common received record, even allowing arbitrary phases. -/
theorem large_nonadjacent {K : ℕ} (hn : 3 ≤ n) (hg : n + 2 ≤ m) (hm : 96 ≤ m)
    (hK : m ≤ K) (hu : AdmissibleWidth n u) (hv : AdmissibleWidth m v) :
    2 * t < errors (proposed K t) (pulse n u a) (pulse m v b) := by
  by_cases ht : t = 0
  · subst t
    rw [Nat.mul_zero]
    apply clean hn (by omega) hv
    apply lt_of_lt_of_le _ (le_max_right _ _)
    have h : (4 * 0 + 1 : ℕ).sqrt = 1 := by decide
    simp only [adjacent, h]
    split_ifs <;> omega
  have hq : 2 ≤ (4 * t + 1).sqrt := Nat.le_sqrt.mpr (by omega)
  exact nonadjacent hn hg hm hu hv hq (Nat.lt_succ_sqrt' _)
    ((Nat.mul_le_mul_left _ hK).trans (full_blocks K t)) (le_max_left _ _)

/-- Each order pair can be checked at its smallest applicable cutoff. -/
theorem proposed_mono {K : ℕ} (t : ℕ) (hm : 1 ≤ m) (hK : m ≤ K) :
    proposed m t ≤ proposed K t := by
  rcases hK.eq_or_lt with h | h
  · rw [h]
  apply max_le_max_left
  have hq : 1 ≤ (4 * t + 1).sqrt := Nat.le_sqrt.mpr (by omega)
  have he := Nat.mul_le_mul_left (4 * t + 1).sqrt (show m - 1 + 1 ≤ K - 1 by omega)
  rw [Nat.mul_succ] at he
  have he' := Nat.mul_le_mul_left ((4 * t + 1).sqrt + 1) (show m - 1 ≤ K - 1 by omega)
  unfold adjacent
  dsimp only
  split_ifs <;> omega

/-- If the mismatch density is at least a quarter, a check at the four/eight
length propagates by one common period in the substitution budget. -/
theorem cycle_step (hn : 0 < n) (hm : 0 < m)
    (hd : n.lcm m ≤ 4 * errors (n.lcm m) (pulse n u a) (pulse m v b))
    (ht : 2 * t < errors (8 * t + 7) (pulse n u a) (pulse m v b)) :
    2 * (t + n.lcm m) < errors (8 * (t + n.lcm m) + 7) (pulse n u a) (pulse m v b) := by
  rw [← cyclicDistance_eq, cyclicDistance] at ht ⊢
  rw [show 8 * (t + n.lcm m) + 7 = (8 * t + 7) + 8 * n.lcm m by omega,
    Nat.add_mul_div_right _ _ (Nat.lcm_pos hn hm), Nat.add_mul_mod_self_right, Nat.add_mul]
  omega

/-- At the proposed duration, it suffices to compare adjacent orders and the
fixed list of pairs with larger order below 96. -/
theorem reduction_iff {K : ℕ} :
    EdgeCrossover.Identifies K t (proposed K t) ↔
      ∀ ⦃n m u v a b : ℕ⦄, 3 ≤ n → n < m → m ≤ K → AdmissibleWidth n u →
        AdmissibleWidth m v → (m < 96 ∨ n + 1 = m) →
        2 * t < errors (proposed K t) (pulse n u a) (pulse m v b) := by
  constructor
  · intro h n m u v a b hn hg hK hu hv _
    by_contra! he
    obtain ⟨z, hx, hy⟩ := common_record_iff.mpr he
    exact h hn hg hK hu hv z hx hy
  · intro h n m u v a b hn hg hK hu hv z hx hy
    have he := common_record_iff.mp ⟨z, hx, hy⟩
    by_cases hc : m < 96 ∨ n + 1 = m
    · exact (not_lt_of_ge he) (h hn hg hK hu hv hc)
    exact (not_lt_of_ge he) (large_nonadjacent hn (by omega) (by omega) hK hu hv)

end TDCSG.Walls.PulseCutoff

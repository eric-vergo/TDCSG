/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.PrincipalFloorParityBasic

/-!
# Bounding the adverse coefficients in two progressions

If three is the first differing prime, keep its first two powers and
charge possible losses to the two classes coprime to six. Above three
the first power suffices, as the same two classes can only start later.
-/

@[expose] public section

noncomputable section

namespace TDCSG.Continuation.PrincipalFloor

open ExceptionalReading

variable {x : ℝ} {n m p a i : ℕ}

private def lane (a : ℕ) (x : ℝ) (i : ℕ) : ℝ :=
  if a ≤ i ∧ i % 6 = a % 6 then x ^ i else 0

private theorem hasSum_lane (ha : 0 < a) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun i : ℕ ↦ lane a x (i + 1)) (x ^ a / (1 - x ^ 6)) := by
  have hs : HasSum (lane a x) (x ^ a / (1 - x ^ 6)) := by
    let j (k : ℕ) := a + 6 * k
    have hinj : Function.Injective j := by
      intro i k h
      unfold j at h
      omega
    have hz (i : ℕ) (hi : i ∉ Set.range j) : lane a x i = 0 := by
      refine ite_eq_right fun h ↦ hi ⟨(i - a) / 6, ?_⟩
      unfold j
      omega
    rw [div_eq_mul_inv]
    apply (hinj.hasSum_iff hz).mp
    apply ((hasSum_geometric_of_lt_one (pow_nonneg hx.1.le 6)
      (pow_lt_one₀ hx.1.le hx.2 (by decide))).mul_left (x ^ a)).congr_fun
    intro k
    simp only [Function.comp_apply, j, lane, Nat.le_add_right, Nat.add_mul_mod_self_left,
      and_self, ↓reduceIte, pow_add, pow_mul]
  simpa [lane, ha.not_ge] using (hasSum_nat_add_iff' 1).mpr hs

private def firstOffset (p : ℕ) : ℕ := if p % 6 = 1 then 4 else 2

private def secondOffset (p : ℕ) : ℕ := if p = 3 then 4 else 6

private theorem residues (h₂ : ¬2 ∣ i) (h₃ : ¬3 ∣ i) : i % 6 = 1 ∨ i % 6 = 5 := by
  have hd : (i % 6) % 2 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd i (by decide : 2 ∣ 6)]
    exact fun he ↦ h₂ (Nat.dvd_of_mod_eq_zero he)
  have ht : (i % 6) % 3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd i (by decide : 3 ∣ 6)]
    exact fun he ↦ h₃ (Nat.dvd_of_mod_eq_zero he)
  have hm := Nat.mod_lt i (show 0 < 6 by decide)
  interval_cases (i % 6) <;> simp_all

private theorem lanes (hp : p.Prime) (hp' : 3 ≤ p) (hm : 6 ∣ m)
    (hi : p < i) (hc : i.Coprime m) :
    (p + firstOffset p ≤ i ∧ i % 6 = (p + firstOffset p) % 6) ∨
    (p + secondOffset p ≤ i ∧ i % 6 = (p + secondOffset p) % 6) := by
  have hd (q : ℕ) (hq : q.Prime) (hdq : q ∣ 6) : ¬q ∣ i :=
    hq.coprime_iff_not_dvd.mp (hc.of_dvd_right (hdq.trans hm)).symm
  have hr := residues (hd 2 Nat.prime_two (by decide)) (hd 3 Nat.prime_three (by decide))
  by_cases he : p = 3
  · subst p
    norm_num [firstOffset, secondOffset]
    omega
  have hr' := residues (i := p)
    (fun h ↦ (hp.dvd_iff_eq (by decide : (2 : ℕ) ≠ 1)).mp h |>.symm.not_lt (by omega))
    (fun h ↦ he ((hp.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp h))
  unfold firstOffset secondOffset
  split_ifs <;> omega

private def gain (p : ℕ) (x : ℝ) (i : ℕ) : ℝ :=
  (if i = p then x ^ p else 0) + (if i = 9 then if p = 3 then x ^ 9 else 0 else 0)

private theorem hasSum_gain (hp : 3 ≤ p) (x : ℝ) :
    HasSum (fun i : ℕ ↦ gain p x (i + 1)) (x ^ p + if p = 3 then x ^ 9 else 0) := by
  have hs : HasSum (gain p x) (x ^ p + if p = 3 then x ^ 9 else 0) :=
    (hasSum_ite_eq p (x ^ p)).add (hasSum_ite_eq 9 (if p = 3 then x ^ 9 else 0))
  simpa [gain, show 0 ≠ p by omega] using (hasSum_nat_add_iff' 1).mpr hs

private theorem gain_le (h : First n m p) (hp : 3 ≤ p) (hm : 6 ∣ m)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hi : 0 < i) :
    gain p x i ≤
      ((if i.Coprime n then x ^ i else 0) - (if i.Coprime m then x ^ i else 0)) +
      (lane (p + firstOffset p) x i + lane (p + secondOffset p) x i) := by
  have hn : 0 ≤ x ^ i := pow_nonneg hx.1.le _
  have hl (a : ℕ) : 0 ≤ lane a x i := by
    unfold lane
    split <;> first | assumption | exact le_rfl
  have h₀ := add_nonneg (hl (p + firstOffset p)) (hl (p + secondOffset p))
  by_cases he : i = p
  · subst i
    apply le_add_of_le_of_nonneg _ h₀
    rw [ite_eq_left h.left, ite_eq_right h.right]
    unfold gain
    split_ifs <;> first | omega | simp
  by_cases he' : i = 9 ∧ p = 3
  · obtain ⟨rfl, rfl⟩ := he'
    have h₁ : Nat.Coprime 9 n := h.left.pow_left 2
    have h₂ : ¬Nat.Coprime 9 m :=
      fun hc ↦ h.right (hc.of_dvd_left (by decide : 3 ∣ 9))
    apply le_add_of_le_of_nonneg _ h₀
    rw [ite_eq_left h₁, ite_eq_right h₂]
    norm_num [gain]
  rw [show gain p x i = 0 by unfold gain; split_ifs <;> first | omega | simp]
  rcases lt_or_gt_of_ne he with hil | hig
  · simpa only [h.earlier i hi hil, sub_self, zero_add] using h₀
  have hc : 0 ≤ if i.Coprime n then x ^ i else 0 := by split <;> first | assumption | exact le_rfl
  by_cases hu : i.Coprime m
  · rw [ite_eq_left hu]
    rcases lanes h.prime hp hm hig hu with hu | hu
    · rw [lane, ite_eq_left hu]
      linarith [hl (p + secondOffset p)]
    · rw [show lane (p + secondOffset p) x i = x ^ i from ite_eq_left hu]
      linarith [hl (p + firstOffset p)]
  rw [ite_eq_right hu, sub_zero]
  exact add_nonneg hc h₀

private theorem room (hx : x ∈ Set.Ioc (0 : ℝ) (19 / 25)) :
    0 < 1 - x ^ 2 - x ^ 4 - x ^ 12 ∧ 0 < 1 - x ^ 2 - 2 * x ^ 6 := by
  have h (n : ℕ) := pow_le_pow_left₀ hx.1.le hx.2 n
  constructor
  · linarith only [h 2, h 4, h 12]
  · linarith only [h 2, h 6]

private theorem positive_gap (p : ℕ) (hx : x ∈ Set.Ioc (0 : ℝ) (19 / 25)) :
    x ^ (p + firstOffset p) / (1 - x ^ 6) + x ^ (p + secondOffset p) / (1 - x ^ 6) <
    x ^ p + if p = 3 then x ^ 9 else 0 := by
  have hx' : x < 1 := hx.2.trans_lt (by norm_num)
  have h₆ : 0 < 1 - x ^ 6 := sub_pos.mpr (pow_lt_one₀ hx.1.le hx' (by decide))
  rw [← add_div, div_lt_iff₀ h₆]
  by_cases he : p = 3
  · subst p
    norm_num [firstOffset, secondOffset]
    linarith only [mul_pos (pow_pos hx.1 3) (room hx).1]
  have ha : 2 ≤ firstOffset p := by unfold firstOffset; split <;> decide
  have hb : secondOffset p = 6 := ite_eq_right he
  rw [hb, ite_eq_right he, add_zero, pow_add, pow_add]
  have hc := pow_le_pow_of_le_one hx.1.le hx'.le ha
  have hd := mul_pos (pow_pos hx.1 p) (room hx).2
  linarith only [hd, mul_le_mul_of_nonneg_left hc (pow_nonneg hx.1.le p)]

/-- After excluding factors two and three on the right, the first retained prime
forces the sign throughout the indicated interval. -/
theorem restricted_order (hn : 0 < n) (hm : 0 < m) (h : First n m p) (hp : 3 ≤ p)
    (h₆ : 6 ∣ m) (hx : x ∈ Set.Ioc (0 : ℝ) (19 / 25)) : principal m x < principal n x := by
  have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_lt (by norm_num)⟩
  have hl (a : ℕ) := hasSum_lane (a := p + a) (by omega) hx'
  have hs := hasSum_le (fun i ↦ gain_le h hp h₆ hx' (Nat.succ_pos i)) (hasSum_gain hp x)
    (((hasSum_principal hn hx').sub (hasSum_principal hm hx')).add
      ((hl (firstOffset p)).add (hl (secondOffset p))))
  linarith only [positive_gap p hx, hs]

end TDCSG.Continuation.PrincipalFloor

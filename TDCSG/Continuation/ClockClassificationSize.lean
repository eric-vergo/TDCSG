/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ReciprocalGridArithmetic

/-!
# An elementary obstruction to multiplication on lower-half units

At every excluded size there are two lower units whose product lands in
the upper half. The factors can share a prime on the integers.
-/

@[expose] public section

open TDCSG.Physics.ReturnClock

namespace TDCSG.Continuation.ReciprocalGrid

noncomputable section

/-- The sizes at which the unit sign row is primitive. -/
def PrimitiveSize (q : ℕ) : Prop := q = 2 ∨ q = 4 ∨ q = 10 ∨ q = 12

/-- Require multiplication only when both arguments are units modulo the period. -/
def UnitMul (q : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, i.Coprime (2 * q) → j.Coprime (2 * q) → c (i * j) = c i * c j

variable {x y h m q : ℕ} {c : ℕ → ℝ}

private theorem near_coprime (ho : Odd y)
    (hd : h + 1 = y ∨ h + 2 = y ∨ h + 4 = y ∨ y + 1 = h ∨ y + 2 = h ∨ y + 4 = h) :
    y.Coprime h := by
  have h₂ := ho.coprime_two_right
  have h₄ : y.Coprime 4 := h₂.pow_right 2
  have hup {k : ℕ} (he : h + k = y) (hk : y.Coprime k) : y.Coprime h := by
    rw [← he, Nat.add_comm, Nat.coprime_add_self_left, Nat.coprime_comm]
    rwa [← he, Nat.coprime_add_self_left] at hk
  have hdown {k : ℕ} (he : y + k = h) (hk : y.Coprime k) : y.Coprime h := by
    rwa [← he, Nat.add_comm, Nat.coprime_add_self_right]
  rcases hd with hd | hd | hd | hd | hd | hd
  · exact hup hd (by simp)
  · exact hup hd h₂
  · exact hup hd h₄
  · exact hdown hd (by simp)
  · exact hdown hd h₂
  · exact hdown hd h₄

private theorem even_choice (hh : 4 ≤ h) :
    ∃ y, y % 4 = 3 ∧ y < 2 * h ∧ y.Coprime (2 * h) := by
  have aux (y : ℕ) (hy : y % 4 = 3) (hb : y < 2 * h)
      (hd : h + 1 = y ∨ h + 2 = y ∨ y + 1 = h ∨ y + 4 = h) :
      ∃ y, y % 4 = 3 ∧ y < 2 * h ∧ y.Coprime (2 * h) := by
    have ho : Odd y := by rw [Nat.odd_iff]; omega
    exact ⟨y, hy, hb, ho.coprime_two_right.mul_right (near_coprime ho (by omega))⟩
  have hr : h % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases hk : h % 4
  · exact aux (h - 1) (by omega) (by omega) (by omega)
  · exact aux (h + 2) (by omega) (by omega) (by omega)
  · exact aux (h + 1) (by omega) (by omega) (by omega)
  · exact aux (h - 4) (by omega) (by omega) (by omega)

private theorem odd_choice (hm : 6 < m) (ho : Odd m) (h₉ : m ≠ 9) (h₂₁ : m ≠ 21) :
    ∃ y, y % 4 = 3 ∧ 2 * y < m ∧ y.Coprime m := by
  by_cases hd : 3 ∣ m
  · obtain ⟨h, rfl⟩ := hd
    rw [Nat.odd_iff] at ho
    have aux (y : ℕ) (hy : y % 4 = 3) (hb : 2 * y < 3 * h)
        (hd : h + 2 = y ∨ h + 4 = y ∨ y + 2 = h ∨ y + 4 = h) (h₃ : ¬3 ∣ y) :
        ∃ y, y % 4 = 3 ∧ 2 * y < 3 * h ∧ y.Coprime (3 * h) := by
      have hy' : Odd y := by rw [Nat.odd_iff]; omega
      exact ⟨y, hy, hb, (Nat.prime_three.coprime_iff_not_dvd.mpr h₃).symm.mul_right
        (near_coprime hy' (by omega))⟩
    by_cases hh : h % 4 = 1
    · by_cases hk : 3 ∣ h - 2
      · exact aux (h + 2) (by omega) (by omega) (by omega) (by omega)
      · exact aux (h - 2) (by omega) (by omega) (by omega) hk
    · by_cases hk : 3 ∣ h - 4
      · exact aux (h + 4) (by omega) (by omega) (by omega) (by omega)
      · exact aux (h - 4) (by omega) (by omega) (by omega) hk
  · exact ⟨3, rfl, hm, Nat.prime_three.coprime_iff_not_dvd.mpr hd⟩

private theorem lower (hx : x < 2 * m) (ho : Odd x) (hc : x.Coprime m) :
    LowerUnit (2 * m) x := by
  exact ⟨ho.coprime_two_right.mul_right (ho.coprime_two_right.mul_right hc),
    by rwa [Nat.mod_eq_of_lt (by omega : x < 2 * (2 * m))]⟩

private theorem product_upper {k : ℕ} (hx : x + k = m) (hy : y % 4 = 3)
    (hb : k * y < m) : 2 * m < x * y % (4 * m) := by
  obtain ⟨j, hj⟩ : ∃ j, y = 4 * j + 3 := ⟨y / 4, by omega⟩
  have he : x * y + k * y = 3 * m + j * (4 * m) := by
    rw [← add_mul, hx, hj]; ring
  have ht : x * y = 3 * m - k * y + j * (4 * m) := by omega
  rw [ht, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Two lower-half units with strictly upper-half product for every `m > 6`. -/
theorem lowerUnit_witness (hm : 6 < m) :
    ∃ x y, x < 2 * m ∧ y < 2 * m ∧ LowerUnit (2 * m) x ∧ LowerUnit (2 * m) y ∧
      2 * m < x * y % (4 * m) := by
  by_cases he : Even m
  · obtain ⟨h, hh⟩ := he
    obtain ⟨y, hy, hb, hc⟩ := even_choice (h := h) (by omega)
    rw [show 2 * h = m by omega] at hb hc
    have ho : Odd (m - 1) := by rw [Nat.odd_iff]; omega
    exact ⟨m - 1, y, by omega, by omega, lower (by omega) ho (near_coprime ho (by omega)),
      lower (by omega) (by rw [Nat.odd_iff]; omega) hc,
      product_upper (k := 1) (by omega) hy (by simpa)⟩
  by_cases h₉ : m = 9
  · subst m; exact ⟨5, 5, by decide⟩
  by_cases h₂₁ : m = 21
  · subst m; exact ⟨5, 11, by decide⟩
  have ho := Nat.not_even_iff_odd.mp he
  obtain ⟨y, hy, hb, hc⟩ := odd_choice hm ho h₉ h₂₁
  have hx : Odd (m - 2) := by rw [Nat.odd_iff] at ho ⊢; omega
  exact ⟨m - 2, y, by omega, by omega, lower (by omega) hx (near_coprime hx (by omega)),
    lower (by omega) (by rw [Nat.odd_iff]; omega) hc,
    product_upper (k := 2) (by omega) hy hb⟩

/-- Global obstruction for the unit subgroup, without any table assumptions. -/
theorem lowerUnit_size (hq : 2 ≤ q) (he : Even q)
    (hm : ∀ i j, LowerUnit q i → LowerUnit q j → LowerUnit q (i * j)) :
    PrimitiveSize q ∨ q = 6 := by
  obtain ⟨m, h⟩ := he
  rw [show q = 2 * m by omega] at hm
  by_cases hb : 6 < m
  · obtain ⟨i, j, _, _, hi, hj, hp⟩ := lowerUnit_witness hb
    have hlt := (hm _ _ hi hj).2
    rw [show 2 * (2 * m) = 4 * m by omega] at hlt
    omega
  have hn : m ≠ 4 := by
    rintro rfl
    exact (by decide : ¬LowerUnit (2 * 4) (3 * 3)) (hm 3 3 (by decide) (by decide))
  unfold PrimitiveSize
  omega

theorem CoprimeMul.onUnits (hm : CoprimeMul c) (ha : ∀ n, c (n + q) = -c n) : UnitMul q c := by
  have hp : Function.Periodic c (2 * q) := by
    intro n
    rw [two_mul, ← Nat.add_assoc, ha, ha, neg_neg]
  exact fun _ j hi _ ↦ hm.unit_mul hp hi j

private theorem UnitMul.restrict (hm : UnitMul q c) (he : Even q) (h₁ : c 1 = 1)
    (ha : ∀ n, c (n + q) = -c n) (hn : ∀ n < q, 0 ≤ c n) :
    let d := unitsOnly (2 * q) c
    d 1 = 1 ∧ (∀ n, d (n + q) = -d n) ∧ (∀ n < q, 0 ≤ d n) ∧
      ∀ i j, d (i * j) = d i * d j := by
  have hu (j : ℕ) : j.Coprime (2 * q) ↔ j.Coprime q := by
    rw [Nat.coprime_mul_iff_right]
    exact ⟨And.right, fun hj ↦ ⟨hj.of_dvd_right (even_iff_two_dvd.mp he), hj⟩⟩
  refine ⟨by simp [unitsOnly, h₁], fun n ↦ ?_, fun n h ↦ ?_, fun i j ↦ ?_⟩
  · simp only [unitsOnly, hu, Nat.coprime_add_self_left, ha]
    split <;> simp
  · exact ite_nonneg (hn n h) le_rfl
  · simp only [unitsOnly, Nat.coprime_mul_iff_left]
    by_cases hi : i.Coprime (2 * q)
    · by_cases hj : j.Coprime (2 * q)
      · rw [ite_eq_left (And.intro hi hj), ite_eq_left hi, ite_eq_left hj, hm i j hi hj]
      · simp [hj]
    · simp [hi]

/-- Only unit multiplication is needed for the even half-period restriction. -/
theorem UnitMul.size (hm : UnitMul q c) (hq : 2 ≤ q) (he : Even q)
    (h₁ : c 1 = 1) (ha : ∀ n, c (n + q) = -c n) (hn : ∀ n < q, 0 ≤ c n) :
    PrimitiveSize q ∨ q = 6 := by
  obtain ⟨h, a, n, m⟩ := hm.restrict he h₁ ha hn
  exact lowerUnit_size hq he fun _ _ ↦ lowerUnit_mul hq h a n m

theorem UnitMul.lower (hm : UnitMul q c) (hq : 2 ≤ q) (he : Even q)
    (h₁ : c 1 = 1) (ha : ∀ n, c (n + q) = -c n) (hn : ∀ n < q, 0 ≤ c n)
    {i : ℕ} (hi : LowerUnit q i) : c i = 1 := by
  obtain ⟨h, a, n, m⟩ := hm.restrict he h₁ ha hn
  simpa only [unitsOnly, ite_eq_left hi.1, ite_eq_left hi.2] using (positive_table hq h a n m).2 i

/-- For odd half-periods the lower unit `q - 2` has upper-half square as soon as `q ≥ 5`. -/
theorem UnitMul.odd_size (hm : UnitMul q c) (hq : 2 ≤ q) (ho : Odd q)
    (h₁ : c 1 = 1) (ha : ∀ n, c (n + q) = -c n) (hn : ∀ n < q, 0 ≤ c n) : q = 3 := by
  by_contra h
  rw [Nat.odd_iff] at ho
  have hq' : 5 ≤ q := by omega
  have hx : Odd (q - 2) := by rw [Nat.odd_iff]; omega
  have hu : (q - 2).Coprime (2 * q) :=
    hx.coprime_two_right.mul_right (near_coprime hx (by omega))
  have hp : Function.Periodic c (2 * q) := by
    intro n
    rw [two_mul, ← Nat.add_assoc, ha, ha, neg_neg]
  have hh : NeZero (2 * q) := ⟨by omega⟩
  let y := ((↑(q - 2) : ZMod (2 * q))⁻¹).val
  have hy : (q - 2) * y ≡ 1 [MOD 2 * q] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa [y] using ZMod.mul_val_inv hu)
  have h' : c ((q - 2) * y) = c 1 := by
    rw [← hp.map_mod_nat ((q - 2) * y), ← hp.map_mod_nat 1, hy]
  have hyv := Nat.coprime_of_mul_modEq_one (q - 2)
    (show y * (q - 2) ≡ 1 [MOD 2 * q] by rwa [mul_comm y])
  rw [hm _ _ hu hyv, h₁] at h'
  obtain ⟨j, hj⟩ : ∃ j, q = 2 * j + 5 := ⟨(q - 5) / 2, by omega⟩
  have hw : (q - 2) * (q - 2) = 4 + q + j * (2 * q) := by
    rw [hj, show 2 * j + 5 - 2 = 2 * j + 3 by omega]
    ring
  have he := hm _ _ hu hu
  rw [hw, show c (4 + q + j * (2 * q)) = c (4 + q) from hp.nat_mul j _, ha] at he
  nlinarith [sq_pos_of_ne_zero (left_ne_zero_of_mul_eq_one h'), hn 4 (by omega)]

/-- Without an even half-period hypothesis there is one more possibility. -/
theorem CoprimeMul.size (hm : CoprimeMul c) (hq : 2 ≤ q) (h₁ : c 1 = 1)
    (ha : ∀ n, c (n + q) = -c n) (hn : ∀ n < q, 0 ≤ c n) :
    (PrimitiveSize q ∨ q = 6) ∨ q = 3 := by
  rcases Nat.even_or_odd q with he | ho
  · exact .inl ((hm.onUnits ha).size hq he h₁ ha hn)
  · exact .inr ((hm.onUnits ha).odd_size hq ho h₁ ha hn)

/-- The odd exception is real. The three-bin single cut multiplies on coprime
arguments, although its table is not completely multiplicative. -/
theorem three_coprime : CoprimeMul (fun n ↦ (singleCoefficient 3 n : ℝ)) := by
  have ht : ∀ i j : Fin 6, i.val % 2 = 1 ∨ j.val % 2 = 1 →
      singleCoefficient 3 (i.val * j.val) =
        singleCoefficient 3 i.val * singleCoefficient 3 j.val := by decide
  intro i j hij
  have hp : Function.Periodic (singleCoefficient 3) 6 := alternating_periodic _ _
  have ho : i % 2 = 1 ∨ j % 2 = 1 := by
    by_contra h
    have he := (hij.of_dvd_left (show 2 ∣ i by omega)).of_dvd_right (show 2 ∣ j by omega)
    exact (by decide : ¬Nat.Coprime 2 2) he
  have h := ht ⟨i % 6, Nat.mod_lt _ (by decide)⟩ ⟨j % 6, Nat.mod_lt _ (by decide)⟩ (by
    change i % 6 % 2 = 1 ∨ j % 6 % 2 = 1
    omega)
  have hprod : singleCoefficient 3 (i * j) = singleCoefficient 3 (i % 6 * (j % 6)) := by
    rw [← hp.map_mod_nat (i * j), Nat.mul_mod, hp.map_mod_nat]
  dsimp only at h ⊢
  rw [hprod, h, hp.map_mod_nat, hp.map_mod_nat, Int.cast_mul]

end

end TDCSG.Continuation.ReciprocalGrid

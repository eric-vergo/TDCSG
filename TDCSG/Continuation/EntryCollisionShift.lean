/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.EntryCollisionCRT

/-!
# A shift identity for differences of calibrated entries

A difference supported on two residue classes cancels after weighting if the
second class is a translate of the first and the two totients have the right ratio.
No condition on the number of units of the auxiliary factor is needed.
-/

@[expose] public section

noncomputable section

open Module Finset

namespace TDCSG.Continuation.EntryCollision

open StableStride

/-- The unit test on the first coordinate, centred by its uniform mean. -/
def contrast (d w n : ℕ) := Split.factor d d n w - (d.totient : ℚ)⁻¹

/-- Part of the contrast supported on one of the two relevant residue classes. -/
def part (d p r w n : ℕ) : ℚ :=
  if p ∣ n ∧ n ≡ w [MOD r] then contrast d w n else 0

variable {N d p r w k : ℕ}

private theorem mismatch (h : Nat.Prime p) (hw : w.Coprime p) {n : ℕ} (hn : p ∣ n) :
    ¬n ≡ w [MOD p] := fun e ↦ h.coprime_iff_not_dvd.mp hw.symm
  (Nat.modEq_zero_iff_dvd.mp (e.symm.trans (Nat.modEq_zero_iff_dvd.mpr hn)))

/-- The two gates differ precisely by opposite weighted contrasts. -/
theorem difference [NeZero N] [NeZero d] [NeZero p] [NeZero r]
    (e : Split N d p r) (hp : p.Prime) (hr : r.Prime)
    (hwp : w.Coprime p) (hwr : w.Coprime r) (u : (ZMod N)ˣ) (hu : ↑u = (w : ZMod N))
    (n : ℕ) :
    (e.law e.right).mass n 1 u - (e.law e.mid).mass n 1 u =
      part d p r w n / p.totient - part d r p w n / r.totient := by
  rw [e.mass _ n w u hu, e.mass _ n w u hu]
  have cp : n.Coprime p ↔ ¬p ∣ n := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
  have cr : n.Coprime r ↔ ¬r ∣ n := Nat.coprime_comm.trans hr.coprime_iff_not_dvd
  by_cases h : p ∣ n
  · have he := mismatch hp hwp h
    by_cases h' : r ∣ n
    · have he' := mismatch hr hwr h'
      simp [part, Split.factor, cp, cr, h, h', he, he']
    simp [part, contrast, Split.factor, cp, cr, h, h', Nat.ModEq]
    split_ifs <;> ring
  by_cases h' : r ∣ n
  · simp [part, contrast, Split.factor, cp, cr, h, h', Nat.ModEq]
    split_ifs <;> ring
  simp [part, Split.factor, cp, cr, h, h']

/-- The second progression starts exactly `k` strides after the first. -/
theorem part_shift (hd : d ∣ k) (hp : p ∣ w + k) (hr : w ≡ k [MOD r]) (n : ℕ) :
    part d p r w (n + k) = part d r p w n := by
  have h₁ : p ∣ n + k ↔ n ≡ w [MOD p] := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun e ↦ (e.trans (Nat.modEq_zero_iff_dvd.mpr hp).symm).add_right_cancel'
      k, fun e ↦ (e.add_right k).trans (Nat.modEq_zero_iff_dvd.mpr hp)⟩
  have h₂ : n + k ≡ w [MOD r] ↔ r ∣ n := by
    exact ⟨fun e ↦ Nat.add_modEq_right_iff.mp (e.trans hr),
      fun e ↦ (Nat.add_modEq_right_iff.mpr e).trans hr.symm⟩
  have h₃ : (n + k).Coprime d ↔ n.Coprime d :=
    Nat.coprime_comm.trans ((Nat.coprime_add_iff_left hd).trans Nat.coprime_comm)
  have h₄ : (n + k) % d = n % d := Nat.add_modEq_left_iff.mpr hd
  simp only [part, h₁, h₂, and_comm, contrast, Split.factor, h₃, h₄]

/-- Translation in a finite block when the two ends contribute zero. -/
theorem shift_sum (A B : ℕ → ℂ) (q : ℂ) (hk : k ≤ N)
    (h : ∀ n, A (n + k) = B n) (ha : ∀ n, 0 < n → n ≤ k → A n = 0)
    (hb : ∀ n, N - k < n → n ≤ N → B n = 0) :
    ∑ i ∈ range N, q ^ (i + 1) * A (i + 1) =
      q ^ k * ∑ i ∈ range N, q ^ (i + 1) * B (i + 1) := by
  have hA : ∑ i ∈ range k, q ^ (i + 1) * A (i + 1) = 0 := sum_eq_zero fun i hi ↦ by
    rw [ha _ (by omega) (mem_range.mp hi), mul_zero]
  have hB : ∑ i ∈ range k, q ^ (N - k + i + 1) * B (N - k + i + 1) = 0 :=
    sum_eq_zero fun i hi ↦ by
      have := mem_range.mp hi
      rw [hb _ (by omega) (by omega), mul_zero]
  conv_lhs => arg 1; rw [← Nat.add_sub_of_le hk]
  conv_rhs => arg 2; arg 1; rw [← Nat.sub_add_cancel hk]
  rw [sum_range_add, sum_range_add _ (N - k), hA, hB, zero_add, add_zero, mul_sum]
  exact sum_congr rfl fun i _ ↦ by
    rw [show k + i + 1 = i + 1 + k by omega, h, pow_add]
    ring

/-- The condition that makes the retained powers agree after translation. -/
theorem weighted_parts (q : ℂ) (hd : d ∣ k) (hp : p ∣ w + k) (hr : w ≡ k [MOD r])
    (hwp : w.Coprime p) (hprime : p.Prime) (hk : k < r) (hrN : r ∣ N)
    (hpN : p ∣ N) (hN : 0 < N)
    (hq : q ^ k * (r.totient : ℂ) = p.totient) :
    ∑ i ∈ range N, q ^ (i + 1) * (part d p r w (i + 1) : ℂ) / p.totient =
      ∑ i ∈ range N, q ^ (i + 1) * (part d r p w (i + 1) : ℂ) / r.totient := by
  have hrle := Nat.le_of_dvd hN hrN
  have h₁ (n : ℕ) (_ : 0 < n) (hn : n ≤ k) : (part d p r w n : ℂ) = 0 := by
    have ht : ¬(p ∣ n ∧ n ≡ w [MOD r]) := by
      rintro ⟨h, he⟩
      have he' : n % r = k % r := he.trans hr
      rw [Nat.mod_eq_of_lt (hn.trans_lt hk), Nat.mod_eq_of_lt hk] at he'
      exact hprime.coprime_iff_not_dvd.mp hwp.symm
        ((Nat.dvd_add_left (he' ▸ h : p ∣ k)).mp hp)
    simp [part, ht]
  have h₂ (n : ℕ) (hn : N - k < n) (hn' : n ≤ N) : (part d r p w n : ℂ) = 0 := by
    have ht : ¬(r ∣ n ∧ n ≡ w [MOD p]) := by
      rintro ⟨h, he⟩
      have hne : n ≠ N := fun heq ↦ mismatch hprime hwp
        (heq.symm ▸ hpN) he
      have := Nat.le_of_dvd (show 0 < N - n by omega) (Nat.dvd_sub hrN h)
      omega
    simp [part, ht]
  have hpos : (p.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.totient_pos.mpr hprime.pos).ne'
  have hrpos : (r.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.totient_pos.mpr (by omega)).ne'
  rw [← sum_div, ← sum_div, shift_sum _ _ q (hk.le.trans hrle)
    (fun n ↦ congrArg Rat.cast (part_shift hd hp hr n)) h₁ h₂, div_eq_div_iff hpos hrpos]
  rw [mul_right_comm, hq, mul_comm]

end TDCSG.Continuation.EntryCollision

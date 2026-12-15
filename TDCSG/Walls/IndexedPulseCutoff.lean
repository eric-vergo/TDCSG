/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6
-/
module

public import TDCSG.Walls.IndexedPulseGap

/-!
# Relative phases and finite tails for the radius-two cutoff
-/

@[expose] public section

namespace TDCSG.Walls.IndexedPulse

open Finset PulseDuration EdgeCrossover PulseCutoff

variable {P T K t L n m u v : ℕ} {s : List ℕ}

/-- The four/eight length works forever from `T` exactly when the row has density
at least one quarter and the first row-length many budget checks pass. -/
theorem tail_iff :
    (∀ t ≥ T, Valid s P (2 * t + 1) (8 * t + 7)) ↔
      0 < s.length ∧ P ≤ 4 * s.length ∧
        ∀ r < s.length, Valid s P (2 * (T + r) + 1) (8 * (T + r) + 7) := by
  constructor
  · intro h
    have hd := (h T le_rfl).1
    refine ⟨hd, ?_, fun r _ ↦ h (T + r) (by omega)⟩
    by_contra! hn
    let k := pos s P 0 + 8 * T + 8
    have ht := (gap_le hd).mp (h (T + k * s.length) (by omega)).2 0
    rw [zero_add, show 2 * (T + k * s.length) + 1 = (2 * T + 1) + (2 * k) * s.length by
      rw [Nat.mul_assoc]; omega, pos_add hd] at ht
    have hk := Nat.mul_le_mul_left k (show 4 * s.length + 1 ≤ P from hn)
    rw [Nat.mul_succ, Nat.mul_left_comm] at hk
    rw [Nat.mul_assoc 2 k P] at ht
    unfold k at *
    omega
  rintro ⟨hd, hp, h⟩ t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    by_cases hsmall : t < T + s.length
    · simpa [Nat.add_sub_of_le ht] using h (t - T) (by omega)
    have hc := (ih (t - s.length) (by omega) (by omega)).2
    refine ⟨hd, (gap_le hd).mpr fun i ↦ ?_⟩
    rw [show i + (2 * t + 1) = i + (2 * (t - s.length) + 1) + 2 * s.length by omega,
      pos_add hd]
    have := (gap_le hd).mp hc i
    omega

/-- The short phase is zero and the relative phase is reduced modulo the gcd. -/
def row (n m u v r : ℕ) : List ℕ :=
  ticks (fun i ↦ pulse n u 0 i != pulse m v r i) (n.lcm m)

private theorem representative (hn : 0 < n) (hm : 0 < m) (a b : ℕ) :
    ∃ r < n.gcd m, ∃ j, j ≡ a [MOD n] ∧ j + r ≡ b [MOD m] := by
  let g := n.gcd m
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  let r := (b + m - a % g) % g
  have hr : r < g := Nat.mod_lt _ hg
  have hg' : g ≤ m := Nat.gcd_le_right _ hm
  have ha := Nat.mod_lt a hg
  have eq : a + r ≡ b + m [MOD g] := by
    change (a + (b + m - a % g) % g) % g = _
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod, Nat.add_sub_of_le (by omega)]
  have eq' : a ≡ b + m - r [MOD n.gcd m] := by
    apply Nat.ModEq.add_right_cancel' r
    rw [Nat.sub_add_cancel (by omega)]
    exact eq
  obtain ⟨j, hj, hj'⟩ := Nat.chineseRemainder' eq'
  refine ⟨r, hr, j, hj, ?_⟩
  have e := hj'.add_right r
  rw [Nat.sub_add_cancel (by omega)] at e
  exact e.trans (by simp [Nat.ModEq])

theorem row_periodic (n m u v r i : ℕ) :
    (pulse n u 0 (n.lcm m + i) != pulse m v r (n.lcm m + i)) =
      (pulse n u 0 i != pulse m v r i) := by
  have hx := (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_lcm_left n m)).add_right i
  have hy := (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_lcm_right n m)).add_right (i + r)
  simp only [Nat.ModEq, zero_add] at hx hy
  simp only [pulse, add_zero, add_assoc, hx, hy]

private theorem row_valid_iff (hn : 0 < n) (hm : 0 < m) (r : ℕ) :
    Valid (row n m u v r) (n.lcm m) (2 * t + 1) L ↔
      ∀ j, 2 * t < errors L (pulse n u j) (pulse m v (j + r)) := by
  unfold row
  rw [valid_iff (Nat.lcm_pos hn hm) (row_periodic n m u v r)]
  simp only [count, errors, bne_iff_ne, pulse, add_zero, add_comm, add_left_comm]

/-- One gap maximum for each relative phase is equivalent to testing all phased pairs. -/
theorem phases_iff (hn : 0 < n) (hm : 0 < m) :
    (∀ r < n.gcd m, Valid (row n m u v r) (n.lcm m) (2 * t + 1) L) ↔
      ∀ a b, 2 * t < errors L (pulse n u a) (pulse m v b) := by
  constructor
  · intro h a b
    obtain ⟨r, hr, j, hj, hj'⟩ := representative hn hm a b
    have hx : pulse n u j = pulse n u a := by
      funext i
      simp only [pulse, show (i + j) % n = (i + a) % n from hj.add_left i]
    have hy : pulse m v (j + r) = pulse m v b := by
      funext i
      simp only [pulse, show (i + (j + r)) % m = (i + b) % m from hj'.add_left i]
    simpa only [hx, hy] using (row_valid_iff hn hm r).mp (h r hr) j
  exact fun h r _ ↦ (row_valid_iff hn hm r).mpr (fun j ↦ h j (j + r))

/-- At the proposed radius-two cutoff only the indicated cyclic gap rows remain. -/
theorem cutoff_iff :
    EdgeCrossover.Identifies K t (proposed K t) ↔
      ∀ ⦃n m u v : ℕ⦄, 3 ≤ n → n < m → m ≤ K → AdmissibleWidth n u →
        AdmissibleWidth m v → (m < 96 ∨ n + 1 = m) →
          ∀ r < n.gcd m, Valid (row n m u v r) (n.lcm m) (2 * t + 1) (proposed K t) := by
  rw [reduction_iff]
  constructor
  · intro h n m u v hn hg hK hu hv hc
    exact (phases_iff (by omega) (by omega)).mpr fun _ _ ↦ h hn hg hK hu hv hc
  intro h n m u v a b hn hg hK hu hv hc
  exact (phases_iff (by omega) (by omega)).mp (h hn hg hK hu hv hc) a b

end TDCSG.Walls.IndexedPulse

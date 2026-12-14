/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.GoldenFrame
public import TDCSG.Walls.StarCode

/-!
# Arithmetic of affine returns at order ten

The half-turn and the fifth-turn parts of a tenth root detect independent
conditions on the displacement from the right centre. The translation
module consists of twice the projections of integer pentagonal labels.
-/

@[expose] public section

open TDCSG.CriticalRadius

namespace TDCSG.Supercritical.GoldenIsotropy

open GoldenBridge Five Five.Label

local notation "G" => AddSubgroup.closure (Set.range fun j : ℕ ↦ 2 * η ^ j)

variable {r : ℝ} {p v : ℂ}

/-- Multiplication by η on the projected module is a signed shift. -/
def turn (a : Label) : Label := fun k ↦ -a (k + 2)

theorem proj_turn (a : Label) : proj (turn a) = η * proj a := by
  have h : (starRingEnd ℂ) (dir 2) = dir 3 := by
    simpa only [dir_zero, one_mul, show (0 - 2 : Fin 5) = 3 by decide] using
      dir_mul_conj_dir 2 0
  have he : η = -dir 3 := Ten.exp_two_pi_I_div_ten
  change proj (-(fun k ↦ a (k + 2) : Label)) = _
  rw [map_neg, ← proj_mul_conj_dir, h, he, neg_mul, mul_comm]

theorem proj_turn_iterate (a : Label) (i : ℕ) : proj (turn^[i] a) = η ^ i * proj a := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', proj_turn, ih, pow_succ', mul_assoc]

/-- Each translation has an integral pentagonal label after division by two. -/
theorem mem_iff_twice_proj : v ∈ G ↔ ∃ a, v = 2 * proj a := by
  constructor
  · intro h
    induction h using AddSubgroup.closure_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      exact ⟨turn^[i] (basis 0), by simp [proj_turn_iterate]⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, rfl⟩ := hb
      exact ⟨a + b, by rw [map_add, mul_add]⟩
    | neg _ _ ha =>
      obtain ⟨a, rfl⟩ := ha
      exact ⟨-a, by simp⟩
  · rintro ⟨a, rfl⟩
    rw [proj_apply, Finset.mul_sum]
    apply AddSubgroup.sum_mem
    intro i _
    have h : 2 * dir i ∈ G := AddSubgroup.subset_closure ⟨2 * i.val, by
      dsimp
      rw [pow_mul, η_sq, dir]⟩
    simpa only [zsmul_eq_mul, mul_left_comm (a i : ℂ)] using (G).zsmul_mem h (a i)

theorem rotate_mem (i : ℕ) (h : v ∈ G) : η ^ i * v ∈ G := by
  obtain ⟨a, rfl⟩ := mem_iff_twice_proj.mp h
  exact mem_iff_twice_proj.mpr ⟨turn^[i] a, by rw [proj_turn_iterate, mul_left_comm]⟩

theorem one_add_mul_mem (h : v ∈ G) : (1 + η) * v ∈ G := by
  rw [add_mul, one_mul]
  exact add_mem h (by simpa using rotate_mem 1 h)

theorem one_add_ne_zero : 1 + η ≠ 0 := by
  intro h
  have hn := congrArg Complex.re h
  simp only [Complex.add_re, re_η, Complex.one_re, Complex.zero_re] at hn
  linarith [Real.goldenRatio_pos]

/-- Since 1 − η is a unit, the η²-return condition uses only 1 + η. -/
theorem fifth_iff : (1 - η ^ 2) * v ∈ G ↔ (1 + η) * v ∈ G := by
  have he : (1 - η) * (η ^ 3 + η) = 1 := by
    apply mul_right_cancel₀ one_add_ne_zero
    linear_combination -η_pow_five
  constructor
  · intro h
    convert add_mem (rotate_mem 3 h) (rotate_mem 1 h) using 1
    linear_combination -(1 + η) * v * he
  · intro h
    convert sub_mem h (rotate_mem 1 h) using 1
    ring

private theorem power_mem (i k : ℕ) (h : (1 - η ^ i) * v ∈ G) :
    (1 - η ^ (i * k)) * v ∈ G := by
  induction k with
  | zero => simp
  | succ k ih =>
    convert add_mem h (rotate_mem i ih) using 1
    rw [Nat.mul_succ, pow_add]
    ring

private theorem return_power (i : ℕ) :
    (1 - η ^ i) * v ∈ G ↔
      ((η ^ i) ^ 2 = 1 ∨ (1 - η ^ 2) * v ∈ G) ∧
      ((η ^ i) ^ 5 = 1 ∨ ∃ a, v = proj a) := by
  have hη : IsPrimitiveRoot η 10 := by
    simpa only [η, Nat.cast_ofNat] using Complex.isPrimitiveRoot_exp 10 (by decide)
  have half : (1 - η ^ 5) * v ∈ G ↔ ∃ a, v = proj a := by
    rw [η_pow_five, show (1 - (-1) : ℂ) = 2 by norm_num, mem_iff_twice_proj]
    simp
  rw [← half, ← pow_mul, ← pow_mul, hη.pow_eq_one_iff_dvd, hη.pow_eq_one_iff_dvd]
  rw [← η_pow_mod i]
  have he : 10 ∣ i * 2 ↔ 10 ∣ i % 10 * 2 := by omega
  have hf : 10 ∣ i * 5 ↔ 10 ∣ i % 10 * 5 := by omega
  rw [he, hf]
  generalize hi : i % 10 = j
  have hj : j < 10 := by omega
  constructor
  · intro h
    have get (n : ℕ) (hk : ∃ k : Fin 10, j * k.val % 10 = n) : (1 - η ^ n) * v ∈ G := by
      obtain ⟨k, rfl⟩ := hk
      rw [η_pow_mod]
      exact power_mem _ _ h
    interval_cases j <;> constructor <;> first | left; decide | right; apply get; decide
  · rintro ⟨h₂, h₅⟩
    have get (n : ℕ) (h : 10 ∣ j * n ∨ (1 - η ^ n) * v ∈ G) :
        (1 - η ^ (j * n)) * v ∈ G := by
      rcases h with hd | h
      · simp [(hη.pow_eq_one_iff_dvd _).mpr hd]
      rw [mul_comm j n]
      exact power_mem _ _ h
    have h₆ : (1 - η ^ (j * 6)) * v ∈ G := by
      rw [show j * 6 = j * 2 * 3 by ring]
      exact power_mem _ _ (get 2 h₂)
    have hu : η ^ (j * 6) * η ^ (j * 5) = η ^ j := by
      rw [← pow_add, show j * 6 + j * 5 = 10 * j + j by omega, pow_add, pow_mul,
        η_pow_ten, one_pow, one_mul]
    convert add_mem h₆ (rotate_mem (j * 6) (get 5 h₅)) using 1
    linear_combination v * hu

/-- The closed affine stabilizer of an active point is determined by two residue tests. -/
theorem return_iff (hr : overlapSuperRadius 10 10 ≤ r) (hp : p ∈ activeCore 10 10 r) (u : ℂ) :
    ReachableFrame 10 r p (u, p - u * p) ↔
      u ^ 10 = 1 ∧ (u ^ 2 = 1 ∨ (1 - η ^ 2) * (p - 1) ∈ G) ∧
        (u ^ 5 = 1 ∨ ∃ a, p - 1 = proj a) := by
  have hη : IsPrimitiveRoot η 10 := by
    simpa only [η, Nat.cast_ofNat] using Complex.isPrimitiveRoot_exp 10 (by decide)
  rw [reachableFrame_ten_iff hr hp, add_sub_cancel, and_iff_right hp,
    show p - u * p + u - 1 = (1 - u) * (p - 1) by ring]
  constructor
  · rintro ⟨⟨i, rfl⟩, h⟩
    exact ⟨by rw [← pow_mul, mul_comm, pow_mul, η_pow_ten, one_pow], (return_power i).mp h⟩
  · rintro ⟨hu, h⟩
    obtain ⟨i, -, rfl⟩ := hη.eq_pow_of_pow_eq_one hu
    exact ⟨⟨i, rfl⟩, (return_power i).mpr h⟩

end TDCSG.Supercritical.GoldenIsotropy

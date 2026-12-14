/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SpinOddsBasic

/-!
# Branch selection, spin monodromy and normalized trace
-/

@[expose] public section

open TDCSG.Continuation.ThermalCover ZMod Finset

namespace TDCSG.Exterior.SpinOdds

noncomputable section

variable {N : ℕ} [NeZero N] {l : Letter} {x : ℂ}

/-- Exponent of the positive Fermi branch with multiplier `-stdAddChar j`. -/
def slot (j : ZMod N) : ZMod (2 * N) := ((N + 2 * j.val : ℕ) : ZMod (2 * N))

theorem slot_phase (j : ZMod N) : stdAddChar (slot j) = -stdAddChar j := by
  have h : stdAddChar (N : ZMod (2 * N)) = -1 := by
    rw [← Positive.power (l := .aInv) (.inl rfl), Positive.turn (.inl rfl)]
  rw [slot, Nat.cast_add, AddChar.map_add_eq_mul, h, neg_one_mul]
  congr 1
  rw [stdAddChar_apply, toCircle_natCast, stdAddChar_apply, toCircle_apply]
  push_cast
  congr 1
  ring

theorem slot_injective (N : ℕ) [NeZero N] : Function.Injective (slot (N := N)) := by
  intro j k h
  apply injective_stdAddChar
  rw [← neg_inj, ← slot_phase, ← slot_phase, h]

theorem slot_unit (ho : Odd N) (j : ZMod N) : IsUnit (slot j) ↔ IsUnit j := by
  have hj : j.val.Coprime N ↔ IsUnit j := by
    rw [← isUnit_iff_coprime, natCast_zmod_val]
  rw [slot, isUnit_iff_coprime, Nat.coprime_mul_iff_right, Nat.coprime_two_right,
    Nat.coprime_self_add_left, Nat.coprime_mul_iff_left, Nat.coprime_two_left, hj,
    and_iff_right ho, and_iff_right (ho.add_even (even_two_mul _))]

theorem slot_surjective (ho : Odd N) (k : ZMod (2 * N)) (hk : IsUnit k) :
    ∃ j : ZMod N, IsUnit j ∧ slot j = k := by
  let f : (ZMod N)ˣ → (ZMod (2 * N))ˣ := fun j ↦ ((slot_unit ho j).mpr j.isUnit).unit
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩
    · exact fun _ _ h ↦ Units.ext (slot_injective N (congrArg Units.val h))
    · rw [card_units_eq_totient, card_units_eq_totient,
        Nat.totient_mul (Nat.coprime_two_left.mpr ho), Nat.totient_two, one_mul]
  obtain ⟨j, hj⟩ := hf.2 hk.unit
  exact ⟨j, j.isUnit, congrArg Units.val hj⟩

/-- Which positive Fermi loop indices are required, even with polynomial
postprocessing. The sign in `Reads` converts Fermi multipliers to Bose ones. -/
theorem reads_slots (c : ZMod N → ℂ) (hx : ‖x‖ < 1) (S : Set (ZMod (2 * N))) :
    Reads c x ((fun j ↦ -stdAddChar j) '' S) ↔ ∀ j ∈ support c, slot (-j) ∈ S := by
  rw [reads_iff c hx (by rintro _ ⟨j, _, rfl⟩; rw [norm_neg, norm_phase])]
  refine forall_congr' fun j ↦ forall_congr' fun _ ↦ ?_
  constructor
  · rintro ⟨k, hk, he⟩
    have h : k = slot (-j) := injective_stdAddChar (by rw [slot_phase, ← he, neg_neg])
    exact h ▸ hk
  · exact fun h ↦ ⟨_, h, by simp only [slot_phase, neg_neg]⟩

theorem reads_primitive {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (ho : Odd N) (hx : ‖x‖ < 1) (S : Set (ZMod (2 * N))) :
    Reads χ x ((fun j ↦ -stdAddChar j) '' S) ↔ ∀ j, IsUnit j → j ∈ S := by
  rw [reads_slots _ hx]
  constructor
  · intro h k hk
    obtain ⟨j, hj, rfl⟩ := slot_surjective ho k hk
    simpa using h (-j) ((primitive_support hχ _).mpr hj.neg)
  · exact fun h j hj ↦ h _ ((slot_unit ho _).mpr ((primitive_support hχ _).mp hj).neg)

theorem degree {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (ho : Odd N) (hx : ‖x‖ < 1) (D : ℕ) [NeZero D] :
    Reads χ x (purePhases D) ↔ 2 * N ∣ D := by
  rw [pure_primitive hχ hx, (Nat.coprime_two_right.mpr ho).lcm_eq_mul, mul_comm]

/-- Synthesis with literal word exponents. No shift of the basepoint is needed. -/
theorem synthesis (hl : Positive l) (c : ZMod N → ℂ) (x : ℂ) :
    kernel c x = ∑ j ∈ support c,
      -residue c j * fermi (half N l ^ (slot (-j)).val * x) := by
  rw [linear, Finset.sum_apply]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, hl.power, natCast_zmod_val, slot_phase, bose_eq,
    neg_mul, mul_neg, neg_mul]

/-- The normalized trace of the transported positive probe. -/
theorem trace_fermi {a : ℂ} (ha : ‖a‖ = 1) (hx : ‖x‖ < 1) :
    (fermi (a * x) + fermi (-(a * x))) / 2 = -bose (a ^ 2) (x ^ 2) := by
  have h₁ : 1 - a * x ≠ 0 := sub_ne_zero.mpr (regular ha hx).symm
  have h₂ : 1 + a * x ≠ 0 := by
    simpa [sub_eq_add_neg] using sub_ne_zero.mpr (regular (a := -a) (by simpa) hx).symm
  rw [fermi, fermi, bose, ← sub_eq_add_neg, show 1 - a ^ 2 * x ^ 2 =
      (1 - a * x) * (1 + a * x) by ring]
  field_simp
  ring

/-- The same trace on an entire table retains precisely its even coefficients,
reindexed in the squared coordinate. -/
theorem trace_kernel (c : ZMod N → ℂ) (hx : ‖x‖ < 1) :
    (kernel c x + kernel c (-x)) / 2 = kernel (fun n ↦ c (2 * n)) (x ^ 2) := by
  have ht : (kernel c x + kernel c (-x)) / 2 =
      ∑ j, residue c j * bose (stdAddChar (-j) ^ 2) (x ^ 2) := by
    rw [kernel, kernel, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun j _ ↦ ?_
    have h := trace_fermi (norm_phase (-j)) hx
    rw [bose_eq, bose_eq (stdAddChar (-j)) (-x), neg_mul, neg_mul,
      mul_neg (stdAddChar (-j)), neg_neg]
    linear_combination -residue c j * h
  rw [ht]
  have hx' : ‖x ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx two_ne_zero
  refine HasSum.unique ?_ (hasSum_kernel _ hx')
  refine (hasSum_sum (s := univ) (fun (j : ZMod N) _ ↦
    (hasSum_bose (a := stdAddChar (-j) ^ 2) (by rw [norm_pow, norm_phase, one_pow]) hx').mul_left
      (residue c j))).congr_fun ?_
  intro n
  rw [← Nat.cast_two (R := ZMod N), ← Nat.cast_mul, ← residue_inversion c, sum_mul]
  exact sum_congr rfl fun j _ ↦ by rw [mul_pow, pow_mul, mul_assoc]

theorem trace_character (χ : DirichletCharacter ℂ N) (hx : ‖x‖ < 1) :
    (kernel χ x + kernel χ (-x)) / 2 = χ 2 * kernel χ (x ^ 2) := by
  rw [trace_kernel _ hx]
  have hx' : ‖x ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx two_ne_zero
  refine (hasSum_kernel _ hx').unique (((hasSum_kernel χ hx').mul_left (χ 2)).congr_fun ?_)
  intro n
  rw [map_mul, mul_assoc]

/-- The same Taylor table on the doubled cyclic group. -/
def doubled (c : ZMod N → ℂ) (n : ZMod (2 * N)) : ℂ :=
  c (castHom (dvd_mul_left N 2) (ZMod N) n)

theorem kernel_doubled (c : ZMod N → ℂ) (hx : ‖x‖ < 1) :
    kernel (doubled c) x = kernel c x := by
  refine (hasSum_kernel _ hx).unique ((hasSum_kernel _ hx).congr_fun ?_)
  intro n
  simp [doubled]

/-- For odd conductor even the projective orbit on the spin base has full
length. The first two Taylor coefficients separate all translates. -/
theorem spin_projective (χ : DirichletCharacter ℂ N) (ho : Odd N)
    (hx : ‖x‖ < 1) (j : ZMod (2 * N)) (a : ℂ) :
    germ (2 * N) x (twist (doubled χ) j) = a • germ (2 * N) x (doubled χ) ↔
      j = 0 ∧ a = 1 := by
  rw [projective_iff _ hx]
  constructor
  · intro h
    have h₁ : stdAddChar j = a := by simpa using h 1 (by simp [doubled])
    have hu : IsUnit (2 : ZMod N) := by
      simpa using (isUnit_iff_coprime 2 N).mpr (Nat.coprime_two_left.mpr ho)
    have h₂ := h 2 (by rw [doubled, map_ofNat]; exact MulChar.apply_ne_zero_iff.mpr hu)
    rw [← h₁, injective_stdAddChar.eq_iff, two_mul j] at h₂
    have hj : j = 0 := add_right_cancel (h₂.trans (zero_add j).symm)
    exact ⟨hj, h₁.symm.trans (by rw [hj, AddChar.map_zero_eq_one])⟩
  · rintro ⟨rfl, rfl⟩ n _
    rw [mul_zero, AddChar.map_zero_eq_one]

end

end TDCSG.Exterior.SpinOdds

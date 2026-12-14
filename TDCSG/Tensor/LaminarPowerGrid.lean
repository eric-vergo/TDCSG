/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarPowerProjector
import Mathlib.Tactic.FieldSimp

/-!
# Arithmetic and norm estimates for a tensor power

A test with integer coefficients after scaling can force an entire mixed
product to vanish even when the individual terms in its expansion are large.
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar.Power

open Finset

noncomputable section

open WithLp

variable {X I : Type*} [Fintype I]

/-- The coefficient lattice in the given bases. -/
def Grid (a : ℂ) (Y : X → ℂ) : Prop := ∀ x, ∃ z : ℤ, Y x = a * z

/-- Denominator control for an operator, uniformly in the input lattice. -/
def Integral (N : ℕ) (P : Module.End ℂ (X → ℂ)) : Prop :=
  ∀ (a : ℂ) (Y : X → ℂ), Grid a Y → Grid a ((N : ℂ) • P Y)

/-- Tensor product, with the slots in their original order. -/
def product (Y : I → X → ℂ) (x : I → X) : ℂ := ∏ i, Y i (x i)

open Classical in
/-- Use the first tensor in the designated slots and the second elsewhere. -/
def mix [DecidableEq I] (s : Finset I) (E Y : X → ℂ) : (I → X) → ℂ :=
  product (fun i ↦ if i ∈ s then E else Y)

/-- Frobenius length of a coefficient array. -/
def size [Fintype X] (x : X → ℂ) : ℝ := ‖toLp 2 x‖

open Classical in
/-- A product test suppressing all words containing many copies of the approximant. -/
def Reject (P : Module.End ℂ ((I → X) → ℂ)) (Z : X → ℂ) (a : ℕ) : Prop :=
  ∀ (Y : I → X → ℂ) (s : Finset I), a ≤ s.card → (∀ i ∈ s, Y i = Z) →
    P (product Y) = 0

variable {N : ℕ} {a : ℂ} {Y : X → ℂ}

theorem Grid.sum {J : Type*} {s : Finset J} {Z : J → X → ℂ}
    (h : ∀ j ∈ s, Grid a (Z j)) : Grid a (∑ j ∈ s, Z j) := by
  classical
  intro x
  choose! z hz using fun j hj ↦ h j hj x
  refine ⟨∑ j ∈ s, z j, ?_⟩
  rw [Finset.sum_apply, Int.cast_sum, mul_sum]
  exact sum_congr rfl hz

theorem Grid.sub {Z : X → ℂ} (h : Grid a Y) (hz : Grid a Z) : Grid a (Y - Z) := by
  intro x
  obtain ⟨u, hu⟩ := h x
  obtain ⟨v, hv⟩ := hz x
  exact ⟨u - v, by simp [hu, hv, mul_sub]⟩

theorem Grid.smul (h : Grid a Y) (n : ℤ) : Grid a ((n : ℂ) • Y) := by
  intro x
  obtain ⟨u, hu⟩ := h x
  exact ⟨n * u, by simp [hu, mul_left_comm]⟩

theorem Integral.comp {M : ℕ} {P Q : Module.End ℂ (X → ℂ)}
    (h : Integral N P) (hq : Integral M Q) : Integral (N * M) (P.comp Q) := by
  intro a Y hy
  simpa [smul_smul] using h a _ (hq a Y hy)

theorem integral_test {G : Type*} [Group G] [Fintype G] (c : G → ℤ)
    (ρ : Representation ℂ G (X → ℂ))
    (hρ : ∀ g a Y, Grid a Y → Grid a (ρ g Y)) :
    Integral (Fintype.card G) (test c ρ) := by
  intro a Y hy
  rw [test_apply, smul_sub, smul_inv_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  exact (show Grid a ((Fintype.card G : ℂ) • Y) by
    simpa using hy.smul (Fintype.card G)).sub (Grid.sum fun g _ ↦ (hρ g a Y hy).smul _)

variable [Fintype X]

theorem size_nonneg (Y : X → ℂ) : 0 ≤ size Y := norm_nonneg _

theorem Grid.zero_of_small (h : Grid a Y) (hy : size Y < ‖a‖) : Y = 0 := by
  funext x
  obtain ⟨z, hz⟩ := h x
  by_cases hn : z = 0
  · simp [hz, hn]
  have hle : ‖Y x‖ ≤ size Y := PiLp.norm_apply_le (toLp 2 Y) x
  rw [hz, norm_mul, Complex.norm_intCast] at hle
  have hi : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  exact False.elim ((hle.trans_lt hy).not_ge (le_mul_of_one_le_right (norm_nonneg _) hi))

theorem size_product [DecidableEq I] (W : I → X → ℂ) : size (product W) = ∏ i, size (W i) := by
  apply (sq_eq_sq₀ (size_nonneg _) (prod_nonneg fun _ _ ↦ size_nonneg _)).mp
  simp only [size, PiLp.norm_sq_eq_of_L2, ← prod_pow, product, norm_prod]
  rw [Fintype.prod_sum]

theorem size_mix [DecidableEq I] {C η : ℝ} {E : X → ℂ} (s : Finset I)
    (hE : size E ≤ η * C) (hY : size Y ≤ C) :
    size (mix s E Y) ≤ η ^ s.card * C ^ Fintype.card I := by
  rw [mix, size_product, ← prod_mul_prod_compl s]
  have he : (∏ i ∈ s, size (if i ∈ s then E else Y)) = size E ^ s.card := by
    exact (prod_congr rfl fun i hi ↦ by rw [ite_eq_left hi]).trans (prod_const _)
  have hy : (∏ i ∈ sᶜ, size (if i ∈ s then E else Y)) = size Y ^ sᶜ.card := by
    exact (prod_congr rfl fun i hi ↦ by rw [ite_eq_right (mem_compl.mp hi)]).trans (prod_const _)
  rw [he, hy]
  refine (mul_le_mul (pow_le_pow_left₀ (size_nonneg _) hE _)
    (pow_le_pow_left₀ (size_nonneg _) hY _) (pow_nonneg (size_nonneg _) _)
    (pow_nonneg ((size_nonneg _).trans hE) _)).trans_eq ?_
  rw [mul_pow, mul_assoc, ← pow_add, card_add_card_compl]

open Classical in
omit [Fintype X] in
theorem product_add [DecidableEq I] (U V : I → X → ℂ) :
    product (U + V) = ∑ s : Finset I, product (fun i ↦ if i ∈ s then U i else V i) := by
  funext x
  simp only [product, Pi.add_apply, Fintype.prod_add, Finset.sum_apply]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← prod_mul_prod_compl s (fun i ↦ (if i ∈ s then U i else V i) (x i))]
  exact congrArg₂ (· * ·) (prod_congr rfl fun i hi ↦ by rw [ite_eq_left hi])
    (prod_congr rfl fun i hi ↦ by rw [ite_eq_right (mem_compl.mp hi)])

open Classical in
omit [Fintype X] in
private theorem product_grid [DecidableEq I] {W : I → X → ℂ} (s : Finset I)
    {d : ℕ} (hd : d ≤ s.card)
    {B : ℂ} {Q : ℕ} (h : ∀ i, Grid (B * if i ∈ s then (Q : ℂ) else 1) (W i)) :
    Grid (B ^ Fintype.card I * (Q : ℂ) ^ d) (product W) := by
  intro x
  choose z hz using fun i ↦ h i (x i)
  refine ⟨(Q : ℤ) ^ (s.card - d) * ∏ i, z i, ?_⟩
  simp only [product, hz, prod_mul_distrib, prod_const, card_univ,
    Fintype.prod_ite_mem s (fun _ ↦ (Q : ℂ))]
  push_cast
  rw [← mul_assoc, mul_assoc (B ^ _) ((Q : ℂ) ^ d), ← pow_add, Nat.add_sub_of_le hd]

open Classical in
omit [Fintype X] in
private theorem mixed_grid [DecidableEq I] {P : Module.End ℂ ((I → X) → ℂ)}
    {a d Q : ℕ} {B : ℂ} {E Z G : X → ℂ} (s : Finset I)
    (hN : Integral N P) (hp : Reject P Z a) (hs : a + d + s.card ≤ Fintype.card I)
    (he : Grid B E) (hz : Grid B Z) (hg : Grid (B * Q) G) :
    Grid (B ^ Fintype.card I * (Q : ℂ) ^ d) ((N : ℂ) • P (mix s E (Z + G))) := by
  let U := fun i ↦ if i ∈ s then (0 : X → ℂ) else G
  let V := fun i ↦ if i ∈ s then E else Z
  have h : mix s E (Z + G) = product (U + V) := by
    unfold mix
    congr 1
    funext i
    by_cases hi : i ∈ s <;> simp [U, V, hi, add_comm]
  rw [h, product_add, map_sum, smul_sum]
  refine Grid.sum fun r _ ↦ ?_
  by_cases hr : d ≤ r.card
  · apply hN
    apply product_grid r hr
    intro i
    by_cases hi : i ∈ r
    · simp only [hi, ite_true, U]
      split
      · exact fun _ ↦ ⟨0, by simp⟩
      · exact hg
    · simp only [hi, ite_false, mul_one, V]
      split
      · exact he
      · exact hz
  · have hl : a ≤ (s ∪ r)ᶜ.card := by
      rw [card_compl]
      have := card_union_le s r
      omega
    rw [hp _ _ hl (fun i hi ↦ by
      have hm := not_or.mp (mt mem_union.mpr (mem_compl.mp hi))
      simp [V, hm.1, hm.2]), smul_zero]
    exact fun _ ↦ ⟨0, by simp⟩

open Classical in
/-- A quantitative test of low rank. The threshold pays for the operator
denominator only once, even for unbounded divisible noise. -/
theorem Reject.bound [DecidableEq I] {P : Module.End ℂ ((I → X) → ℂ)} {a d k Q : ℕ}
    {B : ℂ} {C η : ℝ} {E Z G : X → ℂ}
    (hp : Reject P Z a) (hN : Integral N P) (hn : 0 < N)
    (hc : ∀ W, size (P W) ≤ size W) (ht : a + d + k ≤ Fintype.card I)
    (he : Grid B E) (hz : Grid B Z) (hg : Grid (B * Q) G)
    (he' : size E ≤ η * C) (hz' : size (Z + G) ≤ C) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hq : (N : ℝ) * C ^ Fintype.card I < ‖B‖ ^ Fintype.card I * (Q : ℝ) ^ d) :
    size (P (product (fun _ ↦ E + (Z + G)))) ≤
      2 ^ Fintype.card I * (η ^ k * C ^ Fintype.card I) := by
  have hC := (size_nonneg _).trans hz'
  have hstep (s : Finset I) :
      size (P (mix s E (Z + G))) ≤ η ^ k * C ^ Fintype.card I := by
    have hs := (hc (mix s E (Z + G))).trans (size_mix s he' hz')
    by_cases hk : k ≤ s.card
    · exact hs.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hη hη' hk) (pow_nonneg hC _))
    have hle := hs.trans (mul_le_of_le_one_left (pow_nonneg hC _)
      (pow_le_one₀ hη hη'))
    have hsmall := (mixed_grid s hN hp (d := d) (by omega) he hz hg).zero_of_small
    have hv : (N : ℂ) • P (mix s E (Z + G)) = 0 := hsmall (by
      rw [size, toLp_smul, norm_smul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
        Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg N)).trans_lt hq)
    rw [(smul_eq_zero.mp hv).resolve_left (Nat.cast_ne_zero.mpr hn.ne')]
    simp only [size, toLp_zero, norm_zero]
    positivity
  change size (P (product ((fun _ : I ↦ E) + (fun _ : I ↦ Z + G)))) ≤ _
  rw [product_add, map_sum, size, toLp_sum]
  apply (norm_sum_le _ _).trans
  change ∑ s : Finset I, size (P (mix s E (Z + G))) ≤ _
  refine (sum_le_sum fun s _ ↦ hstep s).trans_eq ?_
  simp [Fintype.card_finset]

end

end TDCSG.Tensor.Laminar.Power

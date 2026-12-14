/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarSparsePrune
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Sparse sampling for triangle wires with two errors
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar.Sparse

open Finset

noncomputable section

variable {n : ℕ} {J : Type*} [Fintype J]

private theorem entry_cost (z : ℂ) (hz : z ≠ 0) (b : ℕ)
    (hg : ∃ k : ℤ, (2 : ℂ) ^ b * z = k) :
    1 ≤ ((2 : ℝ) ^ b) ^ 2 * ‖z‖ ^ 2 := by
  obtain ⟨k, hk⟩ := hg
  have hn : (k : ℂ) ≠ 0 := hk ▸ mul_ne_zero (by norm_num) hz
  have h : (1 : ℝ) ≤ ‖(k : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (by exact_mod_cast hn : k ≠ 0)
  rw [← mul_pow]
  apply one_le_pow₀
  rw [← hk, norm_mul] at h
  simpa using h

/-- Bad centres and outside errors spend disjoint parts of the same budget. -/
theorem cost (E : Addr n → ℂ) (b : ℕ) (hg : ∀ a, ∃ z : ℤ, (2 : ℂ) ^ b * E a = z)
    {s u : ℝ} (hs : 0 ≤ s) (hu : 1 / 2 ≤ u) (hb : s * ((2 : ℝ) ^ b) ^ 2 ≤ u) :
    ((n : ℝ) ^ 3 - #(healthy E)) / 2 + #(outside E) * s ≤ u * mass E := by
  classical
  let A := ((healthy E)ᶜ).image triangle
  let B := outside E
  have hu0 : 0 ≤ u := by linarith
  have hA : #A + #(healthy E) = n ^ 3 := by
    unfold A
    rw [card_image_of_injective _ triangle_injective, card_compl,
      Nat.sub_add_cancel (card_le_univ _)]
    simp [Triple]
  have ha : (n : ℝ) ^ 3 - #(healthy E) = #A :=
    sub_eq_iff_eq_add.mpr (by exact_mod_cast hA.symm)
  have hd : Disjoint A B := by
    refine disjoint_left.mpr fun a ha hb ↦ ?_
    obtain ⟨d, _, rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hb).2.1 (Set.mem_range_self _)
  have hm : mass E = ∑ a, ‖E a‖ ^ 2 := by
    unfold mass
    congr 1
    ext; simp
  rw [ha, hm, mul_sum]
  refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := A ∪ B)
    (fun _ ↦ mul_nonneg hu0 (sq_nonneg _)))
  rw [sum_union hd]
  apply add_le_add
  · have h (a) (ha : a ∈ A) : 1 / 2 ≤ u * ‖E a‖ ^ 2 := by
      obtain ⟨d, hd, rfl⟩ := mem_image.mp ha
      have hn := mem_compl.mp hd
      have hn : 1 ≤ ‖E (triangle d)‖ :=
        not_lt.mp fun h ↦ hn (mem_filter.mpr ⟨mem_univ _, h⟩)
      exact hu.trans (le_mul_of_one_le_right hu0 (one_le_pow₀ hn))
    simpa [div_eq_mul_inv] using sum_le_sum h
  · have h (a) (ha : a ∈ B) : s ≤ u * ‖E a‖ ^ 2 := by
      have hc := entry_cost _ (mem_filter.mp ha).2.2 b (hg a)
      calc
        _ ≤ s * (((2 : ℝ) ^ b) ^ 2 * ‖E a‖ ^ 2) := le_mul_of_one_le_right hs hc
        _ ≤ _ := by rw [← mul_assoc]; gcongr
    simpa [B] using sum_le_sum h

open Classical in
private theorem counts (E : Addr n → ℂ) {s p R : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ w : Sample (Wire n) (Pair n),
      (#{d ∈ healthy E | Kept w (request (triangle d))} : ℝ) ≤
        R + (#{x ∈ rivals (healthy E) | Kept w (joint x)} : ℝ) +
        (#{a ∈ outside E | Kept w (request a)} : ℝ)) :
    #(healthy E) * (s ^ 3 * p ^ 3) ≤ R +
      (#(healthy E) * (3 * (n : ℝ))) * (s ^ 4 * p ^ 5) + #(outside E) * (s ^ 4 * p ^ 3) := by
  have he := average_bound hs hp (healthy E) (rivals (healthy E)) (outside E)
    (fun d ↦ request (triangle d)) joint request h
  simp only [request_triangle, card_graph, sum_const, nsmul_eq_mul] at he
  refine he.trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · have hr (x) (hx : x ∈ rivals (healthy E)) :=
      mul_le_mul (pow_le_pow_of_le_one hs.1 hs.2 (joint_counts _ _ hx).1)
        (pow_le_pow_of_le_one hp.1 hp.2 (joint_counts _ _ hx).2)
        (pow_nonneg hp.1 _) (pow_nonneg hs.1 _)
    have hl := sum_le_sum hr
    rw [sum_const, nsmul_eq_mul] at hl
    refine hl.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg hs.1 _)
      (pow_nonneg hp.1 _)))
    exact_mod_cast card_rivals (healthy E)
  · have hr (a) (ha : a ∈ outside E) :
        s ^ #(request a).1 * p ^ #(request a).2 ≤ s ^ 4 * p ^ 3 := by
      have h2 : #(request a).2 = 3 := card_graph a
      rw [h2]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hs.1 hs.2 (off_wire _ (mem_filter.mp ha).2.1)) (pow_nonneg hp.1 _)
    simpa using sum_le_sum hr

private theorem combine {s p H O R u M : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p) (hH : 0 ≤ H)
    (hc : 6 * n * s * p ^ 2 ≤ 1)
    (ha : H * (s ^ 3 * p ^ 3) ≤ R + H * (3 * n) * (s ^ 4 * p ^ 5) + O * (s ^ 4 * p ^ 3))
    (hb : ((n : ℝ) ^ 3 - H) / 2 + O * s ≤ u * M) :
    (s * p) ^ 3 * ((n : ℝ) ^ 3 / 2 - u * M) ≤ R := by
  linear_combination ha + (s * p) ^ 3 * hb + (H * (s * p) ^ 3 / 2) * hc

/-- Arbitrary even error and a second dyadic error. The symbol rate is
`s` and the local-pair rate is `p`. One may use `u = max (1/2) (s * 4^b)`. -/
theorem assigned (T : J → Addr n → ℂ) (b : ℕ) (E : Addr n → ℂ)
    (he : ∀ a, ∃ z : ℤ, (target (n := n) - (∑ j, T j) - E) a = 2 * (z : ℂ))
    (hg : ∀ a, ∃ z : ℤ, (2 : ℂ) ^ b * E a = z)
    {s p u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hu : 1 / 2 ≤ u) (hb : s * ((2 : ℝ) ^ b) ^ 2 ≤ u) (hc : 6 * n * s * p ^ 2 ≤ 1)
    (c : J → Fin 3) :
    (s * p) ^ 3 * ((n : ℝ) ^ 3 / 2 - u * mass E) ≤
      ∑ j, ((flatten (T j) {c j}).rank : ℝ) :=
  combine hs.1 hp.1 (Nat.cast_nonneg _) hc (counts E hs hp (prune T b E he hg c))
    (cost E b hg hs.1 hu hb)

variable [Nonempty J]

/-- One summand pays on all three cuts, including when the divisible
error is only required to be even. -/
theorem simultaneous (T : J → Addr n → ℂ) (b : ℕ) (E : Addr n → ℂ)
    (he : ∀ a, ∃ z : ℤ, (target (n := n) - (∑ j, T j) - E) a = 2 * (z : ℂ))
    (hg : ∀ a, ∃ z : ℤ, (2 : ℂ) ^ b * E a = z)
    {s p u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hu : 1 / 2 ≤ u) (hb : s * ((2 : ℝ) ^ b) ^ 2 ≤ u) (hc : 6 * n * s * p ^ 2 ≤ 1) :
    ∃ j, ∀ i : Fin 3, (s * p) ^ 3 * ((n : ℝ) ^ 3 / 2 - u * mass E) ≤
        (Fintype.card J : ℝ) * (flatten (T j) {i}).rank := by
  by_contra! hn
  choose c h using hn
  have hl := sum_lt_sum_of_nonempty univ_nonempty fun j (_ : j ∈ univ) ↦ h j
  rw [← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hl
  exact hl.not_ge (mul_le_mul_of_nonneg_left (assigned T b E he hg hs hp hu hb hc c)
    (Nat.cast_nonneg _))

/-- At a fixed relative error, use symbol rate `1/(2·4^b)`.
For `6ns ≥ 1`, the choice `p = 1/√(6ns)` yields growth of order `(ns)^(3/2)`. -/
theorem relative (T : J → Addr n → ℂ) (b : ℕ) (E : Addr n → ℂ)
    (he : ∀ a, ∃ z : ℤ, (target (n := n) - (∑ j, T j) - E) a = 2 * (z : ℂ))
    (hg : ∀ a, ∃ z : ℤ, (2 : ℂ) ^ b * E a = z)
    {ε p : ℝ} (hm : mass E ≤ ε ^ 2 * mass (target (n := n)))
    (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hc : 6 * n * (1 / (2 * ((2 : ℝ) ^ b) ^ 2)) * p ^ 2 ≤ 1) :
    ∃ j, ∀ i : Fin 3,
      (n * p / (2 * ((2 : ℝ) ^ b) ^ 2)) ^ 3 * (1 - ε ^ 2) / 2 ≤
        (Fintype.card J : ℝ) * (flatten (T j) {i}).rank := by
  let s : ℝ := 1 / (2 * ((2 : ℝ) ^ b) ^ 2)
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by unfold s; positivity, div_le_self (by norm_num) ?_⟩
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (one_le_pow₀ (by norm_num)))
  have hb : s * ((2 : ℝ) ^ b) ^ 2 ≤ 1 / 2 := by unfold s; field_simp; exact le_rfl
  obtain ⟨j, hj⟩ := simultaneous T b E he hg hs hp le_rfl hb hc
  refine ⟨j, fun i ↦ le_trans ?_ (hj i)⟩
  rw [mass_target] at hm
  have h : 0 ≤ (s * p) ^ 3 := pow_nonneg (mul_nonneg hs.1 hp.1) _
  have h' : (n * p / (2 * ((2 : ℝ) ^ b) ^ 2)) ^ 3 = (s * p) ^ 3 * (n : ℝ) ^ 3 := by
    unfold s
    ring
  rw [h']
  linear_combination ((s * p) ^ 3 / 2) * hm

/-- No parameter choice remains. For `n ≥ 4^b / 3` the certificate grows as
`(n / (12 · 4^b))^(3/2)` times half the retained squared mass fraction. -/
theorem sqrt_bound (T : J → Addr n → ℂ) (b : ℕ) (E : Addr n → ℂ)
    (he : ∀ a, ∃ z : ℤ, (target (n := n) - (∑ j, T j) - E) a = 2 * (z : ℂ))
    (hg : ∀ a, ∃ z : ℤ, (2 : ℂ) ^ b * E a = z)
    {ε : ℝ} (hm : mass E ≤ ε ^ 2 * mass (target (n := n)))
    (hn : ((2 : ℝ) ^ b) ^ 2 ≤ 3 * n) :
    ∃ j, ∀ i : Fin 3,
      (Real.sqrt (n / (12 * ((2 : ℝ) ^ b) ^ 2))) ^ 3 * (1 - ε ^ 2) / 2 ≤
        (Fintype.card J : ℝ) * (flatten (T j) {i}).rank := by
  let B : ℝ := ((2 : ℝ) ^ b) ^ 2
  have hB : 0 < B := by unfold B; positivity
  have h3 : 0 < 3 * (n : ℝ) := hB.trans_le hn
  have hn' : 0 < (n : ℝ) := by linarith
  let p := Real.sqrt (B / (3 * n))
  have hp : p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ((div_le_one h3).mpr hn)⟩
  have h2 : p ^ 2 = B / (3 * n) := Real.sq_sqrt (by positivity)
  have hc : 6 * n * (1 / (2 * B)) * p ^ 2 ≤ 1 := by
    rw [h2]
    field_simp
    norm_num
  have h : n * p / (2 * B) = Real.sqrt (n / (12 * B)) := by
    refine (sq_eq_sq₀ (by unfold p; positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (by positivity), div_pow, mul_pow, h2]
    field_simp
    ring
  rw [← h]
  exact relative T b E he hg hm hp hc

end

end TDCSG.Tensor.Laminar.Sparse

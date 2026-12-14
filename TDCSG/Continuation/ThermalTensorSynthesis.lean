/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ThermalTensorBasic

/-!
# Synthesis and the exact coefficient criterion
-/

@[expose] public section

namespace TDCSG.Continuation.ThermalTensor

open Polynomial ThermalCover

noncomputable section

variable {s : Set ℂ} {r t : ℂ} {m d : ℕ} {p : ℂ[X]}

variable {f g : ℂ → ℂ}

theorem Reads.scale (hf : Reads s r t m d f) (a : ℂ) :
    Reads s r t m d (fun x ↦ a * f x) := by
  simpa only [zero_add] using (Reads.const a 0).mul hf

theorem Reads.sub (hf : Reads s r t m d f) (hg : Reads s r t m d g) :
    Reads s r t m d (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hf.add (hg.scale (-1))

theorem Reads.sum {ι : Type*} (u : Finset ι) {f : ι → ℂ → ℂ}
    (h : ∀ i ∈ u, Reads s r t m d (f i)) :
    Reads s r t m d (fun x ↦ ∑ i ∈ u, f i x) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using Reads.const (s := s) (r := r) (t := t) (m := m) 0 d
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private theorem block (hs : Regular s r t m) (hr : r ≠ 1) (j : ℕ)
    (hj : j ≤ (frame r 1).natDegree) :
    Reads s r t m 1 (fun x ↦ x ^ j / (frame r 1).eval x) := by
  have hu : Reads s r t m 1 fermi := by
    simpa using Reads.slow (s := s) (r := r) (t := t) (m := m) 1 (.inl rfl)
  have hw : Reads s r t m 1 (fun x ↦ fermi (r * x)) := .slow _ (.inr rfl)
  have h : Reads s r t m 1 (fun x ↦ x / (frame r 1).eval x) := by
    apply ((hu.sub hw).scale (1 - r)⁻¹).congr
    intro x hx
    have hn := (hs x hx).1
    simp only [frame, eval_mul, eval_add, eval_one, eval_C, eval_X,
      ne_eq, mul_eq_zero, not_or, pow_one] at hn
    simp [frame, fermi]
    field_simp [hn.1, hn.2, sub_ne_zero.mpr hr.symm]
    ring
  match j with
  | 0 =>
    apply (((Reads.const 1 1).sub hu).sub (h.scale r)).congr
    intro x hx
    have hn := (hs x hx).1
    simp only [frame, eval_mul, eval_add, eval_one, eval_C, eval_X,
      ne_eq, mul_eq_zero, not_or, pow_one] at hn
    simp only [pow_zero, frame, eval_mul, eval_add, eval_C, eval_one, pow_one, eval_X, fermi]
    rw [sub_eq_iff_eq_add, ← mul_div_assoc, ← add_div, mul_comm (1 + x),
      ← div_div, div_self hn.2]
    field_simp [hn.1]
    ring
  | 1 => simpa
  | j + 2 =>
    have hr₀ : r ≠ 0 := by
      rintro rfl
      simp at hj
    rw [degree_two hr₀] at hj
    obtain rfl : j = 0 := by omega
    apply ((hu.sub h).scale r⁻¹).congr
    intro x hx
    have hn := (hs x hx).1
    simp only [frame, eval_mul, eval_add, eval_one, eval_C, eval_X,
      ne_eq, mul_eq_zero, not_or, pow_one] at hn
    simp [frame, fermi]
    field_simp [hn.1, hn.2]
    ring

private theorem powerBlock (hs : Regular s r t m) (hr : r ≠ 1) (j : ℕ)
    (hj : j ≤ d * (frame r 1).natDegree) :
    Reads s r t m d (fun x ↦ x ^ j / (frame r 1).eval x ^ d) := by
  induction d generalizing j with
  | zero =>
    obtain rfl : j = 0 := by simpa using hj
    simpa using Reads.const (s := s) (r := r) (t := t) (m := m) 1 0
  | succ d ih =>
    rw [add_mul, one_mul] at hj
    let k := (frame r 1).natDegree
    apply ((ih (j - k) (by unfold k; omega)).mul
      (block hs hr (min j k) (min_le_right _ _))).congr
    intro x _
    dsimp
    rw [div_mul_div_comm, ← pow_add, ← pow_succ, show j - k + min j k = j by omega]

/-- The bounded polynomial numerators over the slow denominator power
are all obtainable by genuine products of the slow observations. -/
theorem numerator (hs : Regular s r t m) (hr : r ≠ 1)
    (hp : p.natDegree ≤ d * (frame r 1).natDegree) :
    Reads s r t m d (fun x ↦ p.eval x / (frame r 1).eval x ^ d) := by
  refine (Reads.sum (f := fun i x ↦ p.coeff i * (x ^ i / (frame r 1).eval x ^ d))
    p.support fun i hi ↦ (powerBlock hs hr i ((le_natDegree_of_mem_supp i hi).trans hp)).scale
      (p.coeff i)).congr ?_
  intro x _
  dsimp
  conv_rhs => lhs; rhs; rw [p.as_sum_support_C_mul_X_pow]
  simp [eval_finsetSum, Finset.sum_div, mul_div_assoc]


/-- Split the numerator at the fast frequency. -/
theorem Gap.reads (hs : Regular s r t m) (hr : r ≠ 1) (hp : p.natDegree < m)
    (hg : Gap p r m d) : Reads s r t m (d + 1) (target p m) := by
  let D := frame r 1
  let H := p * D ^ d
  let L := H %ₘ X ^ m
  let U := H /ₘ X ^ m
  have h : L + X ^ m * U = H := modByMonic_add_div _ _
  have hl : L.natDegree ≤ d * D.natDegree := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    by_cases hm : j < m
    · have h' := congrArg (fun f : ℂ[X] ↦ f.coeff j) h
      have hu : (X ^ m * U).coeff j = 0 :=
        X_pow_dvd_iff.mp (dvd_mul_right _ _) j hm
      change (L + X ^ m * U).coeff j = _ at h'
      rw [coeff_add, hu, add_zero] at h'
      exact h'.trans (hg j hj hm)
    · have hm' : (X : ℂ[X]) ^ m ≠ 1 := by
        intro he
        have := congrArg natDegree he
        simp only [natDegree_X_pow, natDegree_one] at this
        omega
      have hlt := H.natDegree_modByMonic_lt (monic_X_pow m) hm'
      rw [natDegree_X_pow] at hlt
      exact coeff_eq_zero_of_natDegree_lt (hlt.trans_le (le_of_not_gt hm))
  have hu : U.natDegree ≤ d * D.natDegree := by
    unfold U H
    rw [natDegree_divByMonic _ (monic_X_pow m), natDegree_X_pow]
    have h' := natDegree_mul_le (p := p) (q := D ^ d)
    rw [natDegree_pow] at h'
    omega
  have hv : Reads s r t m 1 (fun x ↦ fermi (x ^ m)) := by
    simpa using Reads.fast (s := s) (r := r) (t := t) (m := m) 1 (.inl rfl)
  apply ((numerator hs hr hl).mul ((Reads.const 1 1).sub hv) |>.add
    ((numerator hs hr hu).mul hv)).congr
  intro x hx
  have hD := (hs x hx).1
  have hn := (hs x hx).2
  simp only [frame, eval_mul, eval_pow, eval_add, eval_one, eval_C, eval_X,
    ne_eq, mul_eq_zero, not_or] at hn
  have h' := congrArg (eval x) h
  simp only [H, D, eval_add, eval_mul, eval_pow, eval_X] at h'
  simp only [target, fermi]
  field_simp [hn.1]
  linear_combination h'

/-- Exact total degree criterion for complex tables on any infinite
regular chart. -/
theorem reads_iff (hs : s.Infinite) (hreg : Regular s r t m) (hr : r ≠ 1)
    (hc : IsCoprime (frame r 1) (frame t m)) (hp : p.natDegree < m) :
    Reads s r t m (d + 1) (target p m) ↔ Gap p r m d :=
  ⟨fun hf ↦ hf.gap hs hreg hc, fun hg ↦ hg.reads hreg hr hp⟩

end

end TDCSG.Continuation.ThermalTensor

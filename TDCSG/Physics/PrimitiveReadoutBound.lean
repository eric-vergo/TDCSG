/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ActionReadoutBasic

/-!
# Three successive labels on a five-cycle

In the gauged Fourier basis the shift carries a phase only at the wrap.
Mode zero is forbidden at input, but available at output. The three windows
ending at modes 1, 3 and 4 cover each input twice. Saturating all three
would force the first row of the code projection to be half an identity row.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate
open TDCSG.Physics.ActionReadout

namespace TDCSG.Physics.PrimitiveReadout

variable {X I : Type*} [Fintype X] [Fintype I]

/-- First index for the mode or the lift, second for the unit residue. -/
abbrev Grid (X : Type*) := Space (Fin 5 × X)

/-- The shift in the basis whose mode t contains the t-th power of the local phase. -/
def step (ω : X → ℂ) (x : Grid X) : Grid X :=
  WithLp.toLp 2 fun p ↦ ![ω p.2 * x (4, p.2), x (0, p.2), x (1, p.2),
    x (2, p.2), x (3, p.2)] p.1

/-- Label register followed by message register. -/
def outputs (ω : X → ℂ) (c : I → Grid X) (z : Fin 3 × I) : Grid X :=
  (step ω)^[z.1.val] (c z.2)

/-- Encoders with no constant input mode and orthonormal joint outputs. -/
def Code (ω : X → ℂ) (c : I → Grid X) : Prop :=
  (∀ i a, c i (0, a) = 0) ∧ Joint (outputs ω c)

private def entry (v : I → Space X) (x y : X) : ℂ :=
  ∑ i, v i x * conj (v i y)

omit [Fintype X] in
private lemma entry_conj (v : I → Space X) (x y : X) :
    conj (entry v x y) = entry v y x := by
  simp [entry, mul_comm]

private lemma entry_row {v : I → Space X} (hv : Orthonormal ℂ v) (x : X) :
    ∑ y, Complex.normSq (entry v x y) = (entry v x x).re := by
  classical
  have h (i j : I) : ∑ y, v j y * conj (v i y) = if i = j then 1 else 0 := by
    simpa only [PiLp.inner_apply, RCLike.inner_apply] using orthonormal_iff_ite.mp hv i j
  have he : ∑ y, entry v x y * conj (entry v x y) = entry v x x := by
    simp only [entry_conj]
    simp only [entry, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, v i x * conj (v j x) * ∑ y, v j y * conj (v i y) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      _ = _ := by simp [h]
  simpa [Complex.mul_conj] using congrArg Complex.re he

private lemma entry_le {v : I → Space X} (hv : Orthonormal ℂ v) (x : X) :
    (entry v x x).re ≤ 1 := by
  have h := Finset.single_le_sum (f := fun y ↦ Complex.normSq (entry v x y))
    (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ x)
  rw [entry_row hv, Complex.normSq_apply] at h
  nlinarith [sq_nonneg (entry v x x).im]

private lemma saturated {v : I → Space X} (hv : Orthonormal ℂ v) (x : X)
    (h : (entry v x x).re = 1) [DecidableEq X] (y : X) :
    entry v x y = if x = y then 1 else 0 := by
  have hd : entry v x x = 1 := by
    apply Complex.ext h
    simp [entry, Complex.mul_conj]
  split_ifs with he
  · exact he ▸ hd
  have hs := entry_row hv x
  rw [h, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hd, Complex.normSq_one] at hs
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Complex.normSq_nonneg _)).mp
    (show ∑ y ∈ Finset.univ.erase x, Complex.normSq (entry v x y) = 0 by linarith)
  exact Complex.normSq_eq_zero.mp (hz _ (Finset.mem_erase.mpr ⟨Ne.symm he, Finset.mem_univ _⟩))

private lemma trace_entry {v : I → Space X} (hv : Orthonormal ℂ v) :
    ∑ x, (entry v x x).re = Fintype.card I := by
  classical
  have h (i : I) : ∑ x, v i x * conj (v i x) = 1 := by
    simpa only [PiLp.inner_apply, RCLike.inner_apply, ite_true] using orthonormal_iff_ite.mp hv i i
  simp only [entry, ← Complex.re_sum]
  rw [Finset.sum_comm]
  simp [h]

variable {ω : X → ℂ} {c : I → Grid X}

omit [Fintype I] in
private lemma Code.orthonormal (hc : Code ω c) : Orthonormal ℂ c :=
  (show Orthonormal ℂ (outputs ω c) from hc.2).comp
    (fun i ↦ (0, i)) (fun _ _ h ↦ congrArg Prod.snd h)

omit [Fintype X] in
private lemma entries (ω : X → ℂ) (c : I → Grid X) (x y : Fin 5 × X) :
    entry (outputs ω c) x y = entry c x y + entry (step ω ∘ c) x y +
      entry (step ω ∘ step ω ∘ c) x y := by
  unfold entry
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  rfl

private lemma diagonal (hc : Code ω c) (hω : ∀ a, ω a * conj (ω a) = 1) (a : X) :
    entry (outputs ω c) (1, a) (1, a) = entry c (1, a) (1, a) + entry c (4, a) (4, a) ∧
    entry (outputs ω c) (3, a) (3, a) = entry c (3, a) (3, a) + entry c (2, a) (2, a) +
      entry c (1, a) (1, a) ∧
    entry (outputs ω c) (4, a) (4, a) = entry c (4, a) (4, a) + entry c (3, a) (3, a) +
      entry c (2, a) (2, a) := by
  have he (z : ℂ) : ω a * z * conj (ω a * z) = z * conj z := by
    rw [map_mul, mul_mul_mul_comm, hω, one_mul]
  simp only [entries]
  simp [entry, step, hc.1, -map_mul, he]

private lemma all_full (hc : Code ω c) (hω : ∀ a, ω a * conj (ω a) = 1)
    (hd : 3 * Fintype.card X ≤ 2 * Fintype.card I) (a : X) :
    (entry (outputs ω c) (1, a) (1, a)).re = 1 ∧
    (entry (outputs ω c) (3, a) (3, a)).re = 1 ∧
    (entry (outputs ω c) (4, a) (4, a)).re = 1 := by
  let f := fun (t : Fin 5) (b : X) ↦ (entry (outputs ω c) (t, b) (t, b)).re
  have h t b : f t b ≤ 1 := entry_le hc.2 _
  have hs : ∑ b, (f 1 b + f 3 b + f 4 b) = 2 * (Fintype.card I : ℝ) := by
    rw [← trace_entry hc.orthonormal, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    obtain ⟨h1, h3, h4⟩ := diagonal hc hω b
    have h0 : entry c (0, b) (0, b) = 0 := by simp [entry, hc.1]
    simp only [f, Fin.sum_univ_five, h1, h3, h4, h0, Complex.add_re, Complex.zero_re]
    ring
  have hl : ∀ b ∈ Finset.univ, f 1 b + f 3 b + f 4 b ≤ 3 :=
    fun b _ ↦ by linarith [h 1 b, h 3 b, h 4 b]
  have he : ∑ b, (f 1 b + f 3 b + f 4 b) = ∑ _ : X, (3 : ℝ) := by
    refine le_antisymm (Finset.sum_le_sum hl) ?_
    rw [hs]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm _ (3 : ℝ)]
    exact_mod_cast hd
  have ht := (Finset.sum_eq_sum_iff_of_le hl).mp he a (Finset.mem_univ _)
  change f 1 a = 1 ∧ f 3 a = 1 ∧ f 4 a = 1
  constructor
  · linarith [h 3 a, h 4 a, h 1 a]
  constructor <;> linarith [h 1 a, h 3 a, h 4 a]

private lemma sum_phase {z : ℂ} (x y : I → ℂ) :
    ∑ i, z * x i * conj (y i) = z * ∑ i, x i * conj (y i) := by
  simp [mul_assoc, Finset.mul_sum]

private lemma sum_phase_right {z : ℂ} (x y : I → ℂ) :
    ∑ i, x i * conj (z * y i) = conj z * ∑ i, x i * conj (y i) := by
  simp [Finset.mul_sum, mul_left_comm]

private lemma first_row [DecidableEq X] (hc : Code ω c)
    (hω : ∀ a, ω a * conj (ω a) = 1) (hn : ∀ a b, ω a ≠ -ω b)
    (hd : 3 * Fintype.card X ≤ 2 * Fintype.card I) (a b : X) :
    entry c (1, a) (1, b) = (if a = b then 1 else 0) / 2 ∧
    entry c (1, a) (2, b) = 0 ∧ entry c (1, a) (3, b) = 0 ∧ entry c (1, a) (4, b) = 0 := by
  have full1 (x : X) := saturated hc.2 (1, x) (all_full hc hω hd x).1
  have full3 (x : X) := saturated hc.2 (3, x) (all_full hc hω hd x).2.1
  have full4 (x : X) := saturated hc.2 (4, x) (all_full hc hω hd x).2.2
  have force (x y : X) (z : ℂ) (h : z + ω x * conj (ω y) * z = 0) : z = 0 := by
    apply (mul_eq_zero.mp (show (ω x + ω y) * z = 0 by
      linear_combination ω y * h - ω x * z * hω y)).resolve_left
    exact fun he ↦ hn x y (eq_neg_of_add_eq_zero_left he)
  have h14 (x y : X) : entry c (1, x) (4, y) = ω x * entry c (3, x) (1, y) := by
    have h := full1 x (4, y)
    have k := full3 y (0, x)
    rw [entries] at h k
    simp only [entry, Fin.isValue, Function.comp_apply, step, Nat.succ_eq_add_one,
      Nat.reduceAdd, hc.1, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
      zero_mul, Finset.sum_const_zero, add_zero, sum_phase, Prod.mk.injEq, Fin.reduceEq,
      false_and, ↓reduceIte, map_zero, mul_zero, sum_phase_right, zero_add] at h k
    have g : entry c (2, y) (4, x) + entry c (1, y) (3, x) = 0 := by
      unfold entry
      apply (mul_eq_zero.mp (show conj (ω x) * _ = 0 by linear_combination k)).resolve_left
      exact right_ne_zero_of_mul_eq_one (hω x)
    have r := congrArg (starRingEnd ℂ) g
    simp only [map_add, entry_conj, map_zero] at r
    unfold entry at r ⊢
    linear_combination h - ω x * r
  have h13 (x y : X) : entry c (1, x) (3, y) = 0 := by
    apply force x y
    have h := full1 x (3, y)
    rw [entries] at h
    simp [entry, step, hc.1, -map_mul, sum_phase] at h
    have k := congrArg (starRingEnd ℂ) (h14 y x)
    simp only [map_mul, entry_conj] at k
    unfold entry at k ⊢
    linear_combination h - ω x * k
  refine ⟨?_, ?_, h13 a b, by rw [h14, ← entry_conj, h13, map_zero, mul_zero]⟩
  · have h := full1 a (1, b)
    have k := full3 a (3, b)
    have l := full4 a (4, b)
    rw [entries] at h k l
    simp [step, entry, hc.1, -map_mul, sum_phase, sum_phase_right] at h k l
    by_cases hab : a = b
    · subst b
      simp only [ite_true] at h k l ⊢
      unfold entry
      linear_combination h / 2 + k / 2 - l / 2 -
        (∑ i, c i (4, a) * conj (c i (4, a))) * hω a / 2
    · simp only [ite_eq_right hab, zero_div] at h k l ⊢
      apply force a b
      unfold entry
      linear_combination h + ω a * conj (ω b) * (k - l)
  · have h := full1 a (2, b)
    rw [entries] at h
    simpa [entry, step, hc.1] using h

/-- The three-window bound is strict for phases with no antipodal pair.
This applies to arbitrary coherent encoders and to any odd-order phases. -/
theorem Code.bound [Nonempty X] (hc : Code ω c) (hω : ∀ a, ω a * conj (ω a) = 1)
    (hn : ∀ a b, ω a ≠ -ω b) : 2 * Fintype.card I < 3 * Fintype.card X := by
  classical
  by_contra! hd
  obtain ⟨a⟩ := ‹Nonempty X›
  have h := entry_row hc.orthonormal (1, a)
  have hs := first_row hc hω hn hd a
  have hz (b : X) : entry c (1, a) (0, b) = 0 := by simp [entry, hc.1]
  rw [Fintype.sum_prod_type, Finset.sum_comm] at h
  simp only [Fin.sum_univ_five, hz, (hs _).1, (hs _).2.1, (hs _).2.2.1, (hs _).2.2.2] at h
  norm_num [ite_div, apply_ite Complex.normSq, Complex.normSq_div] at h

end TDCSG.Physics.PrimitiveReadout

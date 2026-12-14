/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.SpinGermCotangent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# Paired partial fractions of the marked spin reading

A finite identity compares complete period blocks of paired integer terms with
the residue-by-residue cotangent truncation. The one boundary block is explicit.
The ordinary limit at every natural cutoff yields the parity kernels. The even
kernel also has an unordered sum.
-/

@[expose] public section

open Complex Filter Finset ZMod
open scoped Real Topology

namespace TDCSG.Continuation.CotangentSpectrum

noncomputable section

open SpinGerm ThermalCover

variable {N : ℕ} [NeZero N]

/-- The normalized lower imaginary reading of a primitive character. -/
def signal (χ : DirichletCharacter ℂ N) (u : ℝ) : ℂ :=
  residue χ (-1) * kernel (χ⁻¹ : DirichletCharacter ℂ N) (exp (-2 * π * u / N))

/-- The pair of integer terms at `n` and `-n`. The term at zero vanishes for `N > 1`. -/
def paired (χ : DirichletCharacter ℂ N) (u : ℝ) (n : ℕ) : ℂ :=
  χ n * (1 / ((n : ℂ) - I * u)) + χ (-(n : ZMod N)) * (1 / (-(n : ℂ) - I * u))

/-- The even rational summand, indexed by positive integers starting at one. -/
def evenTerm (χ : DirichletCharacter ℂ N) (u : ℝ) (n : ℕ) : ℂ :=
  χ (↑(n + 1) : ZMod N) / (((n : ℂ) + 1) ^ 2 + (u : ℂ) ^ 2)

/-- The odd rational summand, indexed by positive integers starting at one. -/
def oddTerm (χ : DirichletCharacter ℂ N) (u : ℝ) (n : ℕ) : ℂ :=
  ((n : ℂ) + 1) * evenTerm χ u n

/-- An inverse denominator in residue class `j` at period offset `k`. -/
def offset (u : ℝ) (j : ZMod N) (k : ℤ) : ℂ :=
  1 / ((j.val : ℂ) - I * u + N * (k : ℂ))

private theorem sum_range_residues {A : Type*} [AddCommMonoid A] (f : ℕ → A) :
    ∑ n ∈ range N, f n = ∑ j : ZMod N, f j.val := by
  refine sum_bij (fun n _ ↦ (n : ZMod N)) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
  · intro n hn m hm hnm
    simpa [val_natCast_of_lt (mem_range.mp hn), val_natCast_of_lt (mem_range.mp hm)]
      using congrArg ZMod.val hnm
  · exact fun k _ ↦ ⟨k.val, mem_range.mpr k.val_lt, natCast_zmod_val k⟩
  · intro n hn
    rw [val_natCast_of_lt (mem_range.mp hn)]

private theorem sum_range_blocks {A : Type*} [AddCommMonoid A] (f : ℕ → A) (M : ℕ) :
    ∑ n ∈ range (N * M), f n = ∑ k ∈ range M, ∑ j : ZMod N, f (N * k + j.val) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ,
      sum_range_residues (fun j ↦ f (N * M + j))]

private theorem paired_block (χ : DirichletCharacter ℂ N) (u : ℝ) (hN : 1 < N) (k : ℕ) :
    ∑ j : ZMod N, paired χ u (N * k + j.val) =
      ∑ j : ZMod N, χ j * (offset u j k + offset u j (-(k : ℤ) - 1)) := by
  let : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr hN.ne'
  have hpos (j : ZMod N) :
      χ (↑(N * k + j.val) : ZMod N) * (1 / ((↑(N * k + j.val) : ℂ) - I * u)) =
        χ j * offset u j k := by
    push_cast
    simp only [natCast_self, zero_mul, zero_add, natCast_zmod_val, offset, Int.cast_natCast]
    ring_nf
  have hneg (j : ZMod N) :
      χ (-(↑(N * k + (-j).val) : ZMod N)) *
          (1 / (-(↑(N * k + (-j).val) : ℂ) - I * u)) =
        χ j * offset u j (-(k : ℤ) - 1) := by
    push_cast
    simp only [natCast_self, zero_mul, zero_add, natCast_zmod_val, neg_neg]
    by_cases hj : j = 0
    · simp [hj, MulChar.map_zero]
    let : NeZero j := ⟨hj⟩
    rw [val_neg_of_ne_zero, Nat.cast_sub j.val_lt.le]
    unfold offset
    push_cast
    ring_nf
  simp only [paired, mul_add, sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun j _ ↦ hpos j
  · let f (j : ZMod N) := χ (-(↑(N * k + j.val) : ZMod N)) *
      (1 / (-(↑(N * k + j.val) : ℂ) - I * u))
    change (∑ j, f j) = _
    rw [← Equiv.sum_comp (Equiv.neg (ZMod N)) f]
    exact sum_congr rfl fun j _ ↦ hneg j

omit [NeZero N] in
private theorem sum_offset_balance (u : ℝ) (j : ZMod N) (M : ℕ) :
    (∑ k ∈ range M, (offset u j k + offset u j (-(k : ℤ) - 1))) + offset u j M =
      offset u j 0 + ∑ k ∈ range M,
        (offset u j ((k : ℤ) + 1) + offset u j (-(k : ℤ) - 1)) := by
  have h : (∑ k ∈ range M, offset u j k) + offset u j M =
      (∑ k ∈ range M, offset u j ((k : ℤ) + 1)) + offset u j 0 := by
    rw [← sum_range_succ]
    simpa using (sum_range_succ' (fun k : ℕ ↦ offset u j k) M)
  simp only [sum_add_distrib]
  linear_combination h

/-- At a complete period cutoff, exactly one positive boundary block is missing
from the residue-by-residue symmetric cotangent truncation. -/
theorem finite_blocks (χ : DirichletCharacter ℂ N) (u : ℝ) (hN : 1 < N) (M : ℕ) :
    (∑ n ∈ range (N * M), paired χ u n) + (∑ j, χ j * offset u j M) =
      ∑ j, χ j * (offset u j 0 + ∑ k ∈ range M,
        (offset u j ((k : ℤ) + 1) + offset u j (-(k : ℤ) - 1))) := by
  rw [sum_range_blocks]
  simp_rw [paired_block χ u hN]
  rw [sum_comm, ← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by
    rw [← mul_sum, ← mul_add, sum_offset_balance]

private theorem norm_offset_nat_le (u : ℝ) (j : ZMod N) {k : ℕ} (hk : 0 < k) :
    ‖offset u j k‖ ≤ ((N : ℝ) * k)⁻¹ := by
  rw [offset, one_div, norm_inv]
  apply inv_anti₀ (mul_pos (Nat.cast_pos.mpr (NeZero.pos N)) (Nat.cast_pos.mpr hk))
  have h := abs_re_le_norm ((j.val : ℂ) - I * u + N * (k : ℤ))
  simp only [Int.cast_natCast, add_re, sub_re, natCast_re, mul_re, I_re, ofReal_re, I_im,
    ofReal_im, mul_zero, sub_zero, natCast_im, zero_mul] at h
  rw [abs_of_nonneg (by positivity)] at h
  exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans h

/-- The omitted positive boundary block has norm at most `N / (N * M)`. -/
theorem boundary_bound (χ : DirichletCharacter ℂ N) (u : ℝ) {M : ℕ} (hM : 0 < M) :
    ‖∑ j, χ j * offset u j M‖ ≤ (N : ℝ) * ((N : ℝ) * M)⁻¹ := by
  calc
    _ ≤ ∑ _j : ZMod N, ((N : ℝ) * M)⁻¹ := norm_sum_le_of_le _ fun j _ ↦ by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one j)).trans
        (norm_offset_nat_le u j hM)
    _ = _ := by simp [ZMod.card]

omit [NeZero N] in
private theorem norm_paired_le (χ : DirichletCharacter ℂ N) (u : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖paired χ u n‖ ≤ 2 * (n : ℝ)⁻¹ := by
  have hp : (n : ℝ) ≤ ‖(n : ℂ) - I * u‖ := by
    simpa [abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))] using
      abs_re_le_norm ((n : ℂ) - I * u)
  have hm : (n : ℝ) ≤ ‖-(n : ℂ) - I * u‖ := by
    simpa [abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))] using
      abs_re_le_norm (-(n : ℂ) - I * u)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold paired
  apply (norm_add_le _ _).trans
  simp only [norm_mul, one_div, norm_inv, two_mul]
  apply add_le_add
  · exact (mul_le_of_le_one_left (inv_nonneg.mpr (norm_nonneg _)) (χ.norm_le_one _)).trans
      (inv_anti₀ hn' hp)
  · exact (mul_le_of_le_one_left (inv_nonneg.mpr (norm_nonneg _)) (χ.norm_le_one _)).trans
      (inv_anti₀ hn' hm)

/-- From an arbitrary cutoff remove the incomplete final period. Its norm is bounded
by the number of removed terms times the reciprocal bound at the start of the block. -/
theorem cutoff_bound (χ : DirichletCharacter ℂ N) (u : ℝ) {K : ℕ} (hK : 0 < K / N) :
    ‖(∑ n ∈ range K, paired χ u n) - ∑ n ∈ range (N * (K / N)), paired χ u n‖ ≤
      ((K % N : ℕ) : ℝ) * (2 * ((N : ℝ) * (K / N : ℕ))⁻¹) := by
  have hs := sum_range_add (paired χ u) (N * (K / N)) (K % N)
  rw [Nat.div_add_mod] at hs
  rw [hs, add_sub_cancel_left]
  have hpos : 0 < N * (K / N) := Nat.mul_pos (NeZero.pos N) hK
  have hpos' : (0 : ℝ) < (N : ℝ) * (K / N : ℕ) := by exact_mod_cast hpos
  calc
    _ ≤ ∑ _n ∈ range (K % N), 2 * ((N : ℝ) * (K / N : ℕ))⁻¹ :=
      norm_sum_le_of_le _ fun n _ ↦
        (norm_paired_le χ u (hpos.trans_le (Nat.le_add_right _ _))).trans
          (mul_le_mul_of_nonneg_left
            (inv_anti₀ hpos' (by exact_mod_cast Nat.le_add_right (N * (K / N)) n)) (by norm_num))
    _ = _ := by simp

private theorem offset_eq (u : ℝ) (j : ZMod N) (k : ℤ) :
    offset u j k = (N : ℂ)⁻¹ * (1 / (((j.val : ℂ) - I * u) / N + k)) := by
  have hn : (N : ℂ) ≠ 0 := NeZero.ne _
  rw [offset, one_div, one_div, ← mul_inv]
  congr 1
  field_simp

private theorem tendsto_site (u : ℝ) (hu : 0 < u) (j : ZMod N) :
    Tendsto (fun M : ℕ ↦ offset u j 0 + ∑ k ∈ range M,
      (offset u j ((k : ℤ) + 1) + offset u j (-(k : ℤ) - 1))) atTop
      (𝓝 ((N : ℂ)⁻¹ * (π * cot (π * (((j.val : ℂ) - I * u) / N))))) := by
  let x : ℂ := ((j.val : ℂ) - I * u) / N
  have hx : x ∈ integerComplement := by
    rintro ⟨k, hk⟩
    have hi := congrArg Complex.im hk
    have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have h : -u / (N : ℝ) = 0 := by
      simpa only [x, div_natCast_im, sub_im, natCast_im, mul_im, I_re, I_im,
        ofReal_im, ofReal_re, zero_mul, one_mul, zero_add, zero_sub, intCast_im] using hi.symm
    exact hu.ne' (neg_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hn.ne'))
  have ht := (tendsto_const_nhds (x := 1 / x)).add (tendsto_logDeriv_euler_cot_sub hx)
  rw [add_sub_cancel] at ht
  convert ht.const_mul ((N : ℂ)⁻¹) using 1
  funext M
  simp only [offset_eq, Int.cast_zero, add_zero, mul_add, mul_sum, cotTerm]
  simp [x, sub_eq_add_neg, add_assoc, add_comm]

private theorem tendsto_boundary (χ : DirichletCharacter ℂ N) (u : ℝ) :
    Tendsto (fun M : ℕ ↦ ∑ j, χ j * offset u j M) atTop (𝓝 0) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun M hM ↦ boundary_bound χ u hM⟩) ?_
  have ht := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hN)
  simpa only [Function.comp_apply, mul_zero] using ht.const_mul (N : ℝ)

private theorem tendsto_blocks (χ : DirichletCharacter ℂ N) (hN : 1 < N) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun M : ℕ ↦ ∑ n ∈ range (N * M), paired χ u n) atTop
      (𝓝 ((N : ℂ)⁻¹ * π * ∑ j, χ j * cot (π * (((j.val : ℂ) - I * u) / N)))) := by
  have ht := tendsto_finsetSum (s := (univ : Finset (ZMod N))) fun j _ ↦
    (tendsto_site u hu j).const_mul (χ j)
  have hb := ht.sub (tendsto_boundary χ u)
  simp only [sub_zero] at hb
  convert hb using 1
  · funext M
    rw [← finite_blocks χ u hN, add_sub_cancel_right]
  · simp only [mul_sum]
    congr 1
    exact sum_congr rfl fun j _ ↦ by ring

private theorem tendsto_cutoff_error (χ : DirichletCharacter ℂ N) (u : ℝ) :
    Tendsto (fun K : ℕ ↦
      (∑ n ∈ range K, paired χ u n) - ∑ n ∈ range (N * (K / N)), paired χ u n)
      atTop (𝓝 0) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hd := Nat.tendsto_div_const_atTop (NeZero.ne N)
  refine squeeze_zero_norm' (a := fun K ↦ (N : ℝ) * (2 * ((N : ℝ) * (K / N : ℕ))⁻¹)) ?_ ?_
  · filter_upwards [hd.eventually_ge_atTop 1] with K hK
    exact (cutoff_bound χ u hK).trans
      (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.mod_lt _ (NeZero.pos N)).le) (by positivity))
  · have ht := tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop.comp hd).const_mul_atTop hN)
    simpa only [Function.comp_apply, mul_zero] using (ht.const_mul (2 : ℝ)).const_mul (N : ℝ)

/-- Ordinary symmetric pairing converges along every natural cutoff. -/
theorem paired_limit (χ : DirichletCharacter ℂ N) (hN : 1 < N) (hχ : χ.IsPrimitive)
    {u : ℝ} (hu : 0 < u) :
    Tendsto (fun K : ℕ ↦ -I / (2 * π) * ∑ n ∈ range K, paired χ u n)
      atTop (𝓝 (signal χ u)) := by
  have hd := Nat.tendsto_div_const_atTop (NeZero.ne N)
  have ht := ((tendsto_blocks χ hN hu).comp hd).add (tendsto_cutoff_error χ u)
  simp only [Function.comp_apply, add_sub_cancel, add_zero] at ht
  convert ht.const_mul (-I / (2 * π)) using 1
  rw [signal, kernel_cotangent hN hχ hu]
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcot (j : ZMod N) :
      (π : ℂ) * (j.val + -I * u) / N = π * (((j.val : ℂ) - I * u) / N) := by ring
  simp_rw [hcot]
  field_simp

private theorem shifted_ne_zero (u : ℝ) {n : ℕ} (hn : 0 < n) :
    (n : ℂ) - I * u ≠ 0 ∧ (n : ℂ) + I * u ≠ 0 := by
  constructor <;> intro he <;>
    exact hn.ne' (by simpa using congrArg Complex.re he)

omit [NeZero N] in
/-- The normalized pair reduces to the even rational summand. -/
theorem paired_even (χ : DirichletCharacter ℂ N) (h : χ (-1) = 1)
    (u : ℝ) (n : ℕ) :
    -I / (2 * π) * paired χ u (n + 1) = (u / π : ℂ) * evenTerm χ u n := by
  have hc : χ (-(↑(n + 1) : ZMod N)) = χ (↑(n + 1) : ZMod N) := by
    rw [← neg_one_mul, map_mul, h, one_mul]
  have ⟨hm, hp⟩ := shifted_ne_zero u (Nat.succ_pos n)
  unfold paired evenTerm
  rw [hc]
  push_cast at hm hp ⊢
  have hD :
      ((n : ℂ) + 1) ^ 2 + (u : ℂ) ^ 2 =
        ((n : ℂ) + 1 - I * u) * ((n : ℂ) + 1 + I * u) := by
    linear_combination (u : ℂ) ^ 2 * I_mul_I
  rw [hD]
  have hneg : -((n : ℂ) + 1) - I * u = -((n : ℂ) + 1 + I * u) := by ring
  rw [hneg]
  field_simp
  ring_nf
  rw [show I ^ 2 = -1 by rw [pow_two, I_mul_I]]
  ring

omit [NeZero N] in
/-- The normalized pair reduces to the odd rational summand. -/
theorem paired_odd (χ : DirichletCharacter ℂ N) (h : χ (-1) = -1)
    (u : ℝ) (n : ℕ) :
    -I / (2 * π) * paired χ u (n + 1) = (-I / π) * oddTerm χ u n := by
  have hc : χ (-(↑(n + 1) : ZMod N)) = -(χ (↑(n + 1) : ZMod N)) := by
    rw [← neg_one_mul, map_mul, h, neg_one_mul]
  have ⟨hm, hp⟩ := shifted_ne_zero u (Nat.succ_pos n)
  unfold paired oddTerm evenTerm
  rw [hc]
  push_cast at hm hp ⊢
  have hD :
      ((n : ℂ) + 1) ^ 2 + (u : ℂ) ^ 2 =
        ((n : ℂ) + 1 - I * u) * ((n : ℂ) + 1 + I * u) := by
    linear_combination (u : ℂ) ^ 2 * I_mul_I
  rw [hD]
  have hneg : -((n : ℂ) + 1) - I * u = -((n : ℂ) + 1 + I * u) := by ring
  rw [hneg]
  field_simp
  ring

private theorem paired_succ_limit (χ : DirichletCharacter ℂ N) (hN : 1 < N)
    (hχ : χ.IsPrimitive) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun K : ℕ ↦ ∑ n ∈ range K, (-I / (2 * π)) * paired χ u (n + 1))
      atTop (𝓝 (signal χ u)) := by
  let : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr hN.ne'
  have hz : paired χ u 0 = 0 := by simp [paired, MulChar.map_zero]
  have ht := (tendsto_add_atTop_iff_nat 1).mpr (paired_limit χ hN hχ hu)
  simpa only [sum_range_succ', hz, add_zero, mul_sum] using ht

/-- The lower imaginary reading is the ordinary limit of the even rational kernel. -/
theorem even_limit (χ : DirichletCharacter ℂ N) (hN : 1 < N) (hχ : χ.IsPrimitive)
    (h : χ (-1) = 1) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun K : ℕ ↦ (u / π : ℂ) * ∑ n ∈ range K, evenTerm χ u n)
      atTop (𝓝 (signal χ u)) := by
  simpa only [paired_even χ h u, ← mul_sum] using paired_succ_limit χ hN hχ hu

/-- The lower imaginary reading is the ordinary limit of the odd rational kernel. -/
theorem odd_limit (χ : DirichletCharacter ℂ N) (hN : 1 < N) (hχ : χ.IsPrimitive)
    (h : χ (-1) = -1) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun K : ℕ ↦ (-I / π) * ∑ n ∈ range K, oddTerm χ u n)
      atTop (𝓝 (signal χ u)) := by
  simpa only [paired_odd χ h u, ← mul_sum] using paired_succ_limit χ hN hχ hu

private theorem norm_sq_add_sq (n : ℕ) (u : ℝ) :
    ‖((n : ℂ) + 1) ^ 2 + (u : ℂ) ^ 2‖ = ((n : ℝ) + 1) ^ 2 + u ^ 2 := by
  rw [← ofReal_natCast, ← ofReal_one, ← ofReal_add, ← ofReal_pow, ← ofReal_pow,
    ← ofReal_add, norm_real, Real.norm_of_nonneg (by positivity)]

omit [NeZero N] in
/-- The even rational kernel is absolutely summable. -/
theorem summable_evenTerm (χ : DirichletCharacter ℂ N) (u : ℝ) :
    Summable (evenTerm χ u) := by
  have hs : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by decide)
  apply ((summable_nat_add_iff 1).mpr hs).of_norm_bounded
  intro n
  rw [evenTerm, norm_div, norm_sq_add_sq]
  simp only [div_eq_mul_inv, Nat.cast_add, Nat.cast_one]
  exact (mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)).trans
    (inv_anti₀ (by positivity) (le_add_of_nonneg_right (sq_nonneg u)))

/-- The even kernel's ordinary limit is also its unordered sum. -/
theorem even_hasSum (χ : DirichletCharacter ℂ N) (hN : 1 < N) (hχ : χ.IsPrimitive)
    (h : χ (-1) = 1) {u : ℝ} (hu : 0 < u) :
    HasSum (fun n ↦ (u / π : ℂ) * evenTerm χ u n) (signal χ u) :=
  (Summable.hasSum_iff_tendsto_nat ((summable_evenTerm χ u).mul_left _)).mpr (by
    simpa only [← mul_sum] using even_limit χ hN hχ h hu)

/-- The odd-weight kernel is never an unordered sum. On the subsequence
`n + 1 ≡ 1 mod N` it dominates a positive multiple of the harmonic series. -/
theorem not_summable_oddTerm (χ : DirichletCharacter ℂ N) (u : ℝ) :
    ¬ Summable (oddTerm χ u) := by
  intro h
  have hi : Function.Injective (N * ·) := fun _ _ he ↦
    Nat.eq_of_mul_eq_mul_left (NeZero.pos N) he
  have hs := h.norm.comp_injective hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hd (n : ℕ) :
      ((1 + u ^ 2) * (N : ℝ))⁻¹ * (((n : ℝ) + 1) ^ 1)⁻¹ ≤ ‖oddTerm χ u (N * n)‖ := by
    let x : ℝ := (N : ℝ) * n + 1
    have hx : 1 ≤ x := le_add_of_nonneg_left (by positivity)
    have hx' : 0 < x := zero_lt_one.trans_le hx
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
    have hxN : x ≤ N * ((n : ℝ) + 1) := by dsimp [x]; nlinarith
    have hχ : χ (↑(N * n + 1) : ZMod N) = 1 := by push_cast; simp
    have hden : x ^ 2 + u ^ 2 ≤ (1 + u ^ 2) * x ^ 2 := by
      have hxx : 1 ≤ x ^ 2 := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hxx)]
    rw [oddTerm, evenTerm, norm_mul, norm_div, norm_sq_add_sq, hχ, norm_one, ← ofReal_natCast,
      ← ofReal_one, ← ofReal_add, norm_real, Real.norm_of_nonneg (by positivity)]
    push_cast
    change _ ≤ x * (1 / (x ^ 2 + u ^ 2))
    have h1 : (x * (1 + u ^ 2))⁻¹ ≤ x * (1 / (x ^ 2 + u ^ 2)) := by
      rw [one_div, ← div_eq_mul_inv]
      apply (le_div_iff₀ (by positivity)).mpr
      rw [← div_eq_inv_mul]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
    have h2 : ((1 + u ^ 2) * (N : ℝ))⁻¹ * (((n : ℝ) + 1) ^ 1)⁻¹ ≤
        (x * (1 + u ^ 2))⁻¹ := by
      rw [← mul_inv, pow_one]
      apply inv_anti₀ (by positivity)
      calc
        x * (1 + u ^ 2) ≤ (N * ((n : ℝ) + 1)) * (1 + u ^ 2) :=
          mul_le_mul_of_nonneg_right hxN (by positivity)
        _ = _ := by ring
    exact h2.trans h1
  have hf := hs.of_nonneg_of_le (fun n ↦ by positivity) hd
  have hn : ((1 + u ^ 2) * (N : ℝ))⁻¹ ≠ 0 := by positivity
  have hh := (summable_mul_left_iff hn).mp hf
  have hh' : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 1)⁻¹) :=
    (summable_nat_add_iff 1).mp (by simpa using hh)
  exact (by decide : ¬1 < 1) (Real.summable_nat_pow_inv.mp hh')

/-- The ordered partial sums of a nontrivial character are bounded by one period. -/
theorem norm_character_partial_sum_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (K : ℕ) :
    ‖∑ n ∈ range K, χ (↑(n + 1) : ZMod N)‖ ≤ N := by
  let f (n : ℕ) := χ (↑(n + 1) : ZMod N)
  have hs := sum_range_add f (N * (K / N)) (K % N)
  rw [Nat.div_add_mod, sum_range_blocks] at hs
  have hz (k : ℕ) : ∑ j : ZMod N, f (N * k + j.val) = 0 := by
    simp only [f, Nat.cast_add, Nat.cast_mul, natCast_self, zero_mul, zero_add,
      natCast_zmod_val, Nat.cast_one]
    exact (Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (χ : ZMod N → ℂ)).trans
      (χ.sum_eq_zero_of_ne_one hχ)
  simp only [hz, sum_const_zero, zero_add] at hs
  change ‖∑ n ∈ range K, f n‖ ≤ N
  rw [hs]
  calc
    _ ≤ ∑ _n ∈ range (K % N), (1 : ℝ) :=
      norm_sum_le_of_le _ fun _ _ ↦ χ.norm_le_one _
    _ ≤ N := by
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
      exact Nat.cast_le.mpr (Nat.mod_lt _ (NeZero.pos N)).le

end

end TDCSG.Continuation.CotangentSpectrum

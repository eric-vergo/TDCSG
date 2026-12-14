/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.FlagBudget
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The one-dimension jump for commuting records

In a dimension-d record space, take d logical letters. The record of
letter i has diagonal t at i and c at every other coordinate. The visible
blocks each have dimension d. At the minimum total budget the decoder is
square, so the success rows satisfy a simultaneous coisometry condition.
-/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder

namespace TDCSG.Physics.FlagBudget

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The commuting family with a distinguished diagonal coordinate on each letter. -/
def spikeRecord (c t : ℝ) (i : ι) : Matrix ι ι ℂ :=
  diagonal fun j ↦ ((if j = i then t else c : ℝ) : ℂ)

/-- The positive diagonal square root of the spike record. -/
def spikeRoot (c t : ℝ) (i : ι) : Matrix ι ι ℂ :=
  diagonal fun j ↦ (Real.sqrt (if j = i then t else c) : ℂ)

private def spikeInvRoot (c t : ℝ) (i : ι) : Matrix ι ι ℂ :=
  diagonal fun j ↦ ((Real.sqrt (if j = i then t else c))⁻¹ : ℂ)

/-- A realization with one orthogonal visible block of dimension d per letter. -/
def spikeEncoding (c t : ℝ) : Matrix (ι × ι) (ι × ι) ℂ :=
  blockDiagonal (spikeRoot c t)

/-- Optimal success trace at the minimal total budget for the spike records. -/
def spikeProbability (d : ℕ) (c t : ℝ) : ℝ :=
  d / (((d : ℝ) - 1) / c + 1 / t)

omit [Fintype ι] in
private theorem spikeRoot_hermitian (c t : ℝ) (i : ι) :
    (spikeRoot c t i)ᴴ = spikeRoot c t i := by
  simp [spikeRoot]

omit [Fintype ι] in
private theorem spikeInvRoot_hermitian (c t : ℝ) (i : ι) :
    (spikeInvRoot c t i)ᴴ = spikeInvRoot c t i := by
  simp [spikeInvRoot]

private theorem spikeRoot_mul {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (i : ι) :
    spikeRoot c t i * spikeRoot c t i = spikeRecord c t i := by
  simp only [spikeRoot, spikeRecord, diagonal_mul_diagonal]
  congr 1
  funext j
  exact_mod_cast Real.mul_self_sqrt (by split <;> assumption)

private theorem spikeRoot_inv {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (i : ι) :
    spikeRoot c t i * spikeInvRoot c t i = 1 := by
  simp only [spikeRoot, spikeInvRoot, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext j
  apply mul_inv_cancel₀
  exact_mod_cast (Real.sqrt_pos.2 (by split <;> assumption : 0 < if j = i then t else c)).ne'

private theorem spikeInvRoot_inv {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (i : ι) :
    spikeInvRoot c t i * spikeRoot c t i = 1 :=
  mul_eq_one_comm.mp (spikeRoot_inv hc ht i)

omit [Fintype ι] in
private theorem inverse_real_sqrt {x : ℝ} (hx : 0 < x) :
    ((↑(Real.sqrt x) : ℂ)⁻¹) * (↑(Real.sqrt x) : ℂ)⁻¹ = (↑x : ℂ)⁻¹ := by
  exact_mod_cast (show (√x)⁻¹ * (√x)⁻¹ = x⁻¹ by
    rw [← mul_inv, Real.mul_self_sqrt hx.le])

/-- The coefficient Gram blocks of the explicit visible spike encoding. -/
theorem gram_spikeEncoding {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    gram (spikeEncoding c t : Matrix (ι × ι) (ι × ι) ℂ) =
      blockDiagonal (spikeRecord c t) := by
  rw [gram, spikeEncoding, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  exact congrArg blockDiagonal (funext fun i ↦ by
    rw [spikeRoot_hermitian, spikeRoot_mul hc ht])


/-- The record is normalized when the distinguished weight and the
remaining weights sum to one. -/
theorem trace_spikeRecord (c t : ℝ) (i : ι) :
    (spikeRecord c t i).trace = ↑(((Fintype.card ι : ℝ) - 1) * c + t) := by
  rw [spikeRecord, trace_diagonal]
  have he (j : ι) : ((↑(if j = i then t else c) : ℂ)) =
      (c : ℂ) + (if j = i then (↑(t - c) : ℂ) else 0) := by
    by_cases h : j = i <;> simp [h]
  simp only [he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  push_cast
  ring

private theorem success_rows {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    {s f : ℕ} (hb : s + f = Fintype.card ι)
    {S : Matrix ι ι ℂ} (h : Achievable (spikeEncoding c t) S s f) :
    ∃ C : Matrix (Fin s) ι ℂ, gram C = S ∧
      ∀ i : ι, (C * spikeInvRoot c t i) * (C * spikeInvRoot c t i)ᴴ = 1 := by
  obtain ⟨U, C, hU, hC, hS⟩ := h
  let D : Matrix (ι × ι) (ι × ι) ℂ := blockDiagonal (spikeInvRoot c t)
  have hVD : spikeEncoding c t * D = 1 := by
    dsimp only [spikeEncoding, D]
    rw [← blockDiagonal_mul]
    exact (congrArg blockDiagonal (funext (spikeRoot_inv hc ht))).trans blockDiagonal_one
  have hdim : Fintype.card ((Fin s × ι) ⊕ (Fin f × ι)) = Fintype.card (ι × ι) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← Nat.add_mul, hb]
  have hUU : U * Uᴴ = 1 := (mul_eq_one_comm_of_equiv (Fintype.card_eq.mp hdim).some).mpr hU
  have htop : toRows₁ U = blockDiagonal (fun i ↦ C * spikeInvRoot c t i) := by
    have he : U = (U * spikeEncoding c t) * D := by
      rw [Matrix.mul_assoc, hVD, Matrix.mul_one]
    calc
      toRows₁ U = toRows₁ (U * spikeEncoding c t) * D := by
        conv_lhs => rw [he, ← fromRows_toRows (U * spikeEncoding c t), fromRows_mul]
        rfl
      _ = _ := by rw [hS]; exact (blockDiagonal_mul ..).symm
  have hproj : toRows₁ U * (toRows₁ U)ᴴ = 1 := by
    apply Matrix.ext
    intro a b
    simpa [Matrix.mul_apply, conjTranspose_apply, toRows₁, Matrix.one_apply] using
      congrFun (congrFun hUU (Sum.inl a)) (Sum.inl b)
  rw [htop, blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← blockDiagonal_one] at hproj
  exact ⟨C, hC, congrFun (blockDiagonal_injective hproj)⟩

private theorem success_row_entry {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    {s : ℕ} (C : Matrix (Fin s) ι ℂ) (a b : Fin s) (i : ι) :
    ((C * spikeInvRoot c t i) * (C * spikeInvRoot c t i)ᴴ) a b =
      (↑c⁻¹ : ℂ) * (C * Cᴴ) a b +
        ((↑t⁻¹ : ℂ) - (↑c⁻¹ : ℂ)) * (C a i * star (C b i)) := by
  rw [conjTranspose_mul, spikeInvRoot_hermitian, Matrix.mul_assoc C,
    ← Matrix.mul_assoc (spikeInvRoot c t i), ← Matrix.mul_assoc C]
  simp only [spikeInvRoot, diagonal_mul_diagonal]
  have hdiag :
      (fun j ↦ ((↑(Real.sqrt (if j = i then t else c)) : ℂ)⁻¹) *
        (↑(Real.sqrt (if j = i then t else c)) : ℂ)⁻¹) =
      fun j ↦ (↑c⁻¹ : ℂ) + (if j = i then (↑t⁻¹ : ℂ) - (↑c⁻¹ : ℂ) else 0) := by
    funext j
    by_cases hj : j = i
    · simp only [hj, ite_true, inverse_real_sqrt ht, Complex.ofReal_inv]; ring
    · simp only [hj, ite_false, inverse_real_sqrt hc, Complex.ofReal_inv, add_zero]
  rw [hdiag]
  rw [Matrix.mul_apply]
  conv_rhs => rw [Matrix.mul_apply]
  simp only [mul_diagonal, conjTranspose_apply]
  calc
    _ = ∑ j : ι, ((↑c⁻¹ : ℂ) * (C a j * star (C b j)) +
        if j = i then ((↑t⁻¹ : ℂ) - (↑c⁻¹ : ℂ)) * (C a j * star (C b j)) else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]; simp

omit [DecidableEq ι] in
private theorem success_coefficient_pos [Nonempty ι] {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    0 < ((Fintype.card ι : ℝ) - 1) / c + 1 / t := by
  have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  exact add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.mpr hd) hc.le) (one_div_pos.mpr ht)

/-- At the smallest budget, positive exact success consumes exactly one success
dimension and has a fixed trace. The other possibility has success trace zero. -/
theorem spike_minimal_trace_or_nonzero_entries [Nonempty ι] {c t : ℝ} (hc : 0 < c) (hct : c < t)
    {S : Matrix ι ι ℂ} (h : AtBudget (spikeEncoding c t) S (Fintype.card ι)) :
    S.trace.re = 0 ∨
      S.trace.re = spikeProbability (Fintype.card ι) c t ∧ ∀ i j, S i j ≠ 0 := by
  have ht := hc.trans hct
  obtain ⟨s, f, hb, hS⟩ := h
  obtain ⟨C, rfl, hC⟩ := success_rows hc ht hb hS
  let q : ℝ := ((Fintype.card ι : ℝ) - 1) / c + 1 / t
  have hq : 0 < q := success_coefficient_pos (ι := ι) hc ht
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hcoef : (↑t⁻¹ : ℂ) - (↑c⁻¹ : ℂ) ≠ 0 := by
    have hh : (t⁻¹ : ℝ) ≠ c⁻¹ := (inv_lt_inv₀ ht hc).2 (by exact hct) |>.ne
    exact sub_ne_zero.mpr (by exact_mod_cast hh)
  have hflat (a b : Fin s) (i : ι) :
      C a i * star (C b i) = (↑q⁻¹ : ℂ) * (1 : Matrix (Fin s) (Fin s) ℂ) a b := by
    have he (j : ι) := congrFun (congrFun (hC j) a) b
    simp_rw [success_row_entry hc ht] at he
    have hconst (j : ι) : C a j * star (C b j) = C a i * star (C b i) := by
      apply mul_left_cancel₀ hcoef
      exact add_left_cancel ((he j).trans (he i).symm)
    have hsum : (C * Cᴴ) a b = (Fintype.card ι : ℂ) * (C a i * star (C b i)) := by
      simp only [Matrix.mul_apply, conjTranspose_apply, hconst, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
    have hi := he i
    rw [hsum] at hi
    have hscalar : ((↑c⁻¹ : ℂ) * Fintype.card ι + ((↑t⁻¹ : ℂ) - (↑c⁻¹ : ℂ))) =
        (q : ℂ) := by push_cast [q, div_eq_mul_inv]; ring
    apply mul_left_cancel₀ (show (q : ℂ) ≠ 0 by exact_mod_cast hq.ne')
    calc
      _ = (1 : Matrix (Fin s) (Fin s) ℂ) a b := by rw [← hi, ← hscalar]; ring
      _ = _ := by rw [← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀
        (by exact_mod_cast hq.ne' : (q : ℂ) ≠ 0), one_mul]
  have hone : s ≤ 1 := by
    by_contra! hh
    let a : Fin s := ⟨0, by omega⟩
    let b : Fin s := ⟨1, by omega⟩
    have hab : a ≠ b := fun he ↦ by have := congrArg Fin.val he; simp [a, b] at this
    let i : ι := Classical.arbitrary ι
    have hn (j : Fin s) : C j i ≠ 0 := by
      intro hz
      have he := hflat j j i
      exact hq' (by simpa [hz] using he.symm)
    have he := hflat a b i
    simp [hab, hn] at he
  have htrace : (gram C).trace.re = s * spikeProbability (Fintype.card ι) c t := by
    rw [gram, trace_mul_comm]
    have he (a : Fin s) : (C * Cᴴ) a a = (Fintype.card ι : ℂ) * ↑q⁻¹ := by
      simp only [Matrix.mul_apply, conjTranspose_apply, hflat, Matrix.one_apply,
        ite_true, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [trace]
    simp only [diag_apply, he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Complex.ofReal_natCast s, ← Complex.ofReal_natCast (Fintype.card ι),
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp only [spikeProbability, q, div_eq_mul_inv]
  rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
  · left
    simpa only [Nat.cast_zero, zero_mul] using htrace
  · refine Or.inr ⟨by simpa only [Nat.cast_one, one_mul] using htrace, fun i j ↦ ?_⟩
    have hne (k : ι) : C 0 k ≠ 0 := by
      intro hz
      have he := hflat 0 0 k
      exact hq' (by simpa [hz] using he.symm)
    simp [gram, Matrix.mul_apply, conjTranspose_apply, hne]

/-- The only success traces at the minimum total budget are zero and the
positive optimum. -/
theorem spike_minimal_trace [Nonempty ι] {c t : ℝ} (hc : 0 < c) (hct : c < t)
    {S : Matrix ι ι ℂ} (h : AtBudget (spikeEncoding c t) S (Fintype.card ι)) :
    S.trace.re = 0 ∨ S.trace.re = spikeProbability (Fintype.card ι) c t :=
  (spike_minimal_trace_or_nonzero_entries hc hct h).imp_right And.left

/-- A diagonal success marginal cannot have positive trace at minimal
memory, even though the record states commute. -/
theorem spike_minimal_diagonal_trace [Nontrivial ι] {c t : ℝ} (hc : 0 < c) (hct : c < t)
    (w : ι → ℂ) (h : AtBudget (spikeEncoding c t) (diagonal w) (Fintype.card ι)) :
    (diagonal w).trace.re = 0 := by
  rcases spike_minimal_trace_or_nonzero_entries hc hct h with h0 | ⟨_, hn⟩
  · exact h0
  · obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    exact (hn i j (diagonal_apply_ne' w hij.symm)).elim

private theorem residual_from_coisometry {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (C : Matrix (Fin 1) ι ℂ) (i : ι)
    (hC : (C * spikeInvRoot c t i) * (C * spikeInvRoot c t i)ᴴ = 1) :
    (spikeRecord c t i - gram C).PosSemidef ∧
      (spikeRecord c t i - gram C).rank ≤ Fintype.card ι - 1 := by
  let X := C * spikeInvRoot c t i
  let Q := spikeRoot c t i
  let G := gram X
  let F := (1 - G) * Q
  have hX : X * Xᴴ = 1 := hC
  have hG : IsIdempotentElem G := by
    change Xᴴ * X * (Xᴴ * X) = Xᴴ * X
    calc
      _ = Xᴴ * (X * Xᴴ) * X := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hX, Matrix.mul_one]
  have hGa : Gᴴ = G := (isHermitian_conjTranspose_mul_self X).eq
  have hQ : Qᴴ = Q := spikeRoot_hermitian c t i
  have hXQ : X * Q = C := by
    change (C * spikeInvRoot c t i) * spikeRoot c t i = C
    rw [Matrix.mul_assoc, spikeInvRoot_inv hc ht, Matrix.mul_one]
  have hF : gram F = spikeRecord c t i - gram C := by
    have hsub : (1 - G) * (1 - G) = 1 - G := hG.one_sub.eq
    calc
      gram F = Q * ((1 - G) * (1 - G)) * Q := by
        dsimp only [F, gram]
        rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hGa, hQ]
        simp only [Matrix.mul_assoc]
      _ = Q * (1 - G) * Q := by rw [hsub]
      _ = Q * Q - gram (X * Q) := by
        rw [mul_sub, Matrix.mul_one, sub_mul]
        congr 1
        simp only [gram, conjTranspose_mul, hQ, G, Matrix.mul_assoc]
      _ = spikeRecord c t i - gram C := by
        rw [hXQ]
        exact congrArg (fun Z ↦ Z - gram C) (spikeRoot_mul hc.le ht.le i)
  have hr : G.rank = 1 := by
    change (Xᴴ * X).rank = 1
    rw [rank_conjTranspose_mul_self, ← rank_self_mul_conjTranspose X, hX, rank_one,
      Fintype.card_fin]
  have hd := rank_add_rank_le_card_of_mul_eq_zero hG.one_sub_mul_self
  exact (exists_gram_iff _).mp ⟨F, hF⟩ |>.1 |> fun hp ↦ ⟨hp, by
    rw [← hF, rank_conjTranspose_mul_self]
    exact (rank_mul_le_left ..).trans (by omega)⟩

private theorem exists_spike_minimal [Nonempty ι] {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    ∃ S : Matrix ι ι ℂ, AtBudget (spikeEncoding c t) S (Fintype.card ι) ∧
      S.trace.re = spikeProbability (Fintype.card ι) c t := by
  let q : ℝ := ((Fintype.card ι : ℝ) - 1) / c + 1 / t
  let C : Matrix (Fin 1) ι ℂ := Matrix.of fun _ _ ↦ (Real.sqrt q⁻¹ : ℂ)
  have hq : 0 < q := success_coefficient_pos (ι := ι) hc ht
  have hentry (a b : Fin 1) (j : ι) : C a j * star (C b j) = (↑q⁻¹ : ℂ) := by
    change (↑(Real.sqrt q⁻¹) : ℂ) * star (↑(Real.sqrt q⁻¹) : ℂ) = ↑q⁻¹
    rw [Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast Real.mul_self_sqrt (inv_nonneg.mpr hq.le)
  have hprod (a b : Fin 1) : (C * Cᴴ) a b = (Fintype.card ι : ℂ) * ↑q⁻¹ := by
    simp only [Matrix.mul_apply, conjTranspose_apply, hentry, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have hsingle (i : ι) :
      (C * spikeInvRoot c t i) * (C * spikeInvRoot c t i)ᴴ = 1 := by
    apply Matrix.ext
    intro a b
    rw [success_row_entry hc ht, hprod, hentry, Subsingleton.elim b a, one_apply_eq]
    have hscalar : ((↑c⁻¹ : ℂ) * Fintype.card ι + ((↑t⁻¹ : ℂ) - (↑c⁻¹ : ℂ))) =
        (q : ℂ) := by push_cast [q, div_eq_mul_inv]; ring
    rw [← mul_assoc, ← add_mul, hscalar, Complex.ofReal_inv, mul_inv_cancel₀
      (by exact_mod_cast hq.ne' : (q : ℂ) ≠ 0)]
  have hR (i : ι) := residual_from_coisometry hc ht C i (hsingle i)
  have hcard : 1 + (Fintype.card ι - 1) = Fintype.card ι := by
    have := Fintype.card_pos (α := ι)
    omega
  have hV := gram_spikeEncoding (ι := ι) hc.le ht.le
  have h : Achievable (spikeEncoding c t) (gram C) 1 (Fintype.card ι - 1) := by
    apply (achievable_iff _ _ hV _ _ _).mpr
    refine ⟨posSemidef_conjTranspose_mul_self C, fun i ↦ (hR i).1,
      by simpa using (rank_conjTranspose_mul_self C).trans_le C.rank_le_card_height,
      ?_, by simp [hcard]⟩
    calc
      ∑ i, (spikeRecord c t i - gram C).rank ≤ ∑ _i : ι, (Fintype.card ι - 1) :=
        Finset.sum_le_sum (f := fun i ↦ (spikeRecord c t i - gram C).rank)
          fun i _ ↦ (hR i).2
      _ = _ := by simp
  refine ⟨gram C, ⟨1, _, hcard, h⟩, ?_⟩
  rw [gram, trace_mul_comm, trace]
  simp only [diag_apply, hprod, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_nsmul]
  rw [← Complex.ofReal_natCast (Fintype.card ι), ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [spikeProbability, q, div_eq_mul_inv]

/-- Exact optimal success trace at the smallest total memory dimension. -/
theorem spike_minimal_optimal [Nonempty ι] {c t : ℝ} (hc : 0 < c) (hct : c < t) :
    IsGreatest {p : ℝ | ∃ S : Matrix ι ι ℂ,
      AtBudget (spikeEncoding c t) S (Fintype.card ι) ∧ S.trace.re = p}
      (spikeProbability (Fintype.card ι) c t) := by
  have ht := hc.trans hct
  refine ⟨exists_spike_minimal hc ht, ?_⟩
  rintro p ⟨S, hS, rfl⟩
  rcases spike_minimal_trace hc hct hS with h | h
  · rw [h]
    exact div_nonneg (by positivity) (success_coefficient_pos (ι := ι) hc ht).le
  · exact h.le

private theorem spike_diagonal_residual {c t : ℝ} (hct : c ≤ t) (i : ι) :
    (spikeRecord c t i - diagonal (fun _ : ι ↦ (c : ℂ))).PosSemidef ∧
      (spikeRecord c t i - diagonal (fun _ : ι ↦ (c : ℂ))).rank ≤ 1 := by
  have he : spikeRecord c t i - diagonal (fun _ : ι ↦ (c : ℂ)) =
      diagonal (fun j : ι ↦ if j = i then (↑(t - c) : ℂ) else 0) := by
    apply Matrix.ext
    intro a b
    by_cases hab : a = b
    · subst b
      by_cases h : a = i <;> simp [spikeRecord, h]
    · simp [spikeRecord, hab]
  rw [he]
  refine ⟨PosSemidef.diagonal (fun j ↦ by split <;> simp [hct]), ?_⟩
  have hsupport : Function.support
      (diagonal (fun j : ι ↦ if j = i then (↑(t - c) : ℂ) else 0)).row ⊆
      (↑({i} : Finset ι) : Set ι) := by
    intro j hj
    by_contra hn
    apply hj
    funext k
    have hne : j ≠ i := by simpa using hn
    simp [row, diagonal_apply, hne]
  exact (rank_le_card_of_support_subset _ _ hsupport).trans_eq (Finset.card_singleton i)

/-- One extra ancilla dimension attains the unrestricted optimum, with the
common diagonal success marginal cI. -/
theorem spike_extra_optimal [Nontrivial ι] {c t : ℝ} (hc : 0 < c) (hct : c < t) :
    IsGreatest {p : ℝ | ∃ S : Matrix ι ι ℂ,
      AtBudget (spikeEncoding c t) S (Fintype.card ι + 1) ∧ S.trace.re = p}
      (Fintype.card ι * c) := by
  have ht := hc.trans hct
  have hV := gram_spikeEncoding (ι := ι) hc.le ht.le
  let S : Matrix ι ι ℂ := diagonal (fun _ ↦ (c : ℂ))
  have hs : S.PosSemidef := PosSemidef.diagonal (fun _ ↦ by simpa using hc.le)
  have hSR (i : ι) := spike_diagonal_residual hct.le i
  refine ⟨⟨S, ⟨Fintype.card ι, 1, rfl, ?_⟩, ?_⟩, ?_⟩
  · refine (achievable_iff _ _ hV _ _ _).mpr
      ⟨hs, fun i ↦ (hSR i).1, S.rank_le_card_height, ?_, ?_⟩
    · calc
        ∑ i, (spikeRecord c t i - S).rank ≤ ∑ _i : ι, 1 :=
          Finset.sum_le_sum (f := fun i ↦ (spikeRecord c t i - S).rank)
            fun i _ ↦ (hSR i).2
        _ = _ := by simp
    · rw [Fintype.card_prod]
      exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  · simp [S, trace_diagonal, nsmul_eq_mul]
  · rintro p ⟨T, hT, rfl⟩
    have hR := ((atBudget_iff _ _ hV _ _).mp hT).2.1
    have hle (i : ι) : (T i i).re ≤ c := by
      obtain ⟨j, hj⟩ := exists_ne i
      have hp := (Complex.le_def.mp ((hR j).diag_nonneg (i := i))).1
      simpa [spikeRecord, hj.symm, sub_nonneg] using hp
    calc
      T.trace.re = ∑ i, (T i i).re := by simp [trace]
      _ ≤ ∑ _i : ι, c := Finset.sum_le_sum fun i _ ↦ hle i
      _ = _ := by simp

omit [DecidableEq ι] in
/-- With at least two letters, the best success trace strictly increases
from the minimal total dimension to the next dimension. -/
theorem spike_probability_lt [Nontrivial ι] {c t : ℝ} (hc : 0 < c) (hct : c < t) :
    spikeProbability (Fintype.card ι) c t < Fintype.card ι * c := by
  have ht := hc.trans hct
  have hd : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.one_lt_card (α := ι)
  have hh : 1 / c < ((Fintype.card ι : ℝ) - 1) / c + 1 / t :=
    (div_le_div_of_nonneg_right (by linarith) hc.le).trans_lt
      (lt_add_of_pos_right _ (one_div_pos.mpr ht))
  unfold spikeProbability
  rw [div_eq_mul_one_div]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  simpa only [one_div_one_div] using (one_div_lt_one_div_of_lt (one_div_pos.mpr hc) hh)

end TDCSG.Physics.FlagBudget

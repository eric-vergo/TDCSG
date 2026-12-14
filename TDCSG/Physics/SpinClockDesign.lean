/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.SpinGermBasic

/-!
# An odd difference ruler and the Fourier law it realizes
-/

@[expose] public section

open ZMod Finset Complex TDCSG.Continuation
open scoped Real ComplexConjugate

namespace TDCSG.Physics.SpinClock

noncomputable section

variable {N M d : ℕ} [NeZero N] {V : Type*}

/-- Integer marks realizing every required positive odd gap, with no idle vertices. -/
structure Design (M : ℕ) (V : Type*) where
  src : Fin M → V
  dst : Fin M → V
  freq : V → ℕ
  gap : ∀ i, freq (dst i) = freq (src i) + (2 * i.val + 1)
  active : ∀ v, ∃ i, src i = v ∨ dst i = v

/-- The truncated rectangle, read in order of increasing gap. -/
def rectangle {x y : ℕ} (hx : 0 < x) (h : M ≤ x * y)
    (hxM : x ≤ M) (hyM : x * (y - 1) < M) : Design M (Fin x ⊕ Fin y) where
  src i := .inl ⟨i.val % x, Nat.mod_lt _ hx⟩
  dst i := .inr ⟨i.val / x, (Nat.div_lt_iff_lt_mul hx).mpr
    (i.isLt.trans_le (by rwa [mul_comm]))⟩
  freq := Sum.elim (fun i ↦ 2 * (x - 1 - i.val)) (fun l ↦ 2 * (x * (l.val + 1)) - 1)
  gap i := by
    simp only [Sum.elim_inr, Sum.elim_inl, mul_add, mul_one]
    have := Nat.mod_add_div i.val x
    have := Nat.mod_lt i.val hx
    omega
  active v := by
    rcases v with i | l
    · refine ⟨⟨i.val, i.isLt.trans_le hxM⟩, Or.inl ?_⟩
      simp [Nat.mod_eq_of_lt i.isLt]
    · have hl : x * l.val < M :=
        (Nat.mul_le_mul_left x (show l.val ≤ y - 1 by omega)).trans_lt hyM
      refine ⟨⟨x * l.val, hl⟩, Or.inr ?_⟩
      simp [Nat.mul_div_cancel_left _ hx]

theorem balanced (hM : 0 < M) (h : 4 * M ≤ d ^ 2) (hmin : (d - 1) ^ 2 < 4 * M) :
    ∃ x y, x + y = d ∧ 0 < x ∧ M ≤ x * y ∧ x ≤ M ∧ x * (y - 1) < M := by
  have hd : 2 ≤ d := by
    by_contra! hd
    interval_cases d <;> norm_num at h <;> omega
  let x := d / 2
  let y := d - x
  have he : x + y = d := by unfold y x; omega
  have hx : 0 < x := by unfold x; omega
  have hy : x ≤ y := by unfold y x; omega
  have hxy : y ≤ x + 1 := by unfold y x; omega
  have hp : M ≤ x * y := by
    rw [← he] at h
    rcases (show y = x ∨ y = x + 1 by omega) with h₁ | h₁ <;> rw [h₁] at h ⊢ <;> nlinarith
  have hq : x * (y - 1) < M := by
    have ht : d - 1 = x + (y - 1) := by omega
    rw [ht] at hmin
    zify at hmin ⊢
    nlinarith [sq_nonneg ((x : ℤ) - ((y - 1 : ℕ) : ℤ))]
  refine ⟨x, y, he, hx, hp, ?_, hq⟩
  by_cases h₁ : 2 ≤ y
  · exact (le_trans (by simp : x ≤ x * 1) (Nat.mul_le_mul_left x (by omega : 1 ≤ y - 1))).trans
      hq.le
  omega

/-- `M-i` indexes the positive mode of frequency `2i+1` in units of π/N. -/
def index (N : ℕ) (i : Fin M) : ZMod N := ↑(M - i.val)

omit [NeZero N] in
theorem index_val (h : N = 2 * M + 1) (i : Fin M) :
    (index N i).val = M - i.val := val_natCast_of_lt (by omega)

omit [NeZero N] in
theorem index_ne (h : N = 2 * M + 1) (i : Fin M) : index N i ≠ 0 := by
  intro he
  have := index_val h i
  rw [he, val_zero] at this
  omega

private theorem split_sum (h : N = 2 * M + 1) (f : ZMod N → ℂ) :
    ∑ k, f k = f 0 + ∑ i : Fin M, (f (index N i) + f (-index N i)) := by
  let g : Fin M ⊕ Fin M → ZMod N := Sum.elim (index N) (fun i ↦ -index N i)
  have hn (i : Fin M) : (-index N i).val = N - (M - i.val) := by
    let : NeZero (index N i) := ⟨index_ne h i⟩
    rw [val_neg_of_ne_zero, index_val h]
  have hg : Function.Injective g := by
    rintro (i | i) (k | k) he <;> apply_fun ZMod.val at he <;>
      simp only [g, Sum.elim_inl, Sum.elim_inr, hn, index_val h] at he <;>
      first | solve | omega | congr 1; exact Fin.ext (by omega)
  have he : univ.image g = univ.erase 0 := by
    apply eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨i, _, rfl⟩ := mem_image.mp hk
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      rcases i with i | i <;> simp [g, index_ne h]
    · rw [card_image_of_injective _ hg, card_univ, card_erase_of_mem (mem_univ _),
        card_univ, ZMod.card, Fintype.card_sum, Fintype.card_fin]
      omega
  rw [← add_sum_erase _ _ (mem_univ 0), ← he, sum_image hg.injOn, Fintype.sum_sum_type,
    sum_add_distrib]
  rfl

/-- Amplitude of a basis state at frequency `a` for real time `t`. -/
def wave (N a : ℕ) (t : ℝ) := exp (π * I * t * a / N)

theorem norm_wave (N a : ℕ) (t : ℝ) : ‖wave N a t‖ = 1 := by
  simp [wave, norm_exp]

/-- Fixed detector phase on an oriented edge. -/
def label (j : ZMod N) (i : Fin M) := stdAddChar (-(index N i * j))

theorem label_sum (h : N = 2 * M + 1) (i : Fin M) : ∑ j : ZMod N, label j i = 0 := by
  simp only [label, ← neg_mul]
  exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N (neg_ne_zero.mpr (index_ne h i)))

/-- Contribution of one oriented gap before adding its conjugate. -/
def harmonic (j : ZMod N) (t : ℝ) (i : Fin M) := label j i * wave N (2 * i.val + 1) t

theorem synthesis (h : N = 2 * M + 1) (ε t : ℝ) (j : ZMod N) :
    SpinGerm.site ε t j =
      (1 + ε * ∑ i : Fin M, (harmonic j t i + conj (harmonic j t i))) / N := by
  rw [SpinGerm.site, dft_apply, split_sum h]
  congr 1
  rw [mul_sum]
  congr 1
  · simp [SpinGerm.mode]
  apply sum_congr rfl
  intro i _
  have hn : (N : ℂ) ≠ 0 := NeZero.ne _
  have hw : SpinGerm.mode ε t (index N i) = ε * wave N (2 * i.val + 1) t := by
    rw [SpinGerm.mode, ite_eq_right (index_ne h i), index_val h, Nat.cast_sub i.isLt.le, wave]
    have he : (N : ℂ) = 2 * M + 1 := by exact_mod_cast h
    congr 2
    push_cast
    field_simp
    rw [he]
    ring
  have hc : stdAddChar (-(-index N i * j)) = conj (label j i) := by
    rw [label, ← Complex.inv_eq_conj (ThermalCover.norm_phase _), ← AddChar.map_neg_eq_inv,
      neg_mul]
  rw [smul_eq_mul, smul_eq_mul, SpinGerm.mode_neg, hw, hc]
  simp only [harmonic, label, map_mul, conj_ofReal]
  ring

end

end TDCSG.Physics.SpinClock

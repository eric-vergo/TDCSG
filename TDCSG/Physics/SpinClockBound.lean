/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.SpinGermBasic

/-!
# Finite samples force the odd spin clock dimension

A fixed unitary tick with eigenphases `μ` gives a linear combination of powers
of ratios `μ w / μ v`. Even allowing arbitrary complex coefficients, the signed
law at one site forces every nonconstant mode. The Nth powers at the ends of
each required ordered pair are antipodal, giving the sharp parity bound.
-/

@[expose] public section

open ZMod Finset Complex TDCSG.Continuation

namespace TDCSG.Physics.SpinClock

noncomputable section

variable {N : ℕ} [NeZero N] {V : Type*} [Fintype V]

/-- Apply a finite product of first-order shift differences to two equal records. -/
private theorem annihilate {A B : Type*} [Fintype A] [Fintype B]
    (a : A → ℂ) (b : B → ℂ) (s : Finset ℂ) (c : A → ℂ) (d : B → ℂ)
    (h : ∀ n : ℕ, n ≤ #s → ∑ i, c i * a i ^ n = ∑ j, d j * b j ^ n) :
    ∑ i, c i * ∏ x ∈ s, (a i - x) = ∑ j, d j * ∏ x ∈ s, (b j - x) := by
  classical
  induction s using Finset.induction_on generalizing c d with
  | empty => simpa using h 0 (Nat.zero_le _)
  | @insert x s hx ih =>
    simp only [prod_insert hx, ← mul_assoc]
    apply ih (fun i ↦ c i * (a i - x)) (fun j ↦ d j * (b j - x))
    intro n hn
    rw [card_insert_of_notMem hx] at h
    have e := congrArg₂ (· - x * ·) (h (n + 1) (by omega)) (h n (by omega))
    simp only [mul_sum, ← sum_sub_distrib, pow_succ] at e
    convert e using 1 <;> apply sum_congr rfl <;> intros <;> ring

/-- A distinct frequency with nonzero coefficient must occur on the other side. -/
theorem detect {A B : Type*} [Fintype A] [Fintype B]
    (a : A → ℂ) (b : B → ℂ) (c : A → ℂ) (d : B → ℂ)
    (ha : Function.Injective a) (i : A) (hc : c i ≠ 0)
    (h : ∀ n : ℕ, n < Fintype.card A + Fintype.card B →
      ∑ j, c j * a j ^ n = ∑ j, d j * b j ^ n) : ∃ j, b j = a i := by
  classical
  by_contra! hmiss
  let s := (univ.erase i).image a ∪ univ.image b
  have hs : #s < Fintype.card A + Fintype.card B := by
    have h' := (card_union_le _ _).trans (Nat.add_le_add
      (card_image_le (f := a) (s := univ.erase i)) (card_image_le (f := b) (s := univ)))
    rw [card_univ] at h'
    exact h'.trans_lt (Nat.add_lt_add_right
      ((card_erase_lt_of_mem (mem_univ i)).trans_eq (card_univ)) _)
  have he := annihilate a b s c d (fun n hn ↦ h n (hn.trans_lt hs))
  have hz (y : ℂ) (hy : y ∈ s) : ∏ x ∈ s, (y - x) = 0 :=
    prod_eq_zero hy (sub_self _)
  rw [sum_eq_single i, sum_eq_zero] at he
  · refine (mul_ne_zero hc (prod_ne_zero_iff.mpr ?_)) he
    intro y hy
    rcases mem_union.mp hy with h₁ | h₂
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp h₁
      exact sub_ne_zero.mpr (ha.ne (mem_erase.mp hk).1.symm)
    · obtain ⟨k, _, rfl⟩ := mem_image.mp h₂
      exact sub_ne_zero.mpr (hmiss k).symm
  · intro j _
    rw [hz _ (mem_union_right _ (mem_image_of_mem b (mem_univ j))), mul_zero]
  · intro k hk hne
    rw [hz _ (mem_union_left _ (mem_image_of_mem a (mem_erase.mpr ⟨hne, hk⟩))), mul_zero]
  · simp

/-- The frequencies of the integer samples, including the scalar background. -/
def tick (k : ZMod N) : ℂ := if k = 0 then 1 else -stdAddChar (-k)

theorem tick_pow (ho : Odd N) {k : ZMod N} (hk : k ≠ 0) : tick k ^ N = -1 := by
  rw [tick, ite_eq_right hk, ho.neg_pow, ThermalCover.phase_pow_order]

theorem tick_injective (ho : Odd N) : Function.Injective (tick (N := N)) := by
  have h (k : ZMod N) (hk : k ≠ 0) : tick k ≠ tick (0 : ZMod N) := by
    intro he
    have hh := tick_pow ho hk
    rw [he] at hh
    norm_num [tick] at hh
  intro i j he
  by_cases hi : i = 0
  · subst i
    exact (by_contra fun hj ↦ h j (Ne.symm hj) he.symm)
  by_cases hj : j = 0
  · subst j
    exact (h _ hi he).elim
  rw [tick, ite_eq_right hi, tick, ite_eq_right hj] at he
  exact neg_injective (injective_stdAddChar (neg_injective he))

private theorem mode_tick (ε : ℝ) (k : ZMod N) (n : ℕ) :
    SpinGerm.mode ε n k = (if k = 0 then 1 else (ε : ℂ)) * tick k ^ n := by
  by_cases hk : k = 0
  · simp [hk, SpinGerm.mode, tick]
  rw [SpinGerm.mode_eq ε _ hk, ite_eq_right hk, tick, ite_eq_right hk,
    ← Int.cast_natCast (R := ℂ) n, SpinGerm.phase_int, Int.cast_natCast,
    Int.cast_natCast, mul_comm ((Real.pi : ℂ) * I), exp_nat_mul, exp_pi_mul_I,
    ThermalCover.phase_pow, natCast_zmod_val, mul_neg, mul_comm k,
    neg_eq_neg_one_mul (stdAddChar (-k)), mul_pow, ThermalCover.phase_pow, mul_neg, mul_assoc]

/-- Chosen real angular frequency, before multiplication by the imaginary unit. -/
def angular (k : ZMod N) : ℝ := Real.pi * (1 - 2 * k.val / N)

/-- The selected frequency lies strictly inside the open band on every retained mode. -/
theorem angular_abs {k : ZMod N} (hk : k ≠ 0) : |angular k| < Real.pi := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hp : 0 < (k.val : ℝ) := Nat.cast_pos.mpr (ZMod.val_pos.mpr hk)
  have ht : (k.val : ℝ) < N := Nat.cast_lt.mpr k.val_lt
  rw [angular, abs_mul, abs_of_pos Real.pi_pos]
  refine (mul_lt_mul_of_pos_left (abs_lt.mpr ⟨?_, ?_⟩) Real.pi_pos).trans_eq (mul_one _)
  · linarith [(div_lt_iff₀ hn).mpr (by linarith : 2 * (k.val : ℝ) < 2 * N)]
  · linarith [div_pos (by positivity : 0 < 2 * (k.val : ℝ)) hn]

theorem angular_tick {k : ZMod N} (hk : k ≠ 0) : exp (angular k * I) = tick k := by
  have he := mode_tick 1 k 1
  rw [SpinGerm.mode, ite_eq_right hk, ite_eq_right hk, ofReal_one, one_mul, one_mul, pow_one,
    Nat.cast_one, mul_one] at he
  rw [← he, angular]
  push_cast
  congr 1
  ring

/-- Every other real logarithm of the same phase has strictly larger absolute value. -/
theorem least_frequency {k : ZMod N} (hk : k ≠ 0) {u : ℝ}
    (hu : exp (u * I) = tick k) (hne : u ≠ angular k) : |angular k| < |u| := by
  by_contra! h
  have h₁ := abs_lt.mp (h.trans_lt (angular_abs hk))
  have h₂ := abs_lt.mp (angular_abs hk)
  have he := exp_inj_of_neg_pi_lt_of_le_pi (x := u * I) (y := angular k * I)
    (by simpa using h₁.1) (by simpa using h₁.2.le) (by simpa using h₂.1)
    (by simpa using h₂.2.le) (hu.trans (angular_tick hk).symm)
  exact hne (ofReal_injective (mul_right_cancel₀ I_ne_zero he))

/-- A record at a fixed site in spectral coordinates of a unitary tick. -/
def record (μ : V → ℂ) (d : V × V → ℂ) (n : ℕ) : ℂ :=
  ∑ p, d p * (μ p.2 / μ p.1) ^ n

theorem ratios (ho : Odd N) {ε : ℝ} (hε : ε ≠ 0) (j : ZMod N)
    (μ : V → ℂ) (d : V × V → ℂ)
    (h : ∀ n : ℕ, n < N + Fintype.card V ^ 2 → SpinGerm.site ε n j = record μ d n)
    (k : ZMod N) (hk : k ≠ 0) : ∃ p : V × V, μ p.2 / μ p.1 = tick k := by
  let c (i : ZMod N) := stdAddChar (-(i * j)) * (if i = 0 then 1 else (ε : ℂ)) / N
  apply detect tick (fun p : V × V ↦ μ p.2 / μ p.1) c d (tick_injective ho) k
  · have hz : stdAddChar (-(k * j)) ≠ 0 := norm_ne_zero_iff.mp (by simp)
    simp [c, hk, hz, hε, NeZero.ne N]
  intro n hn
  rw [ZMod.card, Fintype.card_prod, ← sq] at hn
  rw [← show SpinGerm.site ε n j = ∑ p, d p * (μ p.2 / μ p.1) ^ n from h n hn]
  simp only [SpinGerm.site, dft_apply, smul_eq_mul, mode_tick, sum_div, c]
  apply sum_congr rfl
  intros
  ring

/-- Pick one of each pair of antipodal phases, including the imaginary axis. -/
def upper (z : ℂ) : Prop := 0 < z.im ∨ z.im = 0 ∧ 0 < z.re

private theorem upper_neg {z : ℂ} (hz : z ≠ 0) : upper (-z) ↔ ¬upper z := by
  have h : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra! h
    exact hz (Complex.ext h.1 h.2)
  simp only [upper, neg_im, neg_re]
  grind

/-- Counting distinct ordered ratios across a bipartition. -/
theorem cross_bound (f : ZMod N → ℂ) (hf : Function.Injective f) (μ : V → ℂ)
    (C : V → Prop) (hop : ∀ k, k ≠ 0 → ∀ v w, μ w / μ v = f k → (C w ↔ ¬C v))
    (h : ∀ k : ZMod N, k ≠ 0 → ∃ p : V × V, μ p.2 / μ p.1 = f k) :
    2 * (N - 1) ≤ Fintype.card V ^ 2 := by
  classical
  let A := univ.filter C
  let B := univ.filter (fun v ↦ ¬C v)
  let E := (A ×ˢ B) ∪ (B ×ˢ A)
  have hsub : (univ.erase (0 : ZMod N)).image f ⊆
      E.image (fun p ↦ μ p.2 / μ p.1) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    obtain ⟨⟨v, w⟩, he⟩ := h k (mem_erase.mp hk).1
    refine mem_image.mpr ⟨(v, w), ?_, he⟩
    have hC : C w ↔ ¬C v := hop k (mem_erase.mp hk).1 v w he
    simp [E, A, B, hC, em]
  have he := (card_le_card hsub).trans card_image_le
  rw [card_image_of_injective _ hf, card_erase_of_mem (mem_univ _),
    card_univ, ZMod.card] at he
  have hc : N - 1 ≤ #A * #B + #B * #A := by
    simpa only [card_product] using he.trans (card_union_le _ _)
  have hab : #A + #B = Fintype.card V := (card_filter_add_card_filter_not C).trans card_univ
  rw [← hab]
  have hN := NeZero.pos N
  zify at hc ⊢
  nlinarith [sq_nonneg ((#A : ℤ) - #B)]

/-- The required ratios lie across a single bipartition of the energy basis. -/
theorem parity_bound (ho : Odd N) (μ : V → ℂ) (hμ : ∀ v, μ v ≠ 0)
    (h : ∀ k : ZMod N, k ≠ 0 → ∃ p : V × V, μ p.2 / μ p.1 = tick k) :
    2 * (N - 1) ≤ Fintype.card V ^ 2 := by
  let C (v : V) := upper (μ v ^ N)
  apply cross_bound tick (tick_injective ho) μ C _ h
  intro k hk v w he
  have hw : μ w ^ N = -(μ v ^ N) := by
    rw [(div_eq_iff (hμ v)).mp he, mul_pow, tick_pow ho hk, neg_one_mul]
  unfold C
  rw [hw, upper_neg (pow_ne_zero _ (hμ v))]

/-- A single fixed reading for the first `N + d²` samples forces the dimension
bound. The phases may be arbitrary nonzero complex numbers. -/
theorem dimension (ho : Odd N) {ε : ℝ} (hε : ε ≠ 0) (j : ZMod N)
    (μ : V → ℂ) (hμ : ∀ v, μ v ≠ 0) (d : V × V → ℂ)
    (h : ∀ n : ℕ, n < N + Fintype.card V ^ 2 → SpinGerm.site ε n j = record μ d n) :
    2 * (N - 1) ≤ Fintype.card V ^ 2 :=
  parity_bound ho μ hμ (ratios ho hε j μ d h)

/-- Simultaneous reading of all labels shortens the sufficient window to `d² + 1`.
Each outcome can have its own coefficients for the same tick. -/
theorem full_dimension (ho : Odd N) {ε : ℝ} (hε : ε ≠ 0)
    (μ : V → ℂ) (hμ : ∀ v, μ v ≠ 0) (d : ZMod N → V × V → ℂ)
    (h : ∀ n : ℕ, n ≤ Fintype.card V ^ 2 →
      ∀ j : ZMod N, SpinGerm.site ε n j = record μ (d j) n) :
    2 * (N - 1) ≤ Fintype.card V ^ 2 := by
  apply parity_bound ho μ hμ
  intro k hk
  apply detect (fun _ : Unit ↦ tick k) (fun p : V × V ↦ μ p.2 / μ p.1)
    (fun _ ↦ (ε : ℂ)) (fun p ↦ ∑ j, stdAddChar (j * k) * d j p)
    (fun _ _ _ ↦ Subsingleton.elim _ _) () (ofReal_ne_zero.mpr hε)
  intro n hn
  rw [Fintype.card_unit, Fintype.card_prod, ← sq] at hn
  have he := SpinGerm.fourier ε (n : ℂ) k
  rw [mode_tick, ite_eq_right hk] at he
  simp only [h n (by omega), record, mul_sum, ← mul_assoc] at he
  rw [sum_comm] at he
  simpa only [Fintype.sum_unique, sum_mul] using he.symm

end

end TDCSG.Physics.SpinClock

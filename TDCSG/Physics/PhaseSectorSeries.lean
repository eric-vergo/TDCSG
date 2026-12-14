/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.PhaseSectorBlock
public import TDCSG.Continuation.PeriodicSeries
public import Mathlib.NumberTheory.LSeries.Injectivity

/-!
# Recognizing a single L-function times a finite Dirichlet polynomial

Use absolute convergence for multiplication and uniqueness on the initial
half-plane. The entire identity after clearing the pole includes the residue.
-/

@[expose] public section

noncomputable section

open Filter Topology TDCSG.Continuation.PeriodicSeries

namespace TDCSG.Physics.PhaseSector

variable {q m : ℕ} {a : ZMod q → ℂ} {χ : DirichletCharacter ℂ m}
  {S : Finset ℕ} {p : ℕ → ℂ} {s : ℂ}

private theorem summable_poly (hp : ∀ d ∉ S, p d = 0) (s : ℂ) : LSeriesSummable p s := by
  apply summable_of_ne_finset_zero (s := S)
  intro d hd
  simp [LSeries.term_def, hp d hd]

private theorem series_poly (hp : ∀ d ∉ S, p d = 0) (hS : 0 ∉ S) (s : ℂ) :
    LSeries p s = ∑ d ∈ S, p d / (d : ℂ) ^ s := by
  unfold LSeries
  rw [tsum_eq_sum (s := S) (fun d hd ↦ by simp [LSeries.term_def, hp d hd])]
  exact Finset.sum_congr rfl fun d hd ↦ LSeries.term_of_ne_zero (fun e ↦ hS (e ▸ hd)) p s

private theorem analytic_poly (p : ℕ → ℂ) (hS : 0 ∉ S) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ ∑ d ∈ S, p d / (d : ℂ) ^ z) s := by
  have h (d : ℕ) (hd : d ∈ S) :
      AnalyticAt ℂ (fun z : ℂ ↦ p d / (d : ℂ) ^ z) s := by
    have hn : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (fun e ↦ hS (e ▸ hd))
    simp_rw [Complex.cpow_def_of_ne_zero hn]
    exact analyticAt_const.div (analyticAt_const.mul analyticAt_id).cexp (Complex.exp_ne_zero _)
  convert S.analyticAt_sum h using 1
  ext z
  simp

variable [NeZero q] [NeZero m]

private theorem series_hasSum (a : ZMod q → ℂ) (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ a n) s (extension q (fun n ↦ a n) s) := by
  have ha : Function.Periodic (fun n : ℕ ↦ a n) q := fun n ↦ by simp
  unfold LSeriesHasSum
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, LSeries.term_zero, sub_zero]
  apply (hasSum_extension (NeZero.pos q) ha hs).congr_fun
  intro n
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
  simp

private theorem series_summable (a : ZMod q → ℂ) (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ a n) s :=
  (LSeriesHasSum_iff.mp (series_hasSum a hs)).1

private theorem extension_series (a : ZMod q → ℂ) (hs : 1 < s.re) :
    extension q (fun n ↦ a n) s = LSeries (fun n ↦ a n) s :=
  (LSeriesHasSum_iff.mp (series_hasSum a hs)).2.symm


/-- Coefficient equality is equivalent to factorization on the convergence
half-plane. Uniqueness only needs the tail of the positive real axis. -/
theorem represents_iff_product (hS : 0 ∉ S) (hp : ∀ d ∉ S, p d = 0) :
    Represents a χ S p ↔ ∀ s : ℂ, 1 < s.re → extension q (fun n ↦ a n) s =
      (∑ d ∈ S, p d / (d : ℂ) ^ s) * extension m (fun n ↦ χ n) s := by
  have he (s : ℂ) (hs : 1 < s.re) :
      LSeries (LSeries.convolution p (fun n ↦ χ n)) s =
        (∑ d ∈ S, p d / (d : ℂ) ^ s) * extension m (fun n ↦ χ n) s := by
    rw [LSeries_convolution' (summable_poly hp s) (series_summable χ hs),
      series_poly hp hS, extension_series χ hs]
  constructor
  · intro h s hs
    rw [← he s hs, extension_series a hs]
    exact LSeries_congr (fun {n} ↦ h.2 n) s
  · intro h
    have ht : 1 < (2 : ℂ).re := by norm_num
    have ha := series_summable a ht
    have hb := (summable_poly hp 2).convolution (series_summable χ ht)
    refine ⟨hp, fun n hn ↦ LSeries.eq_of_LSeries_eventually_eq
      (ha.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
      (hb.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)) ?_ hn⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (extension_series a hx).symm.trans ((h x hx).trans (he x hx).symm)

/-- Any finite ordinary Dirichlet polynomial and any positive character
modulus are allowed. The sequence is required to be nonzero. -/
theorem phase_rank_one_iff_product (ha : a ≠ 0) :
    (phase a).rank = 1 ↔ ∃ m : ℕ, m ≠ 0 ∧ ∃ (χ : DirichletCharacter ℂ m)
      (S : Finset ℕ) (p : ℕ → ℂ), 0 ∉ S ∧
        ∀ s : ℂ, 1 < s.re → extension q (fun n ↦ a n) s =
          (∑ d ∈ S, p d / (d : ℂ) ^ s) * extension m (fun n ↦ χ n) s := by
  rw [phase_rank_one_iff_represents ha]
  constructor
  · rintro ⟨m, hm, χ, S, p, hS, hp⟩
    have : NeZero m := ⟨hm⟩
    exact ⟨m, hm, χ, S, p, hS, (represents_iff_product hS hp.1).mp hp⟩
  · rintro ⟨m, hm, χ, S, p, hS, hp⟩
    have : NeZero m := ⟨hm⟩
    let b : ℕ → ℂ := fun n ↦ if n ∈ S then p n else 0
    have hb : ∀ d ∉ S, b d = 0 := fun d hd ↦ ite_eq_right hd
    refine ⟨m, hm, χ, S, b, hS, (represents_iff_product hS hb).mpr ?_⟩
    intro s hs
    rw [hp s hs]
    congr 1
    exact Finset.sum_congr rfl fun d hd ↦ by simp [b, hd]

/-- The cleared product identity holds everywhere, with the residue at one. -/
theorem Represents.cleared_eq (h : Represents a χ S p) (hS : 0 ∉ S) (s : ℂ) :
    cleared q (fun n ↦ a n) s =
      (∑ d ∈ S, p d / (d : ℂ) ^ s) * cleared m (fun n ↦ χ n) s := by
  have ha : Function.Periodic (fun n : ℕ ↦ a n) q := fun n ↦ by simp
  have hb : Function.Periodic (fun n : ℕ ↦ χ n) m := fun n ↦ by simp
  have hf : AnalyticOnNhd ℂ (cleared q (fun n ↦ a n)) Set.univ :=
    fun z _ ↦ analyticAt_cleared (NeZero.pos q) ha z
  have hg : AnalyticOnNhd ℂ (fun z : ℂ ↦
      (∑ d ∈ S, p d / (d : ℂ) ^ z) * cleared m (fun n ↦ χ n) z) Set.univ :=
    fun z _ ↦ (analytic_poly p hS z).mul (analyticAt_cleared (NeZero.pos m) hb z)
  refine congrFun (hf.eq_of_eventuallyEq hg (z₀ := 2) ?_) s
  have ht : 1 < (2 : ℂ).re := by norm_num
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).eventually_mem ht] with z hz
  have he : z ≠ 1 := by rintro rfl; simp at hz
  rw [cleared, ite_eq_right he, cleared, ite_eq_right he,
    ← extension_eq_quotient (NeZero.pos q) ha he, ← extension_eq_quotient (NeZero.pos m) hb he,
    (represents_iff_product hS h.1).mp h z hz, mul_left_comm]

/-- The residue is the polynomial value at one times the mean of the character. -/
theorem Represents.mean_eq (h : Represents a χ S p) (hS : 0 ∉ S) :
    mean q (fun n ↦ a n) = (∑ d ∈ S, p d / d) * mean m (fun n ↦ χ n) := by
  simpa [cleared] using h.cleared_eq hS 1

end TDCSG.Physics.PhaseSector

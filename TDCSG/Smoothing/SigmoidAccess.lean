/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TDCSG.Smoothing.SigmoidAccessArithmetic
public import TDCSG.Smoothing.SigmoidSweepDensity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerBasis
import TDCSG.CriticalRadius.DenseCosetOrders
import all TDCSG.Smoothing.SigmoidSweepDensity

/-!
# Irrational access for squared-radius logistic twists

Every forward orbit meets an open region where either the left turn is
irrational or its phase has cyclotomic degree greater than four. In the
rational case, an eight-reading test gives an irrational right turn.
-/

public section

open Set Polynomial
open scoped Topology

namespace TDCSG.Smoothing

namespace SigmoidAccess

/-- A unit primitive root of cyclotomic degree greater than four has three
rationally independent initial trace powers. -/
theorem linearIndependent_trace {ξ : ℂ} {N : ℕ} (hξ : ‖ξ‖ = 1)
    (hroot : IsPrimitiveRoot ξ N) (hN : 4 < N.totient) :
    LinearIndependent ℚ ![(1 : ℝ), 2 * ξ.re, (2 * ξ.re) ^ 2] := by
  let u : ℝ := 2 * ξ.re
  have hne : ξ ≠ 0 := by intro he; simp [he] at hξ
  have htrace : (u : ℂ) * ξ = ξ ^ 2 + 1 := by
    rw [show (u : ℂ) = ξ + ξ⁻¹ by rw [Complex.inv_eq_conj hξ, Complex.add_conj],
      add_mul, inv_mul_cancel₀ hne, pow_two]
  have hdegree : 5 ≤ (minpoly ℚ ξ).natDegree := by
    rw [← cyclotomic_eq_minpoly_rat hroot (Nat.zero_lt_of_lt (hN.trans_le N.totient_le)),
      natDegree_cyclotomic]
    omega
  have hpow : LinearIndependent ℚ (fun i : Fin 5 ↦ ξ ^ (i : ℕ)) :=
    (linearIndependent_pow (K := ℚ) ξ).comp (Fin.castLE hdegree) (Fin.castLE_injective hdegree)
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hrel : (c 0 : ℂ) + (c 1 : ℂ) * (u : ℂ) + (c 2 : ℂ) * (u : ℂ) ^ 2 = 0 := by
    have he : (c 0 : ℝ) + (c 1 : ℝ) * u + (c 2 : ℝ) * u ^ 2 = 0 := by
      simpa [u, Fin.sum_univ_three, Algebra.smul_def] using hc
    exact_mod_cast he
  let a : Fin 5 → ℚ := ![c 2, c 1, c 0 + 2 * c 2, c 1, c 2]
  have ha : ∑ k, a k • ξ ^ (k : ℕ) = 0 := by
    calc
      _ = (c 2 : ℂ) * (ξ ^ 2 + 1) ^ 2 + (c 1 : ℂ) * (ξ ^ 2 + 1) * ξ +
          (c 0 : ℂ) * ξ ^ 2 := by
        simp [a, Fin.sum_univ_succ, Algebra.smul_def]
        ring
      _ = 0 := by rw [← htrace]; linear_combination ξ ^ 2 * hrel
  have hzero := Fintype.linearIndependent_iff.mp hpow a ha
  have h₂ : c 2 = 0 := by simpa [a] using hzero 0
  have h₁ : c 1 = 0 := by simpa [a] using hzero 1
  have h₀ : c 0 = 0 := by simpa [a, h₂] using hzero 2
  fin_cases i <;> assumption

private theorem trace_of_rational_turn {t : ℝ} (ht : ¬Irrational t)
    (havoid : ∀ j : ℕ, 1 ≤ j → j ≤ 12 → phase t ^ j ≠ 1) :
    LinearIndependent ℚ ![(1 : ℝ), 2 * (phase t).re, (2 * (phase t).re) ^ 2] := by
  obtain ⟨q, rfl⟩ := exists_rat_of_not_irrational ht
  let ξ := phase (q : ℝ)
  have hperiod : ξ ^ q.den = 1 := by
    rw [show ξ = phase (q : ℝ) from rfl, ← phase_nat_mul, phase_eq_one_iff]
    refine ⟨q.num, ?_⟩
    rw [Rat.cast_def, mul_comm, div_mul_cancel₀ _ (by positivity)]
  have hpos : 0 < orderOf ξ :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨q.den, q.den_pos, hperiod⟩)
  have hlarge : 13 ≤ orderOf ξ := by
    by_contra! he
    exact havoid (orderOf ξ) hpos (by omega) (pow_orderOf_eq_one ξ)
  exact linearIndependent_trace (norm_phase _) (IsPrimitiveRoot.orderOf ξ)
    (TDCSG.CriticalRadius.four_lt_totient_iff.mpr (Or.inr (Or.inr (Or.inr hlarge))))

private theorem forwardWord_replicate_left (f g : ℝ → ℝ) (j : ℕ) (z : ℂ) :
    forwardWord f g (List.replicate j false) z = phase (f ‖z‖) ^ j * z := by
  have hiter (p : ℂ) :
      forwardWord f g (List.replicate j false) p = (twist 0 f)^[j] p := by
    induction j generalizing p with
    | zero => rfl
    | succ j ih =>
      rw [List.replicate_succ, forwardWord, ih, Function.iterate_succ_apply]
  rw [hiter, iterate_twist]
  simp [phase_nat_mul]

private theorem injOn_square : InjOn (fun r : ℝ ↦ r ^ 2) (Ioi 0) :=
  fun _ ha _ hb he ↦ (sq_eq_sq₀ (le_of_lt ha) (le_of_lt hb)).mp he

end SigmoidAccess

/-- From any seed, a forward word reaches a noncentral irrational turn
when the left profile has small continuous injective turns and the right
profile is squared-radius logistic with nonzero width. -/
theorem irrationalAccess_logistic {f : ℝ → ℝ} (hcf : Continuous f)
    (hif : InjOn f (Ioi 0)) (hf : SmallTurns f) {s R h : ℝ} {n : ℕ}
    (hs : |s| = 1) (hn : 2 ≤ n) (hh : h ≠ 0) :
    IrrationalAccess f (logisticTurns (· ^ 2) s n R h) := by
  intro p
  let g := logisticTurns (· ^ 2) s n R h
  have hs₀ : s ≠ 0 := fun he ↦ by simp [he] at hs
  have hn₀ : n ≠ 0 := by omega
  have hdense := dense_forwardOrbit p (f := f) (g := g) hcf
    (continuous_logisticTurns (continuous_id.pow 2) hn₀ s R h)
    hif (injOn_logisticTurns SigmoidAccess.injOn_square hs₀ hn₀ hh) hf
    (smallTurns_logisticTurns hs hn R h)
  rw [forwardOrbit_eq_range] at hdense
  obtain ⟨U, hU, hUne, hregion⟩ := SigmoidAccess.exists_open_region hcf hif
  obtain ⟨z, ⟨l, rfl⟩, hz⟩ := hdense.exists_mem_open hU hUne
  let z := forwardWord f g l p
  obtain ⟨hz₀, hz₁, havoid, hd⟩ := hregion z hz
  by_cases hi : Irrational (f ‖z‖)
  · exact ⟨l, Or.inl ⟨hz₀, hi⟩⟩
  · let ξ := phase (f ‖z‖)
    have hq : ¬Irrational s := by
      rcases abs_eq_abs.mp (show |s| = |(1 : ℝ)| by simpa using hs) with he | he
      · exact fun hi ↦ hi.ne_rat 1 (by simpa using he)
      · exact fun hi ↦ hi.ne_rat (-1) (by simpa using he)
    obtain ⟨j, _, hj⟩ := SigmoidAccess.exists_irrational_logistic_reading
      (norm_phase (f ‖z‖)) hq hs₀ hn₀ hh hd
      (SigmoidAccess.trace_of_rational_turn hi havoid)
    refine ⟨l ++ List.replicate j false, Or.inr ?_⟩
    rw [forwardWord_append, SigmoidAccess.forwardWord_replicate_left]
    refine ⟨fun he ↦ hz₁ ?_, hj⟩
    have he' := congrArg norm he
    simpa [ξ, norm_mul, norm_pow] using he'

/-- Common forward words from every finite distinct tuple are dense for a
continuous injective small-turn left profile and a squared-radius logistic
right profile of either sign and any nonzero width. -/
theorem denseRange_forwardWord_logistic {ι : Type*} [Finite ι] {z : ι → ℂ} {f : ℝ → ℝ}
    (hcf : Continuous f) (hif : InjOn f (Ioi 0)) (hf : SmallTurns f)
    {s R h : ℝ} {n : ℕ} (hs : |s| = 1) (hn : 2 ≤ n) (hh : h ≠ 0)
    (hd : Function.Injective z) :
    DenseRange (fun l i ↦ forwardWord f (logisticTurns (· ^ 2) s n R h) l (z i)) :=
  denseRange_forwardWord_logistic_of_irrationalAccess hcf hif
    (fun he ↦ by simp [he] at hs) (by omega) hh (irrationalAccess_logistic hcf hif hf hs hn hh) hd

/-- The common forward word maps are dense in the product topology on all
point maps. A basic neighborhood constrains only finitely many inputs. -/
theorem denseRange_forwardWord_logistic_pointwise {f : ℝ → ℝ} (hcf : Continuous f)
    (hif : InjOn f (Ioi 0)) (hf : SmallTurns f) {s R h : ℝ} {n : ℕ}
    (hs : |s| = 1) (hn : 2 ≤ n) (hh : h ≠ 0) :
    DenseRange (forwardWord f (logisticTurns (· ^ 2) s n R h)) := by
  intro x
  refine mem_closure_iff_nhds.mpr fun U hU ↦ ?_
  rw [nhds_pi] at hU
  obtain ⟨S, hS, V, hV, hVU⟩ := Filter.mem_pi.mp hU
  let := hS.fintype
  have hd := denseRange_forwardWord_logistic hcf hif hf (R := R) hs hn hh
    (z := fun i : S ↦ (i : ℂ)) Subtype.val_injective
  have hN : (univ : Set S).pi (fun i ↦ V i) ∈ 𝓝 (fun i : S ↦ x i) := by
    rw [nhds_pi]
    exact Filter.pi_mem_pi finite_univ (fun i _ ↦ hV i)
  obtain ⟨_, hmem, ⟨l, rfl⟩⟩ := mem_closure_iff_nhds.mp (hd (fun i ↦ x i)) _ hN
  exact ⟨_, hVU (fun i hi ↦ hmem ⟨i, hi⟩ (mem_univ _)), mem_range_self l⟩

/-- A pair of signed squared-radius logistic twists with independent
nonzero widths has dense common forward words from any finite distinct
tuple. -/
theorem denseRange_forwardWord_logistic_sq_radius {ι : Type*} [Finite ι] {z : ι → ℂ}
    {s t R T h k : ℝ} {m n : ℕ} (hs : |s| = 1) (ht : |t| = 1)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hh : h ≠ 0) (hk : k ≠ 0) (hd : Function.Injective z) :
    DenseRange (fun l i ↦ forwardWord (logisticTurns (· ^ 2) s m R h)
      (logisticTurns (· ^ 2) t n T k) l (z i)) :=
  denseRange_forwardWord_logistic
    (continuous_logisticTurns (continuous_id.pow 2) (by omega) s R h)
    (injOn_logisticTurns SigmoidAccess.injOn_square (fun he ↦ by simp [he] at hs) (by omega) hh)
    (smallTurns_logisticTurns hs hm R h) ht hn hk hd

end TDCSG.Smoothing

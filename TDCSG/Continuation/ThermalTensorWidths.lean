/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ThermalTensorFrequency

/-!
# Algebraic reduction of real widths
-/

@[expose] public section

namespace TDCSG.Continuation.ThermalTensor

open Polynomial ThermalCover

noncomputable section

variable {m d h n : ℕ} {p : ℂ[X]} {a b ρ τ : ℝ}

/-- The physical odds coordinate. -/
def odds (a u : ℝ) : ℂ := Real.exp (-a * u)

theorem probe_eq (a c u : ℝ) : probe a c u = fermi (c * odds a u) := by
  simp [probe, odds]

theorem odds_mem (ha : 0 < a) {u : ℝ} (hu : 0 < u) : odds a u ∈ exterior :=
  ⟨_, ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩, rfl⟩

theorem odds_pow (h : (m : ℝ) * a = b) (u : ℝ) : odds a u ^ m = odds b u := by
  simp only [odds, ← Complex.ofReal_pow, ← Real.exp_nat_mul, ← h]
  ring_nf

/-- No change of tensor degree under a common rescaling of rates. -/
theorem reparametrize {f : ℂ → ℂ} {g : ℝ → ℂ} (ha : 0 < a) (hb : (m : ℝ) * a = b)
    (he : ∀ u, 0 < u → f (odds a u) = g u) :
    Bank a b ρ τ d g ↔ Reads exterior ρ τ m d f := by
  let inv (x : ℂ) := -Real.log x.re / a
  have hi (x : ℂ) (hx : x ∈ exterior) : 0 < inv x ∧ odds a (inv x) = x := by
    obtain ⟨y, ⟨hy, hy'⟩, rfl⟩ := hx
    simp only [inv, Complex.ofReal_re, odds]
    refine ⟨div_pos (neg_pos.mpr (Real.log_neg hy hy')) ha, ?_⟩
    rw [show -a * (-Real.log y / a) = Real.log y by field_simp, Real.exp_log hy]
  constructor
  · intro hg
    suffices h : Reads exterior ρ τ m d (fun x ↦ g (inv x)) by
      apply h.congr
      intro x hx
      dsimp only
      rw [← he _ (hi x hx).1, (hi x hx).2]
    clear he
    induction hg with
    | const c d => exact .const c d
    | atom w c hw =>
      rcases hw with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
      · apply (Reads.slow c (by simpa using hc)).congr
        intro x hx
        simp only [probe_eq, (hi x hx).2]
      · apply (Reads.fast c (by simpa using hc)).congr
        intro x hx
        simp only [probe_eq, ← odds_pow hb, (hi x hx).2]
    | add _ _ h k => exact h.add k
    | mul _ _ h k => exact h.mul k
    | congr _ hh h => exact h.congr (fun x hx ↦ hh (hi x hx).1)
  · intro hf
    suffices h : Bank a b ρ τ d (fun u ↦ f (odds a u)) from h.congr (fun u hu ↦ he u hu)
    clear he
    generalize hρ : (ρ : ℂ) = r, hτ : (τ : ℂ) = t at hf
    induction hf with
    | const c d => exact .const c d
    | slow c hc =>
      subst r t
      rcases hc with h | h <;> subst c
      · exact (Bank.atom a 1 (.inl ⟨rfl, .inl rfl⟩)).congr
          (fun u _ ↦ by simp [probe, odds])
      exact (Bank.atom a ρ (.inl ⟨rfl, .inr rfl⟩)).congr
        (fun u _ ↦ by simp [probe, odds])
    | fast c hc =>
      subst r t
      rcases hc with h | h <;> subst c
      · exact (Bank.atom b 1 (.inr ⟨rfl, .inl rfl⟩)).congr
          (fun u _ ↦ by simp [probe_eq, odds_pow hb])
      exact (Bank.atom b τ (.inr ⟨rfl, .inr rfl⟩)).congr
        (fun u _ ↦ by simp [probe_eq, odds_pow hb])
    | add _ _ h k => exact h.add k
    | mul _ _ h k => exact h.mul k
    | congr _ hh h => exact h.congr (fun u hu ↦ hh (odds_mem ha hu))

theorem canonical :
    Bank 1 m ρ τ d (signal p m) ↔ Reads exterior ρ τ m d (target p m) :=
  reparametrize one_pos (mul_one _) (by intros; simp [signal, odds])

/-- Clearing the extra odd multiple of the fast frequency. -/
theorem reduction (hn : Odd n) (p : ℂ[X]) (h m : ℕ) :
    ∃ q : ℂ[X], q * (1 + X ^ (m * h)) =
      expand ℂ h p * (1 + X ^ (m * h * n)) := by
  have hd := hn.add_dvd_pow_add_pow (1 : ℂ[X]) (X ^ (m * h))
  rw [one_pow, ← pow_mul] at hd
  obtain ⟨R, hR⟩ := hd
  exact ⟨expand ℂ h p * R, by rw [hR]; ring⟩

variable {q : ℂ[X]}

theorem reduction_degree (hp : p.natDegree < m) (hh : 0 < h) (hn : 0 < n)
    (hq : q * (1 + X ^ (m * h)) = expand ℂ h p * (1 + X ^ (m * h * n))) :
    q.natDegree < m * h * n := by
  have hm := Nat.zero_lt_of_lt hp
  by_cases hz : q = 0
  · rw [hz, natDegree_zero]
    positivity
  have he : (1 + X ^ (m * h) : ℂ[X]) ≠ 0 := by
    intro he
    have := congrArg (eval 0) he
    simp [show m * h ≠ 0 by positivity] at this
  have hb := natDegree_mul_le (p := expand ℂ h p) (q := 1 + X ^ (m * h * n))
  rw [← hq, natDegree_mul hz he, natDegree_expand, natDegree_one_add, natDegree_X_pow,
    natDegree_one_add, natDegree_X_pow] at hb
  have := Nat.mul_lt_mul_of_pos_right hp hh
  omega

theorem reduction_band (hp : Band p m 1 1) (hh : 0 < h) (hn : 0 < n)
    (hq : q * (1 + X ^ (m * h)) = expand ℂ h p * (1 + X ^ (m * h * n))) :
    Band q (m * h) h h := by
  have he (j : ℕ) (hj : j < m * h) : q.coeff j = (expand ℂ h p).coeff j := by
    have hz : (q * X ^ (m * h)).coeff j = 0 :=
      X_pow_dvd_iff.mp (dvd_mul_left _ _) j hj
    have hz' : (expand ℂ h p * X ^ (m * h * n)).coeff j = 0 :=
      X_pow_dvd_iff.mp (dvd_mul_left _ _) j
        (hj.trans_le (Nat.le_mul_of_pos_right _ hn))
    have he := congrArg (fun f : ℂ[X] ↦ f.coeff j) hq
    simpa only [mul_add, mul_one, coeff_add, hz, hz', add_zero] using he
  constructor
  · intro j hj
    rw [he _ hj, coeff_expand hh]
    split
    · exact hp.nonneg _ ((Nat.div_lt_iff_lt_mul hh).mpr hj)
    · simp
  · intro j hj hl hu
    obtain rfl : j = h := le_antisymm hu hl
    rw [he _ hj, coeff_expand hh, ite_eq_left dvd_rfl, Nat.div_self hh]
    exact hp.pos _ ((Nat.mul_lt_mul_right hh).mp (by simpa using hj)) le_rfl le_rfl

theorem reduced_iff (ha : 0 < a) (ha' : h * a = 1) (hb : b = (m * n : ℕ))
    (hq : q * (1 + X ^ (m * h)) = expand ℂ h p * (1 + X ^ (m * h * n))) :
    Bank a b ρ τ d (signal p m) ↔ Reads exterior ρ τ (m * h * n) d (target q (m * h * n)) := by
  refine reparametrize ha ?_ ?_
  · rw [hb]
    push_cast
    linear_combination (m : ℝ) * n * ha'
  intro u _
  have hy : odds a u ^ h = (Real.exp (-u) : ℂ) := by rw [odds_pow ha']; simp [odds]
  have hn (j : ℕ) : 1 + odds a u ^ j ≠ 0 := by
    unfold odds
    exact_mod_cast (by positivity : 1 + Real.exp (-a * u) ^ j ≠ 0)
  have he := congrArg (eval (odds a u)) hq
  simp only [eval_mul, eval_add, eval_one, eval_pow, eval_X, expand_eval] at he
  unfold signal target
  rw [← hy, div_eq_div_iff (hn _) (by rw [← pow_mul]; exact hn _), ← pow_mul, mul_comm h m]
  exact he

/-- Effective arithmetic test after rescaling either feasible rate. -/
theorem reduced_gap (ha : 0 < a) (ha' : h * a = 1) (hb : b = (m * n : ℕ))
    (hh : 0 < h) (hn : 0 < n) (hm : Even m) (hp : p.natDegree < m)
    (hr : ρ ∈ Set.Ico (0 : ℝ) 1) (ht : τ ∈ Set.Ico (0 : ℝ) 1)
    (hq : q * (1 + X ^ (m * h)) = expand ℂ h p * (1 + X ^ (m * h * n))) :
    Bank a b ρ τ (d + 1) (signal p m) ↔ Gap q ρ (m * h * n) d := by
  rw [reduced_iff ha ha' hb hq]
  exact reads_iff infinite_exterior (regular_exterior hr.1 ht.1 _)
    (Complex.ofReal_ne_one.mpr hr.2.ne) (coprime ht.1 ((hm.mul_right h).mul_right n))
    (reduction_degree hp hh hn hq)

/-- All feasible rates at unrestricted finite degree, listed in
increasing order. -/
theorem feasible (ha : 0 < a) (hab : a ≤ b)
    (hr : ρ ∈ Set.Ico (0 : ℝ) 1) (ht : τ ∈ Set.Ico (0 : ℝ) 1)
    (hm : 1 < m) (hm' : Even m) (hp : p.natDegree < m)
    (hp₀ : p.coeff 0 = 0) (hp₁ : p.coeff 1 ≠ 0) (he : p.eval (Complex.exp (phase m)) ≠ 0) :
    (∃ d, Bank a b ρ τ d (signal p m)) ↔
      ∃ h n : ℕ, 0 < h ∧ Odd n ∧ h * a = 1 ∧ b = (m * n : ℕ) := by
  constructor
  · rintro ⟨d, hf⟩
    exact hf.rates ha hab hr ht hm hp₀ hp₁ he
  rintro ⟨h, n, hh, hn, ha', hb⟩
  obtain ⟨q, hq⟩ := reduction hn p h m
  refine ⟨m * h * n + 1, (reduced_gap ha ha' hb hh hn.pos hm' hp hr ht hq).mpr ?_⟩
  intro j hj hj'
  have hk : 0 < (frame ρ 1).natDegree := by
    by_cases hρ : (ρ : ℂ) = 0
    · simp [hρ]
    rw [degree_two hρ]
    decide
  exact ((Nat.le_mul_of_pos_right _ hk).trans_lt hj).not_ge hj'.le |>.elim

end

end TDCSG.Continuation.ThermalTensor

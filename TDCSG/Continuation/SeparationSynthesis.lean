/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.SeparationSynthesisArithmetic
public import TDCSG.Continuation.SeparationSynthesisPin

/-!
# Simultaneous exceptional readings and opposite golden contact tests

Even a prescribed common residue count can coexist with arbitrarily many exceptional
agreements of the principal readings, precisely when that count is positive and prime
to five. The levels and the exceptional weights are chosen together.
-/

@[expose] public section

namespace TDCSG.Continuation.SeparationSynthesis

open ExceptionalReading OpeningSynthesis CriticalRadius.Sturmian
open CriticalRadius.Sturmian.SpellingReduction

local notation "μ" => SpellingReduction.multiplicity

/-- Levels five and seventy-seven agree at a weight where the two-contact tests disagree. -/
theorem conflict :
    ∃ x ∈ Set.Ioo (9 / 10 : ℝ) (19 / 20), principal 5 x = principal 77 x ∧
      ∀ B : ℝ, GoldenTwoRims 5 5 B ∧ ¬ GoldenTwoRims 7 11 B := by
  obtain ⟨x, hx, h, _⟩ := five_seventySeven
  refine ⟨x, hx, h, fun B ↦ ?_⟩
  rw [goldenTwoRims_iff (by decide) (by decide), goldenTwoRims_iff (by decide) (by decide)]
  decide

/-- One pair of equal-order experiments can tie at arbitrarily many chosen-together
weights close to one while disagreeing at every bound on the placement minimum. -/
theorem golden_contrast (k : ℕ) {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) :
    ∃ N M : ℕ, 5 ∣ N ∧ 7 ∣ M ∧ 1 < N ∧ 1 < M ∧
    (∀ B : ℝ, GoldenTwoRims N N B ∧ ¬ GoldenTwoRims M M B) ∧
    ∃ z : Fin k → ℝ, StrictAnti z ∧ ∀ i, z i ∈ Set.Ioo a 1 ∧
      principal N (z i) = principal M (z i) ∧ IsAlgebraic ℚ (z i) ∧ Irrational (z i) := by
  obtain ⟨n, m, hn, hm, hu, hv, _, hz⟩ :=
    unbounded_prescribed (u := 5) (v := 7) (by decide) (by decide) 5 k ha.1 ha.2
  have hn' := lt_of_lt_of_le (by decide : 1 < 5) (Nat.le_of_dvd hn hu.dvd)
  have hm' := lt_of_lt_of_le (by decide : 1 < 7) (Nat.le_of_dvd hm hv.dvd)
  refine ⟨n, m, hu.dvd, hv.dvd, hn', hm', fun B ↦ ?_, hz⟩
  rw [goldenTwoRims_iff hn' hn', goldenTwoRims_iff hm' hm', Nat.lcm_self, Nat.lcm_self]
  exact ⟨hu.dvd, fun h ↦ (by decide : ¬ 5 ∣ 7)
    ((hv.tests (i := 5) (by decide) le_rfl).1.mp h)⟩

private theorem realize {l d : ℕ} (hl : 1 < l) (hd : d ∣ l) (h : ¬ IsPrimePow l) :
    ∃ m n : ℕ, 1 < m ∧ 1 < n ∧ m.lcm n = l ∧ μ m n = d := by
  rw [multiplicity_level_iff hl,
    multiplicity_of_not_prime_power (by rwa [Nat.lcm_self]) (by rwa [Nat.lcm_self]),
    Nat.gcd_self]
  exact hd

private theorem two_primes {l p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hd : p ∣ l) (he : q ∣ l) : ¬ IsPrimePow l :=
  fun h ↦ hne ((isPrimePow_iff_unique_prime_dvd.mp h).unique ⟨hp, hd⟩ ⟨hq, he⟩)

open Filter (atTop Tendsto eventually_all eventually_ge_atTop)
open scoped Topology

private theorem tendsto_refinements {N : ℕ → ℕ} {n : ℕ} {r : ℝ} (hn : 0 < n)
    (hN : ∀ R, Refines R n (N R)) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun R ↦ principal (N R) r) atTop (𝓝 (principal n r)) := by
  unfold Refines at hN
  choose d he hd hc using hN
  simp_rw [he]
  exact tendsto_multiples hn hd hc hr

private theorem restrict_refinement {R B n N : ℕ} (hn : 0 < n) (h : Refines R n N)
    (hB : B ≤ R) : 0 < N ∧ Refines B n N := by
  obtain ⟨d, rfl, hd, hc⟩ := h
  exact ⟨Nat.mul_pos hn hd, d, rfl, hd, fun i hi hi' ↦ hc i hi (hi'.trans hB)⟩

variable {P : ℕ → ℕ → Prop} {u v : ℕ} {a : ℝ}

/-- A constraint attainable by refining every pair beyond an arbitrary cutoff preserves
the existence of any finite number of strict sign changes. -/
theorem alternating_with
    (hP : ∀ n m R : ℕ, 0 < n → 0 < m → ∃ N M : ℕ, Refines R n N ∧ Refines R m M ∧ P N M)
    (hu : 0 < u) (hv : 0 < v) (B k : ℕ) (ha : 0 ≤ a) (ha' : a < 1) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ Refines B u n ∧ Refines B v m ∧ P n m ∧
      ∃ x : Fin (k + 1) → ℝ, StrictAnti x ∧
      (∀ i, x i ∈ Set.Ioo a 1) ∧ principal m (x 0) < principal n (x 0) ∧
      ∀ i : Fin k, (principal n (x i.castSucc) - principal m (x i.castSucc)) *
        (principal n (x i.succ) - principal m (x i.succ)) < 0 := by
  obtain ⟨n, m, hn, hm, hun, hvm, x, hanti, hx, h₀, hs⟩ :=
    alternating_prescribed hu hv B k ha ha'
  choose N M hN hM hp using fun R ↦ hP n m R hn hm
  have hxr (i) : x i ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.trans_lt (hx i).1, (hx i).2⟩
  have ht (i) := (tendsto_refinements hn hN (hxr i)).sub (tendsto_refinements hm hM (hxr i))
  have hkeep : ∀ᶠ R in atTop, ∀ i : Fin k,
      (principal (N R) (x i.castSucc) - principal (M R) (x i.castSucc)) *
      (principal (N R) (x i.succ) - principal (M R) (x i.succ)) < 0 :=
    eventually_all.mpr fun i ↦
      ((ht i.castSucc).mul (ht i.succ)).eventually (gt_mem_nhds (hs i))
  have hfirst := (tendsto_refinements hm hM (hxr 0)).eventually_lt
    (tendsto_refinements hn hN (hxr 0)) h₀
  obtain ⟨R, hR, h₀', hs'⟩ := ((eventually_ge_atTop B).and (hfirst.and hkeep)).exists
  obtain ⟨hn', hu'⟩ := restrict_refinement hn (hN R) hR
  obtain ⟨hm', hv'⟩ := restrict_refinement hm (hM R) hR
  exact ⟨N R, M R, hn', hm', hun.trans hu', hvm.trans hv', hp R, x, hanti, hx, h₀', hs'⟩

/-- The same pair of constrained principal levels realizes all the exceptional weights. -/
theorem unbounded_with
    (hP : ∀ n m R : ℕ, 0 < n → 0 < m → ∃ N M : ℕ, Refines R n N ∧ Refines R m M ∧ P N M)
    (hu : 0 < u) (hv : 0 < v) (B k : ℕ) (ha : 0 ≤ a) (ha' : a < 1) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ Refines B u n ∧ Refines B v m ∧ P n m ∧
      Inequivalent (1 : DirichletCharacter ℂ n) (1 : DirichletCharacter ℂ m) ∧
      ∃ z : Fin k → ℝ, StrictAnti z ∧ ∀ i, z i ∈ Set.Ioo a 1 ∧
        principal n (z i) = principal m (z i) ∧ IsAlgebraic ℚ (z i) ∧ Irrational (z i) := by
  obtain ⟨n, m, hn, hm, hun, hvm, hp, x, hanti, hx, h₀, hs⟩ :=
    alternating_with hP hu hv B k ha ha'
  have hi := inequivalent_of_ne (χ := (1 : DirichletCharacter ℂ n))
    (ψ := (1 : DirichletCharacter ℂ m)) (r := x 0) h₀.ne'
  have hc (i : Fin k) := crossing hn hm (ha.trans_lt (hx i.succ).1) (hx i.castSucc).2
    (hanti Fin.castSucc_lt_succ) (by rw [mul_comm]; exact hs i)
  choose z hz he using hc
  refine ⟨n, m, hn, hm, hun, hvm, hp, hi, z, ?_, ?_⟩
  · intro i j hij
    have hle : i.succ ≤ j.castSucc := hij
    exact (hz j).2.trans_le ((hanti.antitone hle).trans (hz i).1.le)
  intro i
  have hl := (hx i.succ).1.trans (hz i).1
  have hu' := (hz i).2.trans (hx i.castSucc).2
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero m := ⟨hm.ne'⟩
  exact ⟨⟨hl, hu'⟩, he i, algebraic_irrational hi ⟨⟨ha.trans_lt hl, hu'⟩, he i⟩⟩

/-- Prescribe the residue counts on the two sides and any joint constraint that
can be imposed by arbitrarily deep refinements of both levels. -/
theorem contrast_with
    (hP : ∀ n m R : ℕ, 0 < n → 0 < m → ∃ N M : ℕ, Refines R n N ∧ Refines R m M ∧ P N M)
    (d e k : ℕ) (ha : a ∈ Set.Ico (0 : ℝ) 1) (hd : d ≠ 0) (he : e ≠ 0) (he' : ¬ 5 ∣ e) :
    ∃ m n u v : ℕ, 1 < m ∧ 1 < n ∧ 1 < u ∧ 1 < v ∧ μ m n = d ∧ μ u v = e ∧
      P (m.lcm n) (u.lcm v) ∧ (∀ B : ℝ, GoldenTwoRims m n B ∧ ¬ GoldenTwoRims u v B) ∧
      ∃ z : Fin k → ℝ, StrictAnti z ∧ ∀ i, z i ∈ Set.Ioo a 1 ∧
        principal (m.lcm n) (z i) = principal (u.lcm v) (z i) ∧
        IsAlgebraic ℚ (z i) ∧ Irrational (z i) := by
  obtain ⟨N, M, hN, hM, h₁, h₂, hp, _, hz⟩ :=
    unbounded_with hP (u := 35 * d) (v := 77 * e) (by positivity) (by positivity)
      5 k ha.1 ha.2
  have hf : 35 ∣ N := (Nat.dvd_mul_right ..).trans h₁.dvd
  have hg : 77 ∣ M := (Nat.dvd_mul_right ..).trans h₂.dvd
  obtain ⟨m, n, hm, hn, hmn, hmd⟩ := realize
    (lt_of_lt_of_le (by decide : 1 < 35) (Nat.le_of_dvd hN hf))
    ((Nat.dvd_mul_left ..).trans h₁.dvd)
    (two_primes (by decide : Nat.Prime 5) (by decide : Nat.Prime 7) (by decide)
      ((by decide : 5 ∣ 35).trans hf) ((by decide : 7 ∣ 35).trans hf))
  obtain ⟨u, v, hu, hv, huv, hue⟩ := realize
    (lt_of_lt_of_le (by decide : 1 < 77) (Nat.le_of_dvd hM hg))
    ((Nat.dvd_mul_left ..).trans h₂.dvd)
    (two_primes (by decide : Nat.Prime 7) (by decide : Nat.Prime 11) (by decide)
      ((by decide : 7 ∣ 77).trans hg) ((by decide : 11 ∣ 77).trans hg))
  refine ⟨m, n, u, v, hm, hn, hu, hv, hmd, hue, by rwa [hmn, huv],
    fun B ↦ ?_, by rwa [hmn, huv]⟩
  rw [goldenTwoRims_iff hm hn, goldenTwoRims_iff hu hv, hmn, huv,
    (h₂.tests (i := 5) (by decide) le_rfl).1, (by decide : Nat.Prime 5).dvd_mul]
  exact ⟨(by decide : 5 ∣ 35).trans hf, not_or.mpr ⟨by decide, he'⟩⟩

/-- Exact compatibility with two specified residue counts. The pair failing the golden test
cannot have a multiple of five as its count. All other positive choices occur. -/
theorem contrast_iff (d e k : ℕ) {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) :
    (∃ m n u v : ℕ, 1 < m ∧ 1 < n ∧ 1 < u ∧ 1 < v ∧ μ m n = d ∧ μ u v = e ∧
      (∀ B : ℝ, GoldenTwoRims m n B ∧ ¬ GoldenTwoRims u v B) ∧
      ∃ z : Fin k → ℝ, StrictAnti z ∧ ∀ i, z i ∈ Set.Ioo a 1 ∧
        principal (m.lcm n) (z i) = principal (u.lcm v) (z i) ∧
        IsAlgebraic ℚ (z i) ∧ Irrational (z i)) ↔ d ≠ 0 ∧ e ≠ 0 ∧ ¬ 5 ∣ e := by
  constructor
  · rintro ⟨m, n, u, v, hm, hn, hu, hv, rfl, rfl, hg, _⟩
    exact ⟨multiplicity_ne_zero hm hn, multiplicity_ne_zero hu hv, fun h ↦
      (hg 0).2 ((goldenTwoRims_iff hu hv 0).mpr (h.trans (multiplicity_dvd_level hu hv)))⟩
  rintro ⟨hd, he, he'⟩
  obtain ⟨m, n, u, v, hm, hn, hu, hv, hmd, hue, _, hg, hz⟩ :=
    contrast_with (P := fun _ _ ↦ True)
      (fun n m R _ _ ↦ ⟨n, m, Refines.refl R n, Refines.refl R m, trivial⟩)
      d e k ha hd he he'
  exact ⟨m, n, u, v, hm, hn, hu, hv, hmd, hue, hg, hz⟩

end TDCSG.Continuation.SeparationSynthesis

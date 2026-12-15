/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-!
# Independent controls for stride sampling and two-site readings
-/

open Polynomial Set TDCSG.Continuation.Mahler TDCSG.Continuation.Mahler.Poles
open TDCSG.Continuation.Mahler.Poles.Stride

namespace CorrelationSynthesisReview

/-- Fix the input and the origin. Testing only polynomials below the base
already detects whether the stride works for every polynomial. -/
theorem good_iff_below_base {b d : ℕ} {x : ℝ} (hb : 2 ≤ b) (hd : 0 < d)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hxa : IsAlgebraic ℚ x) (k : ℤ) :
    Good b d ↔ ∀ p : ℚ[X], p.coeff 0 = 0 → p.natDegree < b →
      (IsAlgebraic ℚ (weighted b p x) ↔ Tests b d k p p.support.card) := by
  refine ⟨fun hg _ hp _ ↦ isAlgebraic_iff_tests hb hd hg hp hx hxa k, fun h ↦ ?_⟩
  by_contra hn
  obtain ⟨p, hp, hD, ht, hall⟩ := blind_transcendental hb hn k
  exact ht x hx hxa ((h p hp hD).mpr fun j _ ↦ by simpa using hall j)

/-- Both prime exponents of this base are two. -/
theorem good_thirty_six (d : ℕ) : Good 36 d ↔ ¬2 ∣ d := by
  refine ⟨fun h hd ↦ h 2 Nat.prime_two hd ⟨6, rfl⟩, fun hd ↦ ?_⟩
  rw [good_iff_factorization (by decide)]
  intro q hq hqd
  refine ⟨2, fun h ↦ hd ?_⟩
  have hf : Nat.factorization 36 2 = 2 := by
    rw [show 36 = 2 ^ 2 * 3 ^ 2 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply,
      Finsupp.smul_apply, Nat.prime_two.factorization_self,
      Nat.prime_three.factorization, Finsupp.single_eq_of_ne (by decide)]
    decide
  rw [hf] at h
  exact ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h) ▸ hqd

/-- The global stride criterion is unnecessary when the powered heads
all stay below the base. -/
theorem decode_small_heads {b d m : ℕ} {S : Finset ℕ} {p : ℚ[X]}
    (hb : 2 ≤ b) (hd : 0 < d) (hp : p.coeff 0 = 0)
    (hS : ∀ n ∈ S, 0 < n ∧ n ^ d < b) (hs : (residual b p).support ⊆ S)
    (hm : m ∈ S) (k : ℤ) :
    Stride.decode b d S m k (fun j ↦ residue b p (k + ↑(d * j)) * Real.log b) =
      chainCoeff b p m := by
  have hn : ∀ n ∈ S, ¬b ∣ n := fun n h ↦ Nat.not_dvd_of_pos_of_lt (hS n h).1
    ((Nat.le_self_pow hd.ne' n).trans_lt (hS n h).2)
  refine Stride.decode_residue hb hp hn hs ?_ hm k
  intro u hu v hv he
  have hg : Good b 1 := fun _ hq hq1 ↦ (hq.not_dvd_one hq1).elim
  apply (Nat.pow_left_inj hd.ne').mp
  apply (good_iff_injOn hb one_pos).mp hg
  · exact Nat.not_dvd_of_pos_of_lt (pow_pos (hS u hu).1 d) (hS u hu).2
  · exact Nat.not_dvd_of_pos_of_lt (pow_pos (hS v hv).1 d) (hS v hv).2
  simpa only [node, term_pow, pow_one] using he

/-- A fixed polynomial hides every even nonnegative mode but has a genuine pole
at the first omitted mode. -/
theorem missed_pole :
    (∀ j : ℕ, Removable (quotient 36 (X - X ^ 6)) (mode 36 ↑(2 * j))) ∧
    meromorphicOrderAt (quotient 36 (X - X ^ 6)) (mode 36 1) = -1 := by
  have hX (s : ℂ) : dirichlet X s = 1 := by simpa [term] using dirichlet_X_pow 1 s
  have h₂ : node 36 6 ^ 2 = 1 := by
    rw [node, ← term_pow, show 6 ^ 2 = 36 by decide, term_mode (by decide)]
  constructor
  · intro j
    rw [removable_iff (by decide), dirichlet_sub, hX, dirichlet_X_pow,
      ← zero_add (↑(2 * j) : ℤ),
      term_mode_add, pow_mul, h₂, one_pow, mul_one]
    simp [term, mode]
  · apply simple_pole (by decide)
    rw [dirichlet_sub, hX, dirichlet_X_pow, sub_ne_zero]
    intro he
    have h : node 36 1 = node 36 6 := by simpa [node, term] using he
    have hg : Good 36 1 := (good_thirty_six _).mpr (by decide)
    exact (by decide : (1 : ℕ) ≠ 6) ((good_iff_injOn (by decide : 2 ≤ 36) one_pos).mp hg
      (show ¬36 ∣ 1 by decide) (show ¬36 ∣ 6 by decide) (by simpa only [pow_one] using h))

open Filter MeasureTheory TDCSG TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.OrbitMeter TDCSG.Walls.StarModel TDCSG.Walls.PatchFrequency
open TDCSG.Physics.DiffuseWindow TDCSG.Physics.LensProjector

/-- Conditioning on an occupied anchor gives unit total mass. -/
theorem anchor_mass {r : ℝ} (hr : criticalRadius 5 < r) :
    (∫ x : ℂ, value r x 0 / volume.real (closedSublevel r)) = 1 := by
  simp only [integral_div, value, integral_sub_left_eq_self, integral_window,
    div_self (area_pos hr).ne']

/-- For this particular density the limiting pair fraction equals a joint area reading. -/
theorem pair_read (r : ℝ) (a : Label) :
    frequency r {0, a} =
      read (fun _ : Unit ↦ r) (fun _ x ↦ value r x 0 / volume.real (closedSublevel r)) 0
        (2 * proj a) := by
  rw [frequency, ← integral_indicator_one isClosed_body.measurableSet,
    ← integral_sub_left_eq_self _ volume (0 : ℂ), TDCSG.Physics.LensProjector.read,
      Fintype.sum_unique]
  simp only [smul_eq_mul, ← mul_div_assoc, integral_div]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  have he : 0 - x ∈ body r {0, a} ↔
      0 - x ∈ closedSublevel r ∧ 2 * proj a - x ∈ closedSublevel r := by
    simp only [body, mem_ofPred_eq, forall_mem_insert, forall_mem_singleton, map_zero, mul_zero,
      add_zero, show 0 - x + 2 * proj a = 2 * proj a - x by ring]
    rfl
  by_cases h : 0 - x ∈ closedSublevel r <;> by_cases ha : 2 * proj a - x ∈ closedSublevel r <;>
    simp only [value, TDCSG.Physics.DiffuseWindow.window, indicator, he, h, ha] <;> simp

/-- Every eligible chart estimates the same reading, uniformly over crop centres. -/
theorem uniform_pair_read {r ε : ℝ} (hr : criticalRadius 5 < r) {a : Label}
    (ha : weight a = 0) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, ∀ x, seedThreshold 5 x ≤ r → ∀ i z,
      |rate (sample x i r) {0, a} z H -
        read (fun _ : Unit ↦ r) (fun _ t ↦ value r t 0 / volume.real (closedSublevel r)) 0
          (2 * proj a)| < ε := by
  rw [← pair_read]
  refine uniform_patch_frequency hr ((finite_singleton _).insert _) (mem_insert ..) ?_ hε
  simp [ha]

#print axioms good_iff_below_base
#print axioms good_thirty_six
#print axioms decode_small_heads
#print axioms missed_pole
#print axioms anchor_mass
#print axioms pair_read
#print axioms uniform_pair_read

end CorrelationSynthesisReview

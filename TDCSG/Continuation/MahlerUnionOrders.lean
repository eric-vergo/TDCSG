/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MahlerUnionClass
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Cyclotomic factors detected by progressions of Mahler residues
-/

@[expose] public section

open Polynomial Set

noncomputable section

namespace TDCSG.Continuation.Mahler.Poles.Stride

variable {a h D d k m : ℕ} {M : Finset (ℕ × ℕ)} {p : ℚ[X]}

/-- Period of the phase of the smaller base along a row of stride `d`. -/
def phasePeriod (h d : ℕ) := h / h.gcd d

/-- All orders of the sampled roots of unity for rows `(offset, stride)`. -/
def phaseOrders (h : ℕ) (M : Finset (ℕ × ℕ)) : Finset ℕ :=
  M.biUnion fun s ↦ (Finset.range (phasePeriod h s.2)).image fun i ↦
    h / h.gcd (s.1 + s.2 * i)

/-- Count a full Galois orbit once for each order sampled. -/
def coverage (h : ℕ) (M : Finset (ℕ × ℕ)) : ℕ :=
  ∑ n ∈ phaseOrders h M, Nat.totient n

/-- The least monic rational polynomial vanishing at all sampled phases. -/
def phasePoly (h : ℕ) (M : Finset (ℕ × ℕ)) : ℚ[X] :=
  ∏ n ∈ phaseOrders h M, cyclotomic n ℚ

theorem degree_phasePoly (h : ℕ) (M : Finset (ℕ × ℕ)) :
    (phasePoly h M).natDegree = coverage h M := by
  rw [phasePoly, natDegree_prod _ _ (fun i _ ↦ cyclotomic_ne_zero i ℚ)]
  simp only [natDegree_cyclotomic, coverage]

theorem phasePeriod_pos (hh : 0 < h) (d : ℕ) : 0 < phasePeriod h d :=
  Nat.div_pos (Nat.le_of_dvd hh (Nat.gcd_dvd_left h d)) (Nat.gcd_pos_of_pos_left d hh)

theorem phasePeriod_mul (h d : ℕ) : d * phasePeriod h d = h * (d / h.gcd d) := by
  unfold phasePeriod
  rw [← Nat.mul_div_assoc d (Nat.gcd_dvd_left h d), mul_comm d h,
    Nat.mul_div_assoc h (Nat.gcd_dvd_right h d)]

private theorem primitive_node (ha : 2 ≤ a) (hh : 0 < h) :
    IsPrimitiveRoot (node (a ^ h) a) h := by
  have hb := power_base ha hh
  refine (IsPrimitiveRoot.iff hh).mpr ⟨?_, ?_⟩
  · rw [node, ← term_pow, term_mode hb]
  intro l hl hlh he
  have hi := node_injOn hb (S := {1, a ^ l}) (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro n (rfl | rfl)
    · exact Nat.not_dvd_of_pos_of_lt one_pos hb
    · exact Nat.not_dvd_of_pos_of_lt (by positivity) (Nat.pow_lt_pow_right ha hlh))
  apply (one_lt_pow₀ (show 1 < a from ha) hl.ne').ne
  apply hi (by simp) (by simp)
  rw [node, node, term_pow, show term a _ ^ l = _ from he]
  simp [term]

theorem phase_minpoly (ha : 2 ≤ a) (hh : 0 < h) (k : ℕ) :
    cyclotomic (h / h.gcd k) ℚ = minpoly ℚ (term a (mode (a ^ h) k)) := by
  have he : term a (mode (a ^ h) k) = node (a ^ h) a ^ k := by
    simpa [term, mode] using term_mode_add (a ^ h) a 0 k
  rw [he]
  exact cyclotomic_eq_minpoly_rat ((primitive_node ha hh).pow_div_gcd k
    (Nat.gcd_pos_of_pos_left k hh).ne') (phasePeriod_pos hh k)

/-- A row of samples splits into constant-phase subprogressions. -/
theorem tests_phase (h : ℕ) {i N : ℕ} (hi : i < phasePeriod h d)
    (ht : Tests (a ^ h) d k p (phasePeriod h d * N)) :
    Tests (a ^ h) (h * (d / h.gcd d)) (k + d * i : ℕ) p N := by
  intro j hj
  have hl : i + phasePeriod h d * j < phasePeriod h d * N :=
    calc
      _ < phasePeriod h d * (j + 1) := by rw [mul_add, mul_one, add_comm i]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hj
  simpa only [← phasePeriod_mul, mul_add, ← mul_assoc, Nat.cast_add, add_assoc] using
    ht (i + phasePeriod h d * j) hl

/-- Test each row for a full block at every phase. -/
def MenuTests (a h D : ℕ) (M : Finset (ℕ × ℕ)) (p : ℚ[X]) : Prop :=
  ∀ s ∈ M, Tests (a ^ h) s.2 s.1 p (phasePeriod h s.2 * (D - D / a))

/-- The finite tests force divisibility by every observed cyclotomic factor. -/
theorem phasePoly_dvd (ha : 2 ≤ a) (hh : 0 < h)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2))
    (hp : p.coeff 0 = 0) (hD : p.natDegree ≤ D) (hm : m ∈ classHeads a D)
    (ht : MenuTests a h D M p) : phasePoly h M ∣ classPoly a h p m := by
  apply Finset.prod_dvd_of_coprime (fun _ _ _ _ hne ↦ cyclotomic.isCoprime_rat hne)
  intro n hn
  obtain ⟨s, hs, hn⟩ := Finset.mem_biUnion.mp hn
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
  rw [phase_minpoly ha hh]
  have hpos := Nat.div_pos (Nat.le_of_dvd (hd s hs).1 (Nat.gcd_dvd_right h s.2))
    (Nat.gcd_pos_of_pos_left s.2 hh)
  exact minpoly.dvd _ _ (classPoly_zero ha hh hpos (hd s hs).2 hp hD hm
    (tests_phase h (Finset.mem_range.mp hi) (ht s hs)))

/-- Evaluation at any point of any two-sided row vanishes on the product. -/
theorem phasePoly_eval (ha : 2 ≤ a) (hh : 0 < h) (hs : (k, d) ∈ M) (j : ℤ) :
    aeval (term a (mode (a ^ h) (k + ↑d * j))) (phasePoly h M) = 0 := by
  let w := phasePeriod h d
  have hw : 0 < (w : ℤ) := by exact_mod_cast phasePeriod_pos hh d
  let i := (j % w).toNat
  have hi : (i : ℤ) = j % w := Int.toNat_of_nonneg (Int.emod_nonneg j hw.ne')
  have hiw : i < w := by exact_mod_cast hi.trans_lt (Int.emod_lt_of_pos j hw)
  have he : (k : ℤ) + ↑d * j = ↑(k + d * i) + (h : ℤ) * (↑(d / h.gcd d) * (j / w)) := by
    calc
      _ = (k : ℤ) + ↑d * (i + ↑w * (j / w)) := by rw [hi, Int.emod_add_mul_ediv]
      _ = _ := by
        rw [mul_add, ← mul_assoc, ← Nat.cast_mul d w, phasePeriod_mul, Nat.cast_mul]
        push_cast
        ring
  rw [he, term_power_shift ha hh]
  apply aeval_eq_zero_of_dvd_aeval_eq_zero (p := cyclotomic (h / h.gcd (k + d * i)) ℚ)
  · exact Finset.dvd_prod_of_mem _ (Finset.mem_biUnion.mpr
      ⟨(k, d), hs, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hiw, rfl⟩⟩)
  · rw [phase_minpoly ha hh, minpoly.aeval]

/-- The exact kernel for every menu, even when it fails to separate the heads. -/
theorem menuTests_iff_dvd (ha : 2 ≤ a) (hh : 0 < h)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2))
    (hp : p.coeff 0 = 0) (hD : p.natDegree ≤ D) :
    MenuTests a h D M p ↔ ∀ m ∈ classHeads a D, phasePoly h M ∣ classPoly a h p m := by
  refine ⟨fun ht _ hm ↦ phasePoly_dvd ha hh hd hp hD hm ht, fun hf s hs j _ ↦ ?_⟩
  rw [removable_iff (power_base ha hh), dirichlet_grouped ha hh hp hD, Nat.cast_mul]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [aeval_eq_zero_of_dvd_aeval_eq_zero (hf m hm) (phasePoly_eval ha hh hs j), zero_mul]

end TDCSG.Continuation.Mahler.Poles.Stride

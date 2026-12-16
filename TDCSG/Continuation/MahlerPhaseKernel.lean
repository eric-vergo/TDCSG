/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MahlerPhaseBasic

/-!
# The kernel of real and complex Mahler sampling
-/

@[expose] public section

open Polynomial Set ComplexConjugate

noncomputable section

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase

variable {a b h D d k m : ℕ} {M : Finset (ℕ × ℕ)} {p q : ℂ[X]}

variable {realOnly : Bool} {i : ℕ}

/-- The phase at mode `i` of the smaller base. -/
def root (a h i : ℕ) := term a (mode (a ^ h) i)

theorem root_mod (ha : 2 ≤ a) (hh : 0 < h) (i : ℕ) :
    root a h (i % h) = root a h i := by
  have he := term_power_shift ha hh (i % h : ℕ) (↑(i / h))
  rwa [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, eq_comm] at he

theorem root_injOn (ha : 2 ≤ a) (hh : 0 < h) :
    InjOn (root a h) (Iio h) := by
  intro i hi j hj he
  have hi' : ¬ a ^ h ∣ a ^ i :=
    Nat.not_dvd_of_pos_of_lt (by positivity) (Nat.pow_lt_pow_right ha hi)
  have hj' : ¬ a ^ h ∣ a ^ j :=
    Nat.not_dvd_of_pos_of_lt (by positivity) (Nat.pow_lt_pow_right ha hj)
  have hi'' := node_injOn (power_base ha hh) (S := {a ^ i, a ^ j}) (by simp [hi', hj'])
  apply (pow_right_strictMono₀ (show 1 < a from ha)).injective
  apply hi'' (by simp) (by simp)
  have ht (k : ℕ) : root a h k = node (a ^ h) (a ^ k) := by
    rw [node, term_pow]
    simpa [term, mode, root, node] using term_mode_add (a ^ h) a 0 k
  rw [ht, ht] at he
  exact he

theorem root_conj (ha : 2 ≤ a) (hh : 0 < h) (hi : i < h) :
    root a h ((h - i) % h) = conj (root a h i) := by
  rw [root_mod ha hh, root, Nat.cast_sub hi.le, sub_eq_neg_add,
    ← mul_one (h : ℤ), term_power_shift ha hh]
  simp only [root, term, mode, ← Complex.exp_conj, map_neg, map_mul, map_div₀,
    Complex.conj_ofReal, Complex.conj_I, Int.cast_neg, Int.cast_natCast, map_natCast, map_ofNat,
    mul_neg, neg_mul]

theorem indices_lt (hh : 0 < h) (hi : i ∈ indices h M) : i < h := by
  obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hs
  exact Nat.mod_lt _ hh

theorem detected_lt (hh : 0 < h) (hi : i ∈ detected realOnly h M) : i < h := by
  cases realOnly
  · exact indices_lt hh hi
  rcases Finset.mem_union.mp hi with hi | hi
  · exact indices_lt hh hi
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hi
  exact Nat.mod_lt _ hh

theorem indices_subset (realOnly : Bool) (h : ℕ) (M : Finset (ℕ × ℕ)) :
    indices h M ⊆ detected realOnly h M := by
  cases realOnly
  · exact Finset.Subset.refl _
  · exact Finset.subset_union_left

/-- Even negative row indices only use the phases listed in the initial period. -/
theorem row_root (ha : 2 ≤ a) (hh : 0 < h) (hs : (k, d) ∈ M) (j : ℤ) :
    ∃ i ∈ indices h M, root a h i = term a (mode (a ^ h) (k + ↑d * j)) := by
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
  exact ⟨_, Finset.mem_biUnion.mpr ⟨(k, d), hs, Finset.mem_image.mpr
    ⟨i, Finset.mem_range.mpr hiw, rfl⟩⟩, root_mod ha hh _⟩

private theorem node_power (a : ℕ) (hh : 0 < h) (m : ℕ) :
    node (a ^ h) m ^ h = node a m := by
  simp only [node, term, mode, Int.cast_one, mul_one, ← Complex.exp_nat_mul, Nat.cast_pow,
    Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  field_simp [show (h : ℂ) ≠ 0 by exact_mod_cast hh.ne']

/-- A finite block from one progression recovers a value of each class polynomial. -/
private theorem block_zero (ha : 2 ≤ a) (hh : 0 < h) (hd : 0 < d) (hg : Good a d)
    (hp : p.coeff 0 = 0) (hD : p.natDegree ≤ D) (hm : m ∈ classHeads a D)
    (ht : ∀ j < D - D / a, sample (a ^ h) p (k + ↑(h * d * j)) = 0) :
    (block a h p m).eval (term a (mode (a ^ h) k)) = 0 := by
  let S := classHeads a D
  let v := fun n ↦ node a n ^ d
  have hi : InjOn v S := ((good_iff_injOn ha hd).mp hg).mono fun _ hn ↦
    (Finset.mem_filter.mp hn).2
  let q := Lagrange.basis S v m
  have hq : q.natDegree < S.card := by
    unfold q
    rw [Lagrange.natDegree_basis hi hm]
    exact Nat.pred_lt (Finset.card_ne_zero_of_mem hm)
  have hz (j : ℕ) (hj : j ∈ Finset.range S.card) :
      ∑ n ∈ S, (block a h p n).eval (term a (mode (a ^ h) k)) *
        term n (mode (a ^ h) k) * v n ^ j = 0 := by
    have he := ht j
      ((Finset.mem_range.mp hj).trans_eq (card_classHeads a D))
    rw [sample_grouped ha hh hp hD, div_eq_zero_iff, or_iff_left (log_ne_zero (power_base ha hh)),
      mul_assoc, Nat.cast_mul, term_power_shift ha hh] at he
    refine Eq.trans (Finset.sum_congr rfl fun n _ ↦ ?_) he
    rw [← Nat.cast_mul, term_mode_add, pow_mul, node_power a hh, pow_mul, mul_assoc]
  have he : ∑ n ∈ S, (block a h p n).eval (term a (mode (a ^ h) k)) *
      term n (mode (a ^ h) k) * q.eval (v n) = 0 := by
    simp_rw [eval_eq_sum_range' hq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [← mul_zero (q.coeff j), ← hz j hj, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  unfold q at he
  rw [Finset.sum_eq_single_of_mem m hm, Lagrange.eval_basis_self hi hm, mul_one] at he
  · exact (mul_eq_zero.mp he).resolve_right (term_ne_zero _ _)
  · intro n hn hne
    rw [Lagrange.eval_basis_of_ne (v := v) hne.symm hn, mul_zero]

private theorem indices_zero (ha : 2 ≤ a) (hh : 0 < h)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2))
    (hp : p.coeff 0 = 0) (hD : p.natDegree ≤ D) (hm : m ∈ classHeads a D)
    (ht : Tests a h D M p) (hi : i ∈ indices h M) :
    (block a h p m).eval (root a h i) = 0 := by
  obtain ⟨s, hs, hn⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨i, hiRange, rfl⟩ := Finset.mem_image.mp hn
  rw [root_mod ha hh]
  have hpos := Nat.div_pos (Nat.le_of_dvd (hd s hs).1 (Nat.gcd_dvd_right h s.2))
    (Nat.gcd_pos_of_pos_left s.2 hh)
  apply block_zero ha hh hpos (hd s hs).2 hp hD hm
  intro j hj
  have hl : i + phasePeriod h s.2 * j < phasePeriod h s.2 * (D - D / a) := by
    have hi' := Finset.mem_range.mp hiRange
    calc
      _ < phasePeriod h s.2 * (j + 1) := by rw [mul_add, mul_one, add_comm i]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hj
  simpa only [← phasePeriod_mul, mul_add, ← mul_assoc, Nat.cast_add, add_assoc] using
    ht s hs (i + phasePeriod h s.2 * j) hl

theorem block_conj (hr : Allowed true p) (a h m : ℕ) :
    (block a h p m).map (conj : ℂ →+* ℂ) = block a h p m := by
  ext n
  simp [coeff_map, coeff_block, total, apply_ite (conj : ℂ →+* ℂ), hr rfl]

/-- The kernel consists precisely of blocks vanishing at every detected phase. -/
theorem tests_iff_eval (ha : 2 ≤ a) (hh : 0 < h)
    (hd : ∀ s ∈ M, 0 < s.2 ∧ Good a (s.2 / h.gcd s.2))
    (hr : Allowed realOnly p) (hp : p.coeff 0 = 0) (hD : p.natDegree ≤ D) :
    Tests a h D M p ↔ ∀ m ∈ classHeads a D, ∀ i ∈ detected realOnly h M,
      (block a h p m).eval (root a h i) = 0 := by
  constructor
  · intro ht m hm i hi
    have he := fun {j} (hj : j ∈ indices h M) ↦ indices_zero ha hh hd hp hD hm ht hj
    cases realOnly
    · exact he hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact he hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    rw [root_conj ha hh (indices_lt hh hj), ← block_conj hr, eval_map_apply, he hj, map_zero]
  · intro ht s hs j _
    obtain ⟨i, hi, he⟩ := row_root ha hh hs j
    rw [sample_grouped ha hh hp hD, Nat.cast_mul, ← he]
    rw [Finset.sum_eq_zero, zero_div]
    intro m hm
    rw [ht m hm i (indices_subset realOnly h M hi), zero_mul]

end TDCSG.Continuation.Mahler.Poles.Stride.Phase

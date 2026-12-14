/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SpinReferencePath

/-!
# Converse by averaging two equatorial inputs over the ten lifts

Fourier orthogonality removes interference between different total
charges. Within a charge, the sum of the two scores only needs the unit
norms of the decoder columns. No restriction to covariant channels is used.
-/

@[expose] public noncomputable section

open TDCSG.CriticalRadius TDCSG.Family TDCSG.Supercritical
open scoped ComplexConjugate

namespace TDCSG.SpinDoublet.Reference

open GoldenBridge

variable {m : ℕ}

private theorem character_sum (j k : Charge) :
    ∑ i : Charge, (η ^ i.val) ^ j.val * conj ((η ^ i.val) ^ k.val) =
      if j = k then 10 else 0 := by
  let z := η ^ j.val * conj (η ^ k.val)
  have h (i : Charge) :
      (η ^ i.val) ^ j.val * conj ((η ^ i.val) ^ k.val) = z ^ i.val := by
    rw [pow_right_comm, pow_right_comm η i.val k.val]
    simp [z, mul_pow]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ z ^ i) 10]
  split
  next h =>
    have hz : z = 1 := by simp [z, h, -map_pow, Complex.mul_conj', norm_pow, norm_η]
    simp [hz]
  next h =>
    have hz : z ≠ 1 := by
      intro he
      have hh : IsPrimitiveRoot η 10 := by
        simpa only [η, Nat.cast_ofNat] using Complex.isPrimitiveRoot_exp 10 (by decide)
      apply h
      apply Fin.ext
      apply hh.pow_inj j.isLt k.isLt
      exact mul_right_cancel₀
        (show conj (η ^ k.val) ≠ 0 by
          have hn : η ≠ 0 := norm_ne_zero_iff.mp (by simp [norm_η])
          simp [hn]) (he.trans (by simp [-map_pow, Complex.mul_conj', norm_pow, norm_η]))
    have hp : z ^ 10 = 1 := by
      unfold z
      rw [mul_pow, ← map_pow, pow_right_comm, pow_right_comm η k.val 10,
        η_pow_ten, one_pow, one_pow, map_one, one_mul]
    rw [geom_sum_eq hz, hp, sub_self, zero_div]

private theorem parseval (f : Charge → ℂ) :
    ∑ i : Charge, Complex.normSq (∑ j : Charge, (η ^ i.val) ^ j.val * f j) =
      10 * ∑ j, Complex.normSq (f j) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ofNat, ← Complex.mul_conj,
    map_sum, map_mul, Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  have h (i k : Charge) :
      (η ^ i.val) ^ j.val * f j * (conj ((η ^ i.val) ^ k.val) * conj (f k)) =
        (η ^ i.val) ^ j.val * conj ((η ^ i.val) ^ k.val) * (f j * conj (f k)) := by ring
  simp only [h, ← Finset.sum_mul, character_sum]
  simp [ite_mul]

private theorem sum_score (A : Profile m) (D : Decoder) (v : SpinFiber) :
    ∑ i : Charge, score A D (η ^ i.val) v =
      10 * ∑ j, ∑ e, Complex.normSq (project A D v e j) := by
  unfold score
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j e ↦ Complex.normSq (project A D v e j)),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ parseval (project A D v e)

private def c : ℂ := (1 + Complex.I) / 2

private def plus : SpinFiber := ![c, c]
private def minus : SpinFiber := ![c, -c]

private theorem norm_c : Complex.normSq c = 1 / 2 := by
  norm_num [c, Complex.normSq_apply, Complex.div_re, Complex.div_im]

private theorem project_pair (A : Profile m) (D : Decoder) (j : Charge) (e : Fin D.n) :
    Complex.normSq (project A D plus e j) + Complex.normSq (project A D minus e j) =
      (Complex.normSq (A.a j * D.col 0 j e 0 + A.a (j + 1) * D.col 1 j e 1) +
       Complex.normSq (A.a j * D.col 0 j e 1 + A.a (j + 1) * D.col 1 j e 0)) / 2 := by
  let x := A.a j * D.col 0 j e 0 + A.a (j + 1) * D.col 1 j e 1
  let y := A.a j * D.col 0 j e 1 + A.a (j + 1) * D.col 1 j e 0
  have hp : project A D plus e j = c * conj c * (x + y) := by
    simp [project, plus, x, y]
    ring
  have hn : project A D minus e j = c * conj c * (x - y) := by
    simp [project, minus, x, y]
    ring
  rw [hp, hn, map_mul, map_mul _ _ (x - y), Complex.mul_conj, Complex.normSq_ofReal,
    norm_c, Complex.normSq_add x y, Complex.normSq_sub x y]
  change _ = (Complex.normSq x + Complex.normSq y) / 2
  ring

private theorem weighted (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℂ) :
    Complex.normSq (a * x + b * y) ≤
      (a + b) * (a * Complex.normSq x + b * Complex.normSq y) := by
  have h := mul_nonneg (mul_nonneg ha hb) (Complex.normSq_nonneg (x - y))
  rw [Complex.normSq_sub] at h
  have he : a * x * conj (b * y) = (a : ℂ) * (b * (x * conj y)) := by
    rw [map_mul, Complex.conj_ofReal]
    ring
  rw [Complex.normSq_add, he, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    map_mul, map_mul, Complex.normSq_ofReal, Complex.normSq_ofReal]
  linarith

private theorem column (D : Decoder) (b : Fin 2) (j : Charge) :
    ∑ e, (Complex.normSq (D.col b j e 0) + Complex.normSq (D.col b j e 1)) = 1 := by
  apply Complex.ofReal_injective
  simpa [Fin.sum_univ_two, Complex.mul_conj, Complex.ofReal_sum] using D.gram b j b j

private theorem sector (A : Profile m) (D : Decoder) (j : Charge) :
    ∑ e, Complex.normSq (project A D plus e j) +
      ∑ e, Complex.normSq (project A D minus e j) ≤ (A.a j + A.a (j + 1)) ^ 2 / 2 := by
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ e, (A.a j + A.a (j + 1)) *
        (A.a j * (Complex.normSq (D.col 0 j e 0) + Complex.normSq (D.col 0 j e 1)) +
         A.a (j + 1) * (Complex.normSq (D.col 1 j e 0) + Complex.normSq (D.col 1 j e 1))) / 2 := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      rw [project_pair]
      have h := weighted _ _ (A.nonneg j) (A.nonneg (j + 1))
      linarith [h (D.col 0 j e 0) (D.col 1 j e 1), h (D.col 0 j e 1) (D.col 1 j e 0)]
    _ = _ := by
      rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, column, column]
      ring

private theorem average_bound (A : Profile m) (D : Decoder) :
    ∑ i : Charge, (score A D (η ^ i.val) plus + score A D (η ^ i.val) minus) ≤
      10 * (1 + A.overlap) := by
  rw [Finset.sum_add_distrib, sum_score, sum_score]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ sector A D j
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, add_sq, mul_assoc (2 : ℝ),
    ← Finset.mul_sum, A.unit, A.shift_unit] at hs
  unfold Profile.overlap
  linarith

private theorem test_pair (f : Charge → SpinFiber → ℝ) {b : ℝ}
    (h : ∀ (i : Charge) (v : SpinFiber), IsPure v → b ≤ f i v) :
    20 * b ≤ ∑ i, (f i plus + f i minus) := by
  have hp : IsPure plus := by norm_num [IsPure, plus, Fin.sum_univ_two, norm_c]
  have hm : IsPure minus := by norm_num [IsPure, minus, Fin.sum_univ_two, norm_c]
  have ht := Finset.sum_le_sum (s := Finset.univ)
    fun i _ ↦ add_le_add (h i plus hp) (h i minus hm)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at ht
  norm_num at ht
  linarith

/-- If the same decoder works on each slope, its guarantee is bounded
by the cyclic overlap of the given reference. -/
theorem score_bound (A : Profile m) (D : Decoder) {b : ℝ}
    (h : ∀ (i : Charge) (v : SpinFiber), IsPure v → b ≤ score A D (η ^ i.val) v) :
    b ≤ (1 + A.overlap) / 2 := by
  have ht := test_pair (fun i ↦ score A D (η ^ i.val)) h
  linarith [average_bound A D]

/-- The probes are common to all pure references. A finite ensemble gains
nothing even if its preparation label is supplied to the decoder. -/
theorem ensemble_bound {n : ℕ} (q : Fin n → ℝ) (hq : ∀ t, 0 ≤ q t) (hu : ∑ t, q t = 1)
    (A : Fin n → Profile m) (D : Fin n → Decoder) {b : ℝ}
    (h : ∀ (i : Charge) (v : SpinFiber), IsPure v →
      b ≤ ∑ t, q t * score (A t) (D t) (η ^ i.val) v) :
    b ≤ (1 + optimum m) / 2 := by
  have ht := test_pair (fun i v ↦ ∑ t, q t * score (A t) (D t) (η ^ i.val) v) h
  simp only [← Finset.sum_add_distrib, ← mul_add] at ht
  rw [Finset.sum_comm] at ht
  have hub : 20 * b ≤ ∑ t, q t * (10 * (1 + optimum m)) := by
    refine ht.trans (Finset.sum_le_sum fun t _ ↦ ?_)
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hq t)
    linarith [average_bound (A t) (D t), (A t).overlap_le_optimum]
  rw [← Finset.sum_mul, hu] at hub
  linarith

end TDCSG.SpinDoublet.Reference

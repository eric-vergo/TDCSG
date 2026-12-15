/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarExceptionalOrbit
import TDCSG.Walls.Observer
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.Rat.Lemmas

/-!
# An exact arithmetic sieve for the radius-four contacts

The component of a field vector perpendicular to a half-chord gives
a square in the real subfield after division by a fixed imaginary
generator. Taking its quadratic norm yields a test over the integers.
-/

public section

open Set Metric
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open scoped goldenRatio ComplexConjugate

namespace TDCSG.Walls.StarModel.Four

variable {z : ℂ} {a : Label}

private theorem real_part (hz : z ∈ cyclotomicField 5) :
    ∃ c d : ℚ, z.re = c + d * φ := by
  have hm : 2 * z - 1 ∈ cyclotomicField 5 := sub_mem (mul_mem (ofNat_mem _ _) hz) (one_mem _)
  obtain ⟨n, hn, -, b, hb, he⟩ := (Exterior.mem_cyclotomicField_iff_denominator _).mp hm
  rw [show (2 * z - 1 + 1) / 2 = z by ring] at he
  have hr := congrArg Complex.re he
  rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    re_proj b hb] at hr
  refine ⟨(2 * (b 0 : ℚ) - b 1 - b 4) / (2 * n),
    ((b 0 : ℚ) + 2 * (b 1 + (b 4 : ℚ))) / (2 * n), ?_⟩
  push_cast
  field_simp
  linear_combination 4 * hr

private theorem norm_imaginary_generator : ‖zeta - conj zeta‖ ^ 2 = 2 + φ := by
  have h := Complex.sq_norm zeta
  rw [norm_zeta, Complex.normSq_apply, re_zeta] at h
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im]
  nlinarith [Real.goldenRatio_sq]

private theorem perpendicular (hz : z ∈ cyclotomicField 5) (h₀ : ‖z‖ = 4)
    (h₁ : ‖z - 2 * proj a‖ = 4) :
    ∃ c d : ℚ, (c + d * φ) ^ 2 * (2 + φ) =
      ‖proj a‖ ^ 2 * (16 - ‖proj a‖ ^ 2) := by
  let u := (z - proj a) * conj (proj a)
  let δ := zeta - conj zeta
  have hne : δ ≠ 0 := by
    have hδ : ‖δ‖ ^ 2 = 2 + φ := norm_imaginary_generator
    intro h
    rw [h, norm_zero] at hδ
    linarith [Real.goldenRatio_pos]
  have hu : conj u = -u := by
    have h := Complex.mul_conj' (z - 2 * proj a)
    have h' := Complex.mul_conj' z
    rw [h₀] at h'
    rw [h₁, map_sub, map_mul, map_ofNat] at h
    dsimp [u]
    rw [map_mul, map_sub, starRingEnd_self_apply]
    linear_combination (h' - h) / 2
  have hδ : conj δ = -δ := by simp [δ]
  have he : ((u / δ).re : ℂ) = u / δ := Complex.conj_eq_iff_re.mp (by
    rw [map_div₀, hu, hδ, neg_div_neg_eq])
  have hk := Exterior.proj_mem_cyclotomicField a
  have hζ : zeta ∈ cyclotomicField 5 := by
    simpa [dir] using Exterior.proj_mem_cyclotomicField (basis 1)
  have hq : u / δ ∈ cyclotomicField 5 := (cyclotomicField 5).div_mem
    (mul_mem (sub_mem hz hk) (conj_mem_cyclotomicField hk))
    (sub_mem hζ (conj_mem_cyclotomicField hζ))
  obtain ⟨c, d, hcd⟩ := real_part hq
  have ht := parallelogram_law_with_norm ℝ (z - proj a) (proj a)
  rw [sub_add_cancel, sub_sub, ← two_mul, h₀, h₁] at ht
  refine ⟨c, d, ?_⟩
  calc
    _ = ‖((u / δ).re : ℂ) * δ‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hcd,
        show ‖δ‖ ^ 2 = 2 + φ from norm_imaginary_generator]
    _ = _ := by
      rw [he, div_mul_cancel₀ _ hne]
      dsimp [u]
      rw [norm_mul, mul_pow, Complex.norm_conj]
      linear_combination -‖proj a‖ ^ 2 / 2 * ht

private theorem conjugate_square (A B c d : ℚ)
    (h : (c + d * φ) ^ 2 * (2 + φ) = (A + B * φ) * (16 - (A + B * φ))) :
    (c + d * ψ) ^ 2 * (2 + ψ) = (A + B * ψ) * (16 - (A + B * ψ)) := by
  let p := 2 * c ^ 2 + 2 * c * d + 3 * d ^ 2 - 16 * A + A ^ 2 + B ^ 2
  let q := c ^ 2 + 6 * c * d + 4 * d ^ 2 - 16 * B + 2 * A * B + B ^ 2
  have hp : (p : ℝ) + q * φ = 0 := by
    dsimp [p, q]
    push_cast
    linear_combination h - (2 * c * d + 3 * d ^ 2 + B ^ 2 + d ^ 2 * φ) * Real.goldenRatio_sq
  have hq : (q : ℝ) = 0 := by
    by_contra hn
    apply Real.goldenRatio_irrational.ne_rat (-p / q)
    rw [Rat.cast_div, Rat.cast_neg, eq_div_iff hn]
    linarith
  have hp' : (p : ℝ) + q * ψ = 0 := by rw [hq, zero_mul, add_zero] at hp ⊢; exact hp
  dsimp [p, q] at hp'
  push_cast at hp'
  linear_combination hp' + (2 * c * d + 3 * d ^ 2 + B ^ 2 + d ^ 2 * ψ) * Real.goldenConj_sq

private def radical (A B : ℤ) : ℤ :=
  5 * (A * A + A * B - B * B) * ((16 - A) * (16 - A) - (16 - A) * B - B * B)

private theorem norm_product (c d : ℝ) :
    (c + d * φ) * (c + d * ψ) = c * c + c * d - d * d := by
  linear_combination c * d * Real.goldenRatio_add_goldenConj +
    d ^ 2 * Real.goldenRatio_mul_goldenConj

private theorem square_test (hz : z ∈ cyclotomicField 5) (h₀ : ‖z‖ = 4)
    (h₁ : ‖z - 2 * proj a‖ = 4) {A B : ℤ} (he : ‖proj a‖ ^ 2 = A + B * φ) :
    Int.sqrt (radical A B) * Int.sqrt (radical A B) = radical A B := by
  obtain ⟨c, d, h⟩ := perpendicular hz h₀ h₁
  rw [he] at h
  have h' := conjugate_square A B c d (by simpa using h)
  push_cast at h'
  have h₂ : (2 + φ) * (2 + ψ) = 5 := by
    norm_num [show (2 + φ) * (2 + ψ) = 2 * 2 + 2 - 1 by simpa using norm_product 2 1]
  have h₃ : ((16 : ℝ) - (A + B * φ)) * (16 - (A + B * ψ)) =
      (16 - A) * (16 - A) - (16 - A) * B - B * B := by
    convert norm_product (16 - A) (-B) using 1 <;> ring
  have h₄ : ((radical A B : ℤ) : ℝ) = (5 * (c * c + c * d - d * d : ℚ) : ℚ) *
      ((5 * (c * c + c * d - d * d : ℚ) : ℚ) : ℝ) := by
    unfold radical
    push_cast
    rw [← norm_product, ← h₃, ← norm_product]
    linear_combination -5 * ((A + B * ψ) * (16 - (A + B * ψ))) * h -
      5 * (c + d * φ) ^ 2 * (2 + φ) * h' + 5 * (c + d * φ) ^ 2 * (c + d * ψ) ^ 2 * h₂
  have hs : IsSquare (radical A B : ℤ) := Rat.isSquare_intCast_iff.mp
    ⟨5 * (c * c + c * d - d * d), by exact_mod_cast h₄⟩
  obtain ⟨b, hb⟩ := hs
  exact (Int.exists_mul_self _).mp ⟨b, hb.symm⟩

private def adj (a b c d e : ℤ) := a * b + b * c + c * d + d * e + e * a
private def total (a b c d e : ℤ) := a * a + b * b + c * c + d * d + e * e

private theorem coordinates (a : Label) :
    let t := total (a 0) (a 1) (a 2) (a 3) (a 4)
    let u := adj (a 0) (a 1) (a 2) (a 3) (a 4)
    let v := adj (a 0) (a 2) (a 4) (a 1) (a 3)
    ‖proj a‖ ^ 2 = (t - u : ℤ) + (u - v : ℤ) * φ := by
  have h (k : Fin 5) : (dir k).re =
      if k = 0 then 1 else if k = 1 ∨ k = 4 then (φ - 1) / 2 else -φ / 2 := by
    fin_cases k
    · simp
    · simpa [dir] using re_zeta
    · exact re_zeta_sq
    · exact re_zeta_pow_three
    · exact re_zeta_pow_four
  have he := congrArg Complex.re (Complex.mul_conj' (proj a))
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at he
  rw [← he, proj_apply, map_sum, Finset.sum_mul]
  have prod (i j : Fin 5) : (a i : ℂ) * dir i * (a j * conj (dir j)) =
      (a i : ℂ) * a j * dir (i - j) := by rw [mul_mul_mul_comm, dir_mul_conj_dir]
  simp only [Finset.mul_sum, map_mul, map_intCast, prod, Complex.re_sum, Complex.mul_re,
    Complex.intCast_re,
    Complex.intCast_im, Complex.mul_im, zero_mul, mul_zero, add_zero, sub_zero, h]
  simp +decide only [Fin.sum_univ_five, adj, total, ite_true, ite_false]
  push_cast
  ring

private def sub3 (n : Fin 7) : ℤ := n.val - (3 : ℤ)

private def crosses (a : Label) (i j : Fin 5) : Prop :=
  (∀ k, a k = 2 * (basis i k - basis j k)) ∨ (∀ k, a k = 1 - 2 * (basis i k + basis j k))

private instance (a : Label) (i j : Fin 5) : Decidable (crosses a i j) := by
  unfold crosses
  infer_instance

private theorem sieve : ∀ (w : Fin 2) (i j k l : Fin 7),
    let a := sub3 i
    let b := sub3 j
    let c := sub3 k
    let d := sub3 l
    let e := (w.val : ℤ) - a - b - c - d
    let t := total a b c d e
    let u := adj a b c d e
    let v := adj a c e b d
    let r := radical (t - u) (u - v)
    t ≤ 13 → t ≠ 0 → Int.sqrt r * Int.sqrt r = r →
      ∃ i j : Fin 5, crosses ![a, b, c, d, e] i j := by
  decide +kernel

private theorem encode {a : Label} (ht : ∑ i, (a i) ^ 2 ≤ 13) (i : Fin 5) :
    ∃ j : Fin 7, sub3 j = a i := by
  have h : (a i) ^ 2 ≤ 13 :=
    (Finset.single_le_sum (f := fun k ↦ (a k) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)).trans ht
  have hl : -3 ≤ a i := by
    by_contra! hn
    nlinarith [show a i ≤ -4 by omega]
  have hu : a i ≤ 3 := by
    by_contra! hn
    nlinarith [show 4 ≤ a i by omega]
  exact ⟨⟨(a i + 3).toNat, by omega⟩, by simp only [sub3]; omega⟩

private theorem square_sum (a : Label) :
    ((weight a) ^ 2 : ℤ) + 2 * (‖proj a‖ ^ 2 + ‖internal a‖ ^ 2) =
      5 * ((∑ i, (a i) ^ 2 : ℤ) : ℝ) := by
  push_cast
  exact parseval_five a

private theorem shape (hz : z ∈ cyclotomicField 5) (h₀ : ‖z‖ = 4)
    (h₁ : ‖z - 2 * proj a‖ = 4) (hw : weight a = 0 ∨ weight a = 1)
    (hn : proj a ≠ 0) :
    ∃ i j : Fin 5, proj a = 2 * (dir i - dir j) ∨ proj a = -2 * (dir i + dir j) := by
  have hs : ConjugateRadius 4 4 := by simpa using conjugateRadius_natCast 4
  obtain ⟨hp, hi⟩ := hs.chord hz h₀ h₁
  have ht : ∑ i, (a i) ^ 2 ≤ 13 := by
    have h := square_sum a
    have hw' : ((weight a) ^ 2 : ℤ) ≤ 1 := by rcases hw with h | h <;> norm_num [h]
    have hu : ((∑ i, (a i) ^ 2 : ℤ) : ℝ) ≤ 13 := by
      nlinarith [norm_nonneg (proj a), norm_nonneg (internal a),
        show (((weight a) ^ 2 : ℤ) : ℝ) ≤ 1 by exact_mod_cast hw']
    exact_mod_cast hu
  have ht' : ∑ i, (a i) ^ 2 ≠ 0 := by
    intro he
    have h := square_sum a
    rw [he, Int.cast_zero] at h
    push_cast at h
    nlinarith [sq_nonneg (‖internal a‖), sq_nonneg ((weight a : ℤ) : ℝ),
      sq_pos_of_pos (norm_pos_iff.mpr hn)]
  obtain ⟨w, hw'⟩ : ∃ w : Fin 2, (w.val : ℤ) = weight a := by
    rcases hw with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  obtain ⟨i, hi⟩ := encode ht 0
  obtain ⟨j, hj⟩ := encode ht 1
  obtain ⟨k, hk⟩ := encode ht 2
  obtain ⟨l, hl⟩ := encode ht 3
  have he := sieve w i j k l
  have hb : weight a - a 0 - a 1 - a 2 - a 3 = a 4 := by
    rw [weight_apply, Fin.sum_univ_five]
    ring
  have ha : ![a 0, a 1, a 2, a 3, a 4] = a := by ext m; fin_cases m <;> rfl
  simp only [hi, hj, hk, hl, hw', hb, ha] at he
  rw [Fin.sum_univ_five] at ht ht'
  simp only [sq] at ht ht'
  obtain ⟨i, j, h | h⟩ := he ht ht' (square_test hz h₀ h₁ (coordinates a))
  · have hm : a = (2 : ℤ) • (basis i - basis j) := by
      ext m
      simpa only [Pi.smul_apply, Pi.sub_apply, Int.zsmul_eq_mul] using h m
    refine ⟨i, j, Or.inl ?_⟩
    rw [hm, map_zsmul, map_sub, proj_basis, proj_basis, zsmul_eq_mul]
    norm_num
  · have hm : a = (fun _ ↦ 1 : Label) - (2 : ℤ) • (basis i + basis j) := by
      ext m
      simpa only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Int.zsmul_eq_mul] using h m
    have hz : proj (fun _ ↦ 1 : Label) = 0 := by
      simp only [proj_apply, Int.cast_one, one_mul, dir]
      rw [Fin.sum_univ_eq_sum_range, isPrimitiveRoot_zeta.geom_sum_eq_zero (by decide)]
    refine ⟨i, j, Or.inr ?_⟩
    rw [hm, map_sub, map_zsmul, hz, map_add, proj_basis, proj_basis, zsmul_eq_mul]
    norm_num

private theorem ends {u v : ℂ} (hu : ‖u‖ = 4) (hv : ‖v‖ = 4) (hn : u + v ≠ 0)
    (hz : ‖z‖ = 4) (he : ‖z - (u + v)‖ = 4) : z = u ∨ z = v := by
  have h (x : ℂ) (hx : ‖x‖ = 4) : x * conj x = 16 := by
    rw [Complex.mul_conj', hx]
    norm_num
  have h₀ := h _ he
  rw [map_sub, map_add] at h₀
  have heq : (z - u) * (z - v) * conj (u + v) = 0 := by
    rw [map_add]
    linear_combination -z * h₀ + v * h u hu + u * h v hv + (z - u - v) * h z hz
  have hne : conj (u + v) ≠ 0 := fun e ↦ hn (by
    simpa only [starRingEnd_self_apply, map_zero] using congrArg (conj : ℂ → ℂ) e)
  simpa only [mul_eq_zero, sub_eq_zero] using (mul_eq_zero.mp heq).resolve_right hne

/-- In the rotation field, a radius-four contact offset lies on one of
ten rays. The two projections alone give a larger set of candidates. -/
theorem contact_direction (hz : z ∈ contactOffsets 4 4) :
    ∃ i : Fin 5, z = 4 * dir i ∨ z = -4 * dir i := by
  obtain ⟨a, ⟨hw, hn, -⟩, ⟨h₀, h₁⟩, hk⟩ := mem_iUnion₂.mp hz
  rw [mem_sphere_zero_iff_norm] at h₀
  rw [mem_sphere, dist_eq_norm] at h₁
  obtain ⟨i, j, ha | ha⟩ := shape hk h₀ h₁ hw hn
  · have he : 2 * proj a = 4 * dir i + -4 * dir j := by rw [ha]; ring
    rw [he] at h₁
    rcases ends (by norm_num [norm_mul, norm_dir]) (by norm_num [norm_mul, norm_dir])
        (by rw [← he]; exact mul_ne_zero (by norm_num) hn) h₀ h₁ with h | h
    · exact ⟨i, Or.inl h⟩
    · exact ⟨j, Or.inr h⟩
  · have he : 2 * proj a = -4 * dir i + -4 * dir j := by rw [ha]; ring
    rw [he] at h₁
    rcases ends (by norm_num [norm_mul, norm_dir]) (by norm_num [norm_mul, norm_dir])
        (by rw [← he]; exact mul_ne_zero (by norm_num) hn) h₀ h₁ with h | h
    · exact ⟨i, Or.inr h⟩
    · exact ⟨j, Or.inr h⟩

private theorem sieve_two : ∀ i j k l : Fin 7,
    let a := sub3 i
    let b := sub3 j
    let c := sub3 k
    let d := sub3 l
    let e := (2 : ℤ) - a - b - c - d
    total a b c d e = 4 → adj a b c d e = 0 →
    ∃ m : Fin 5, ∀ t, (![a, b, c, d, e] : Label) t = 2 * basis m t := by
  decide +kernel

/-- The weight-one layer misses the circle of radius two. In the
weight-two layer only the five doubled basis directions lie on it. -/
theorem radius_two (hw : weight a = 1 ∨ weight a = 2) (hn : ‖proj a‖ = 2) :
    weight a = 2 ∧ ∃ i : Fin 5, proj a = 2 * dir i := by
  have hs : ConjugateRadius 2 2 := by simpa using conjugateRadius_natCast 2
  have hi : ‖internal a‖ = 2 := by
    simpa using hs.norm 1 (by decide) a (by simpa using hn)
  have he := square_sum a
  rw [hn, hi] at he
  have ht : weight a = 2 ∧ ∑ i, (a i) ^ 2 = 4 := by
    have he' : (weight a) ^ 2 + 2 * ((2 : ℤ) ^ 2 + 2 ^ 2) = 5 * ∑ i, (a i) ^ 2 := by
      exact_mod_cast he
    rcases hw with h | h <;> rw [h] at he' <;> norm_num at he' <;> omega
  refine ⟨ht.1, ?_⟩
  have hu : total (a 0) (a 1) (a 2) (a 3) (a 4) = 4 := by
    simpa only [total, Fin.sum_univ_five, sq] using ht.2
  have hv : adj (a 0) (a 1) (a 2) (a 3) (a 4) = 0 := by
    let u := adj (a 0) (a 1) (a 2) (a 3) (a 4)
    let v := adj (a 0) (a 2) (a 4) (a 1) (a 3)
    have h : (u : ℝ) = (u - (v : ℝ)) * φ := by
      have h := coordinates a
      simp only [hn, hu] at h
      push_cast at h
      dsimp [u, v]
      linarith
    by_cases huv : (u : ℝ) - v = 0
    · rw [huv, zero_mul] at h
      exact_mod_cast h
    apply (Real.goldenRatio_irrational.ne_rat ((u : ℚ) / (u - (v : ℚ)))).elim
    push_cast
    rw [eq_div_iff huv, mul_comm, ← h]
  have ht' : ∑ i, (a i) ^ 2 ≤ 13 := by rw [ht.2]; decide
  obtain ⟨i, hi⟩ := encode ht' 0
  obtain ⟨j, hj⟩ := encode ht' 1
  obtain ⟨k, hk⟩ := encode ht' 2
  obtain ⟨l, hl⟩ := encode ht' 3
  have h := sieve_two i j k l
  have hb : 2 - a 0 - a 1 - a 2 - a 3 = a 4 := by
    have h := ht.1
    rw [weight_apply, Fin.sum_univ_five] at h
    omega
  have ha : ![a 0, a 1, a 2, a 3, a 4] = a := by ext m; fin_cases m <;> rfl
  simp only [hi, hj, hk, hl, hb, ha] at h
  obtain ⟨m, hm⟩ := h hu hv
  have he : a = (2 : ℤ) • basis m := by
    ext t
    simpa only [Pi.smul_apply, Int.zsmul_eq_mul] using hm t
  exact ⟨m, by rw [he, map_zsmul, zsmul_eq_mul, proj_basis]; norm_num⟩

end TDCSG.Walls.StarModel.Four

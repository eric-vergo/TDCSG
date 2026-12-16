/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CubicItinerary

/-!
# Rational displacement rank of planar torus marks

Every infinite subsequence of a torus itinerary recovers the same rational span
of jumps. Real-linear independence of the sides makes this span three-dimensional.
-/

@[expose] public noncomputable section

namespace TDCSG.CriticalRadius.Sturmian.CubicTorus

open Set Submodule CubicItinerary

/-- The torus rotation by `(a, b)`, represented in the parallelogram with origin
`p` and sides `v` and `w`. -/
def mark (a b : ℝ) (p v w : ℂ) (n : ℕ) : ℂ :=
  p + Int.fract (n * a) • v + Int.fract (n * b) • w

variable {a b : ℝ} {p v w : ℂ}

private theorem expand (a b : ℝ) (p v w : ℂ) (n : ℕ) :
    mark a b p v w n = p + (n • (a • v + b • w) - ⌊n * a⌋ • v - ⌊n * b⌋ • w) := by
  simp only [mark, Int.fract, sub_smul, mul_smul, Nat.cast_smul_eq_nsmul,
    Int.cast_smul_eq_zsmul, smul_add]
  abel

private theorem relation (hi : LinearIndependent ℚ ![(1 : ℝ), a, b]) {x y z : ℚ}
    (h : (x : ℝ) + y * a + z * b = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have he : ∑ i : Fin 3, (![x, y, z] i) • (![(1 : ℝ), a, b] i) = 0 := by
    simpa [Fin.sum_univ_three, Rat.smul_def] using h
  have hg := Fintype.linearIndependent_iff.mp hi _ he
  exact ⟨hg 0, hg 1, hg 2⟩

private theorem fract_mul_bound (x c : ℝ) : |Int.fract x * c| ≤ |c| := by
  rw [abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le

private theorem annihilate {f : ℕ → ℕ} (hf : StrictMono f)
    (hi : LinearIndependent ℚ ![(1 : ℝ), a, b]) (P : ℂ →ₗ[ℚ] ℚ)
    (hp : ∀ d ∈ jumps (mark a b p v w) f, P d = 0) :
    ∀ d ∈ ({v, w, a • v + b • w} : Set ℂ), P d = 0 := by
  let c := P (mark a b p v w (f 0)) - P p
  have hc (i : ℕ) : P (mark a b p v w (f i)) - P p = c := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have he := hp _ ⟨i, rfl⟩
      rw [map_sub, sub_eq_zero] at he
      rw [he, ih]
  let A := P (a • v + b • w)
  let C := P v
  let D := P w
  let E : ℝ := A - a * C - b * D
  have bound (i : ℕ) : |(f i : ℝ) * E| ≤ |(c : ℝ)| + |(C : ℝ)| + |(D : ℝ)| := by
    have he := hc i
    rw [expand, map_add, add_sub_cancel_left, map_sub, map_sub, map_nsmul, map_zsmul,
      map_zsmul, nsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul] at he
    change (f i : ℚ) * A - ⌊(f i : ℝ) * a⌋ * C - ⌊(f i : ℝ) * b⌋ * D = c at he
    have he' := congrArg (fun q : ℚ ↦ (q : ℝ)) he
    push_cast at he'
    rw [show (f i : ℝ) * E =
        (c : ℝ) - Int.fract (f i * a) * C - Int.fract (f i * b) * D by
      unfold E Int.fract
      linarith]
    exact (abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add le_rfl (fract_mul_bound _ _))) (fract_mul_bound _ _))
  have hE : E = 0 := by
    by_contra hn
    obtain ⟨i, hi⟩ := exists_nat_gt ((|(c : ℝ)| + |(C : ℝ)| + |(D : ℝ)|) / |E|)
    have hlarge := (div_lt_iff₀ (abs_pos.mpr hn)).mp
      (hi.trans_le (by exact_mod_cast hf.id_le i : (i : ℝ) ≤ f i))
    exact hlarge.not_ge (by simpa only [abs_mul, Nat.abs_cast] using bound i)
  obtain ⟨hA, hC, hD⟩ := relation hi (x := A) (y := -C) (z := -D) (by
    push_cast
    unfold E at hE
    linarith)
  rintro _ (rfl | rfl | rfl)
  · exact neg_eq_zero.mp hC
  · exact neg_eq_zero.mp hD
  · exact hA

/-- Arbitrary strict subsequences generate the same three rational displacement
generators, even with gaps of unbounded length. -/
theorem span_jumps {a b : ℝ} (hi : LinearIndependent ℚ ![(1 : ℝ), a, b])
    (p v w : ℂ) {f : ℕ → ℕ} (hf : StrictMono f) :
    span ℚ (jumps (mark a b p v w) f) = span ℚ {v, w, a • v + b • w} := by
  let S : Submodule ℚ ℂ := span ℚ {v, w, a • v + b • w}
  have hm (i : ℕ) : mark a b p v w i - p ∈ S := by
    rw [expand, add_sub_cancel_left]
    exact sub_mem (sub_mem (nsmul_mem (subset_span (by simp)) _)
      (zsmul_mem (subset_span (by simp)) _)) (zsmul_mem (subset_span (by simp)) _)
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    change _ ∈ S
    simpa only [sub_sub_sub_cancel_right] using sub_mem (hm (f (i + 1))) (hm (f i))
  let V := span ℚ (jumps (mark a b p v w) f)
  apply span_le.mpr
  intro d hd
  by_contra hn
  have hne : V.mkQ d ≠ 0 := by rwa [mkQ_apply, Ne, Quotient.mk_eq_zero]
  obtain ⟨L, hl⟩ := Module.Projective.exists_dual_eq_one ℚ hne
  have hp (x) (hx : x ∈ jumps (mark a b p v w) f) : (L.comp V.mkQ) x = 0 := by
    rw [LinearMap.comp_apply, show V.mkQ x = 0 from
      (Quotient.mk_eq_zero _).mpr (subset_span hx), map_zero]
  exact one_ne_zero (hl.symm.trans (annihilate hf hi _ hp d hd))

private theorem side_relation (hv : LinearIndependent ℝ ![v, w]) {x y : ℝ}
    (h : x • v + y • w = 0) : x = 0 ∧ y = 0 := by
  have he : ∑ i : Fin 2, (![x, y] i) • (![v, w] i) = 0 := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  have hg := Fintype.linearIndependent_iff.mp hv _ he
  exact ⟨hg 0, hg 1⟩

private theorem independent (hi : LinearIndependent ℚ ![(1 : ℝ), a, b])
    (hv : LinearIndependent ℝ ![v, w]) :
    LinearIndependent ℚ ![v, w, a • v + b • w] := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg j
  rw [Fin.sum_univ_three] at hg
  change g 0 • v + g 1 • w + g 2 • (a • v + b • w) = 0 at hg
  rw [← Rat.cast_smul_eq_qsmul ℝ, ← Rat.cast_smul_eq_qsmul ℝ (g 1),
    ← Rat.cast_smul_eq_qsmul ℝ (g 2), smul_add, smul_smul, smul_smul] at hg
  have he : ((g 0 : ℝ) + g 2 * a) • v + ((g 1 : ℝ) + g 2 * b) • w = 0 := by
    rw [add_smul, add_smul, ← hg]
    abel
  obtain ⟨ha, hb⟩ := side_relation hv he
  obtain ⟨h₀, h₂, -⟩ := relation hi (x := g 0) (y := g 2) (z := 0) (by simpa using ha)
  have h₁ : g 1 = 0 := by simpa [h₂] using hb
  fin_cases j
  · exact h₀
  · exact h₁
  · exact h₂

private theorem injective (h : LinearIndependent ℚ ![v, w, a • v + b • w]) (p : ℂ) :
    Function.Injective (mark a b p v w) := by
  intro i j he
  rw [expand, expand, add_right_inj] at he
  let g : Fin 3 → ℚ :=
    ![(⌊j * a⌋ : ℚ) - ⌊i * a⌋, (⌊j * b⌋ : ℚ) - ⌊i * b⌋, (i : ℚ) - j]
  have hz : ∑ k, g k • (![v, w, a • v + b • w] k) = 0 := by
    rw [Fin.sum_univ_three]
    change ((⌊j * a⌋ : ℚ) - ⌊i * a⌋) • v + ((⌊j * b⌋ : ℚ) - ⌊i * b⌋) • w +
      ((i : ℚ) - j) • (a • v + b • w) = 0
    simp only [sub_smul, Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul]
    rw [← sub_eq_zero.mpr he]
    abel
  have h₀ : (i : ℚ) - j = 0 := Fintype.linearIndependent_iff.mp h g hz 2
  exact_mod_cast sub_eq_zero.mp h₀

/-- Real-independent sides give injective marks and rank three on every
strictly increasing subsequence. -/
theorem full {a b : ℝ} {p v w : ℂ} (hi : LinearIndependent ℚ ![(1 : ℝ), a, b])
    (hv : LinearIndependent ℝ ![v, w]) : Full (mark a b p v w) := by
  have h := independent hi hv
  refine ⟨injective h p, fun f hf ↦ ?_⟩
  rw [span_jumps hi p v w hf]
  have hr := linearIndependent_iff_card_eq_finrank_span.mp h
  rw [Fintype.card_fin, Set.finrank] at hr
  have he : range (![v, w, a • v + b • w] : Fin 3 → ℂ) = {v, w, a • v + b • w} := by
    ext
    simp
    tauto
  rw [← he]
  exact hr.symm

end TDCSG.CriticalRadius.Sturmian.CubicTorus

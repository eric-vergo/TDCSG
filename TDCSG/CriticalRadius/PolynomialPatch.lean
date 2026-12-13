/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.LineDichotomy
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Polynomial zero sets in minimal compact restricted orbits

If a nonzero real polynomial vanishes on a nonempty open patch of a minimal compact
restriction, the restriction is covered by finitely many lines.
-/

public section

open Complex IntermediateField MvPolynomial Set
open scoped Topology

namespace TDCSG.CriticalRadius

/-- The real and imaginary coordinates of a complex number. -/
@[expose] def planarCoordinates (z : ℂ) : Fin 2 → ℝ := ![z.re, z.im]

private noncomputable def translatePolynomial {σ : Type*} (v : σ → ℝ) :
    MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial σ ℝ :=
  aeval fun i ↦ X i + C (v i)

private theorem totalDegree_translate_sub_monomial {σ : Type*} (v : σ → ℝ)
    (s : σ →₀ ℕ) (a : ℝ) :
    (translatePolynomial v (monomial s a) - monomial s a).totalDegree ≤
      (monomial s a).totalDegree - 1 := by
  refine MvPolynomial.induction_on_monomial
    (motive := fun p ↦ (translatePolynomial v p - p).totalDegree ≤ p.totalDegree - 1)
    ?_ ?_ s a
  · intro a
    simp [translatePolynomial]
  · intro p i ih
    by_cases hp : p = 0
    · simp [hp]
    have hdeg : (p * X i).totalDegree = p.totalDegree + 1 := by
      rw [totalDegree_mul_of_isDomain hp (X_ne_zero i), totalDegree_X]
    have htr : (X i + C (v i)).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (by simp)
    have hsub : translatePolynomial v (p * X i) - p * X i =
        (translatePolynomial v p - p) * (X i + C (v i)) + p * C (v i) := by
      rw [map_mul, show translatePolynomial v (X i) = X i + C (v i) by
        simp [translatePolynomial]]
      ring
    rw [hsub, hdeg, Nat.add_sub_cancel]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · by_cases hz : p.totalDegree = 0
      · rw [totalDegree_eq_zero_iff_eq_C.mp hz]
        simp [translatePolynomial]
      · exact (totalDegree_mul _ _).trans
          ((Nat.add_le_add ih htr).trans (by omega))
    · exact (totalDegree_mul _ _).trans (by simp)

private theorem totalDegree_translate_sub {σ : Type*} (v : σ → ℝ)
    (p : MvPolynomial σ ℝ) :
    (translatePolynomial v p - p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  have hsum : translatePolynomial v p - p =
      ∑ s ∈ p.support,
        (translatePolynomial v (monomial s (p.coeff s)) - monomial s (p.coeff s)) := by
    rw [Finset.sum_sub_distrib, ← map_sum, ← p.as_sum]
  rw [hsum]
  refine totalDegree_finsetSum_le fun s hs ↦ (totalDegree_translate_sub_monomial ..).trans ?_
  exact Nat.sub_le_sub_right
    ((totalDegree_monomial_le _ _).trans (le_totalDegree hs)) 1

private theorem eval_translatePolynomial {σ : Type*} (v x : σ → ℝ)
    (p : MvPolynomial σ ℝ) :
    eval x (translatePolynomial v p) = eval (x + v) p := by
  rw [translatePolynomial, ← aeval_eq_eval, comp_aeval_apply]
  simp [aeval_eq_eval]
  rfl

private theorem planarCoordinates_add (z w : ℂ) :
    planarCoordinates (z + w) = planarCoordinates z + planarCoordinates w := by
  funext i
  fin_cases i <;> simp [planarCoordinates, add_re, add_im, Pi.add_apply]

private theorem planarCoordinates_real_mul (t : ℝ) (z : ℂ) (i : Fin 2) :
    planarCoordinates ((t : ℂ) * z) i = t * planarCoordinates z i := by
  fin_cases i <;> simp [planarCoordinates, mul_re, mul_im]

private theorem planarCoordinates_surjective : Function.Surjective planarCoordinates := by
  intro x
  refine ⟨⟨x 0, x 1⟩, ?_⟩
  funext i
  fin_cases i <;> simp [planarCoordinates]

private theorem continuous_planarCoordinates : Continuous planarCoordinates := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_re
  · exact continuous_im

private theorem eval_add_real_mul_eq_of_period (P : MvPolynomial (Fin 2) ℝ) {v : ℂ}
    (h : ∀ z : ℂ, eval (planarCoordinates (z + v)) P = eval (planarCoordinates z) P)
    (z : ℂ) (t : ℝ) :
    eval (planarCoordinates (z + (t : ℂ) * v)) P = eval (planarCoordinates z) P := by
  let q : Polynomial ℝ :=
    aeval (fun i ↦ Polynomial.C (planarCoordinates z i) +
      Polynomial.X * Polynomial.C (planarCoordinates v i)) P -
      Polynomial.C (eval (planarCoordinates z) P)
  have hq (u : ℝ) : q.eval u =
      eval (planarCoordinates (z + (u : ℂ) * v)) P - eval (planarCoordinates z) P := by
    change Polynomial.aeval u q = _
    dsimp only [q]
    rw [map_sub, comp_aeval_apply]
    simp only [Polynomial.X_mul_C, Polynomial.coe_aeval_eq_eval, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, aeval_eq_eval, Polynomial.aeval_C,
      Algebra.algebraMap_self, RingHomCompTriple.comp_apply, sub_left_inj, planarCoordinates_add]
    apply congrArg (fun x : Fin 2 → ℝ ↦ eval x P)
    funext i
    change _ + _ * u = _ + planarCoordinates ((u : ℂ) * v) i
    rw [planarCoordinates_real_mul, mul_comm u]
  have hn (k : ℕ) :
      eval (planarCoordinates (z + (k : ℂ) * v)) P = eval (planarCoordinates z) P := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, h, ih]
  have hq0 : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro u ⟨k, rfl⟩
    simp [Polynomial.IsRoot, hq, hn]
  have ht := hq t
  rw [hq0, Polynomial.eval_zero] at ht
  exact sub_eq_zero.mp ht.symm

private theorem eq_add_two_real_mul {v w : ℂ} (hv : v ≠ 0) (hw : (w / v).im ≠ 0)
    (z : ℂ) : ∃ s t : ℝ, z = (s : ℂ) * v + (t : ℂ) * w := by
  let t := (z / v).im / (w / v).im
  let u := (z - (t : ℂ) * w) / v
  have hu : u.im = 0 := by
    dsimp only [u]
    rw [sub_div, mul_div_assoc, sub_im, mul_im, ofReal_re, ofReal_im,
      zero_mul, add_zero, div_mul_cancel₀ _ hw, sub_self]
  have hure : (u.re : ℂ) = u := by simpa [hu] using re_add_im u
  refine ⟨u.re, t, ?_⟩
  rw [hure]
  dsimp only [u]
  rw [div_mul_cancel₀ _ hv, sub_add_cancel]

/-- A nonempty relatively open patch of a minimal compact restriction on a nonzero
polynomial zero set gives a finite line cover of the restriction. -/
theorem coveredByLines_of_polynomial_open_patch {n : ℕ} (hn : n ≠ 0) {r : ℝ}
    {K U : Set ℂ} (hK : IsCompact K) (hinf : ∀ p ∈ K, (restrictedOrbit n r K p).Infinite)
    (hmin : ∀ L : Set ℂ, IsCompact L → L ⊂ K → ∀ p : ℂ, (restrictedOrbit n r L p).Finite)
    (hU : IsOpen U) (hne : (K ∩ U).Nonempty) {P : MvPolynomial (Fin 2) ℝ} (hP : P ≠ 0)
    (hzero : ∀ z ∈ K ∩ U, eval (planarCoordinates z) P = 0) : CoveredByLines K := by
  classical
  by_contra hline
  let Admits (m : ℕ) : Prop :=
    ∃ (Q : MvPolynomial (Fin 2) ℝ) (a e : ℂ) (W : Set ℂ),
      Q.totalDegree = m ∧ Q ≠ 0 ∧ e ≠ 0 ∧ IsOpen W ∧ (K ∩ W).Nonempty ∧
        ∀ z ∈ K ∩ W, eval (planarCoordinates (a + e * z)) Q = 0
  have hex : ∃ m, Admits m := by
    refine ⟨P.totalDegree, P, 0, 1, U, rfl, hP, one_ne_zero, hU, hne, ?_⟩
    simpa only [one_mul, zero_add] using hzero
  obtain ⟨Q, a, e, W, hQdeg, hQ, he, hW, hWne, hQzero⟩ := Nat.find_spec hex
  have hQdeg_pos : 0 < Q.totalDegree := by
    by_contra! hd
    have hconst := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd)
    obtain ⟨z, hz⟩ := hWne
    have hz₀ := hQzero z hz
    rw [hconst, eval_C] at hz₀
    exact hQ (hconst.trans (by simp [hz₀]))
  have hperiod {d b c : ℂ} {V : Set ℂ} (hd : d ≠ 0) (hV : IsOpen V)
      (hVne : (K ∩ V).Nonempty)
      (hmaps : ∀ z ∈ K ∩ V, b + d * z ∈ K ∩ W ∧ c + d * z ∈ K ∩ W) :
      ∀ z : ℂ, eval (planarCoordinates (z + e * (b - c))) Q = eval (planarCoordinates z) Q := by
    let D := translatePolynomial (planarCoordinates (e * (b - c))) Q - Q
    have hDzero : ∀ z ∈ K ∩ V,
        eval (planarCoordinates ((a + e * c) + (e * d) * z)) D = 0 := by
      intro z hz
      have h₁ := hQzero _ (hmaps z hz).1
      have h₂ := hQzero _ (hmaps z hz).2
      have h₁' : (a + e * c) + (e * d) * z + e * (b - c) = a + e * (b + d * z) := by ring
      have h₂' : (a + e * c) + (e * d) * z = a + e * (c + d * z) := by ring
      dsimp only [D]
      rw [map_sub, eval_translatePolynomial, ← planarCoordinates_add, h₁', h₂', h₁, h₂, sub_zero]
    have hD : D = 0 := by
      by_contra hD
      have hlower : Admits D.totalDegree :=
        ⟨D, a + e * c, e * d, V, rfl, hD, mul_ne_zero he hd, hV, hVne, hDzero⟩
      have hminD := Nat.find_min' hex hlower
      have hlt : D.totalDegree < Q.totalDegree :=
        (totalDegree_translate_sub ..).trans_lt (by omega)
      exact (not_lt_of_ge (hQdeg.trans_le hminD)) hlt
    intro z
    have hz := congrArg (eval (planarCoordinates z)) hD
    dsimp only [D] at hz
    rwa [map_sub, eval_translatePolynomial, ← planarCoordinates_add, map_zero, sub_eq_zero] at hz
  obtain ⟨d₁, b₁, c₁, V₁, hd₁, hbc₁, hV₁, hV₁ne, hf₁⟩ :=
    exists_equal_multiplier_affine_pair_on_open_patch hn hK hinf hmin hW hWne
  obtain ⟨d₂, b₂, c₂, V₂, hd₂, hbc₂, hV₂, hV₂ne, hf₂⟩ :=
    exists_equal_multiplier_affine_pair_transverse_on_open_patch hn hK hinf hmin hW hWne
      hline (sub_ne_zero.mpr hbc₁)
  let v := e * (b₁ - c₁)
  let w := e * (b₂ - c₂)
  have hv : v ≠ 0 := mul_ne_zero he (sub_ne_zero.mpr hbc₁)
  have hw : (w / v).im ≠ 0 := by
    dsimp only [v, w]
    rwa [mul_div_mul_left _ _ he]
  have hp₁ := hperiod hd₁ hV₁ hV₁ne hf₁
  have hp₂ := hperiod hd₂ hV₂ hV₂ne hf₂
  obtain ⟨z₀, hz₀⟩ := hWne
  have hvanishes (z : ℂ) : eval (planarCoordinates z) Q = 0 := by
    obtain ⟨s, t, hst⟩ := eq_add_two_real_mul hv hw (z - (a + e * z₀))
    have hz : z = ((a + e * z₀) + (s : ℂ) * v) + (t : ℂ) * w := by
      rw [add_assoc, ← hst, add_sub_cancel]
    rw [hz, eval_add_real_mul_eq_of_period Q hp₂, eval_add_real_mul_eq_of_period Q hp₁]
    exact hQzero z₀ hz₀
  apply hQ
  apply MvPolynomial.funext
  intro x
  obtain ⟨z, rfl⟩ := planarCoordinates_surjective x
  rw [hvanishes, map_zero]

/-- For a countable family of nonzero real polynomials, seeds avoiding every zero set
in the family are dense in a minimal compact restriction without a finite line cover. -/
theorem dense_avoid_polynomial_zeros {n : ℕ} (hn : n ≠ 0) {r : ℝ}
    {K : Set ℂ} (hK : IsCompact K) (hinf : ∀ p ∈ K, (restrictedOrbit n r K p).Infinite)
    (hmin : ∀ L : Set ℂ, IsCompact L → L ⊂ K → ∀ p : ℂ, (restrictedOrbit n r L p).Finite)
    (hline : ¬ CoveredByLines K) {T : Set (MvPolynomial (Fin 2) ℝ)}
    (hT : T.Countable) (hT₀ : 0 ∉ T) :
    Dense {z : K | ∀ P ∈ T, eval (planarCoordinates z) P ≠ 0} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Z (P : MvPolynomial (Fin 2) ℝ) : Set K := {z | eval (planarCoordinates z) P = 0}
  have hclosed (P : MvPolynomial (Fin 2) ℝ) : IsClosed (Z P) :=
    isClosed_eq ((continuous_eval P).comp
      (continuous_planarCoordinates.comp continuous_subtype_val)) continuous_const
  have hinter (P : MvPolynomial (Fin 2) ℝ) (hP : P ∈ T) : interior (Z P) = ∅ := by
    by_contra h
    obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr h
    obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := Z P))
    have hUeq' (x : K) : x ∈ interior (Z P) ↔ x.val ∈ U := by rw [← hUeq]; rfl
    refine hline (coveredByLines_of_polynomial_open_patch hn hK hinf hmin hU
      ⟨z, z.2, (hUeq' z).mp hz⟩ (fun he ↦ hT₀ (he ▸ hP)) ?_)
    intro x hx
    exact interior_subset ((hUeq' ⟨x, hx.1⟩).mpr hx.2)
  have hd : Dense (⋂ P ∈ T, (Z P)ᶜ) := dense_biInter_of_isOpen
    (fun P _ ↦ (hclosed P).isOpen_compl) hT
    (fun P hP ↦ interior_eq_empty_iff_dense_compl.mp (hinter P hP))
  exact hd.mono fun z hz P hP ↦ mem_iInter₂.mp hz P hP

/-- A countable cover by nonzero real-polynomial zero sets gives a finite line cover
of a minimal compact restriction. -/
theorem coveredByLines_of_countable_polynomial_cover {n : ℕ} (hn : n ≠ 0) {r : ℝ}
    {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hinf : ∀ p ∈ K, (restrictedOrbit n r K p).Infinite)
    (hmin : ∀ L : Set ℂ, IsCompact L → L ⊂ K → ∀ p : ℂ, (restrictedOrbit n r L p).Finite)
    {T : Set (MvPolynomial (Fin 2) ℝ)} (hT : T.Countable) (hT₀ : 0 ∉ T)
    (hcover : ∀ z ∈ K, ∃ P ∈ T, eval (planarCoordinates z) P = 0) : CoveredByLines K := by
  by_contra hline
  let : Nonempty K := hKne.to_subtype
  obtain ⟨z, hz⟩ := (dense_avoid_polynomial_zeros hn hK hinf hmin hline hT hT₀).nonempty
  obtain ⟨P, hP, hzero⟩ := hcover z z.2
  exact hz P hP hzero

/-- On a minimal compact restriction without a finite line cover, the seeds whose
coordinates are algebraically independent over a countable field embedded in the reals
are dense. -/
theorem dense_algebraicIndependent_planarCoordinates {n : ℕ} (hn : n ≠ 0) {r : ℝ}
    {K : Set ℂ} (hK : IsCompact K) (hinf : ∀ p ∈ K, (restrictedOrbit n r K p).Infinite)
    (hmin : ∀ L : Set ℂ, IsCompact L → L ⊂ K → ∀ p : ℂ, (restrictedOrbit n r L p).Finite)
    (hline : ¬ CoveredByLines K) (F : Type*) [Field F] [Algebra F ℝ] [Countable F] :
    Dense {z : K | AlgebraicIndependent F (planarCoordinates z)} := by
  let S := {p : MvPolynomial (Fin 2) F | p ≠ 0}
  let T := map (algebraMap F ℝ) '' S
  have hT : T.Countable := (Set.to_countable S).image _
  have hT₀ : 0 ∉ T := by
    rintro ⟨p, hp, hp₀⟩
    exact hp (map_injective _ (algebraMap F ℝ).injective (hp₀.trans (map_zero _).symm))
  refine (dense_avoid_polynomial_zeros hn hK hinf hmin hline hT hT₀).mono
    fun z hz ↦ algebraicIndependent_iff.mpr fun p hp ↦ ?_
  by_contra h
  exact hz _ (mem_image_of_mem _ h) ((eval₂_eq_eval_map _ _ _).symm.trans hp)

/-- In a minimal compact critical restriction without a finite line cover, the seeds
whose coordinates are algebraically independent over the rational field generated by
the critical radius are dense. -/
theorem dense_algebraicIndependent_over_criticalRadius {n : ℕ} (hn : n ≠ 0)
    {K : Set ℂ} (hK : IsCompact K)
    (hinf : ∀ p ∈ K, (restrictedOrbit n (criticalRadius n) K p).Infinite)
    (hmin : ∀ L : Set ℂ, IsCompact L → L ⊂ K →
      ∀ p : ℂ, (restrictedOrbit n (criticalRadius n) L p).Finite)
    (hline : ¬ CoveredByLines K) :
    Dense {z : K |
      AlgebraicIndependent ℚ⟮criticalRadius n⟯ (planarCoordinates z)} := by
  let F := ℚ⟮criticalRadius n⟯
  let : Countable ({criticalRadius n} : Set ℝ) := (finite_singleton _).countable
  let : Countable F := Cardinal.mk_le_aleph0_iff.mp
    ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans (sup_le
      (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  exact dense_algebraicIndependent_planarCoordinates hn hK hinf hmin hline F

end TDCSG.CriticalRadius

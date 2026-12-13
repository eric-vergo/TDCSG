/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.LineDichotomy
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import TDCSG.CriticalRadius.SliceChord
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Polynomial zero sets in minimal compact restricted orbits

If a nonzero real polynomial vanishes on a nonempty open patch of a minimal compact
restriction, the restriction is covered by finitely many lines. Rational polynomial
patches give algebraic lines and characterize the radii admitting algebraic slice walks.
-/

public section

open Complex IntermediateField Metric MvPolynomial Set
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


private noncomputable def restrictPolynomialToLine (P : MvPolynomial (Fin 2) ℝ)
    (l : ℂ × ℂ) : Polynomial ℝ :=
  aeval (fun i ↦ Polynomial.C (planarCoordinates l.1 i) +
    Polynomial.C (planarCoordinates l.2 i) * Polynomial.X) P

private theorem eval_restrictPolynomialToLine (P : MvPolynomial (Fin 2) ℝ) (l : ℂ × ℂ)
    (t : ℝ) :
    (restrictPolynomialToLine P l).eval t = eval (planarCoordinates (l.1 + (t : ℂ) * l.2)) P := by
  change Polynomial.aeval t (restrictPolynomialToLine P l) = _
  rw [restrictPolynomialToLine, comp_aeval_apply, planarCoordinates_add]
  have h (i : Fin 2) : Polynomial.aeval t
      (Polynomial.C (planarCoordinates l.1 i) +
        Polynomial.C (planarCoordinates l.2 i) * Polynomial.X) =
      (planarCoordinates l.1 + planarCoordinates ((t : ℂ) * l.2)) i := by
    rw [Pi.add_apply, planarCoordinates_real_mul]
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_self, RingHom.id_apply]
    rw [mul_comm]
  simp only [h, aeval_eq_eval]

private theorem eval_eq_zero_on_realAffineLine {P : MvPolynomial (Fin 2) ℝ}
    {l : ℂ × ℂ} {S : Set ℂ} (hS : S.Infinite) (hline : S ⊆ realAffineLine l)
    (hzero : ∀ z ∈ S, eval (planarCoordinates z) P = 0) :
    ∀ z ∈ realAffineLine l, eval (planarCoordinates z) P = 0 := by
  let T : Set ℝ := {t | l.1 + (t : ℂ) * l.2 ∈ S}
  have hT : T.Infinite := by
    intro ht
    refine hS ((ht.image fun t : ℝ ↦ l.1 + (t : ℂ) * l.2).subset ?_)
    intro z hz
    obtain ⟨t, rfl⟩ := hline hz
    exact ⟨t, hz, rfl⟩
  have hroot : restrictPolynomialToLine P l = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    exact hT.mono fun t ht ↦ (eval_restrictPolynomialToLine P l t).trans (hzero _ ht)
  rintro z ⟨t, rfl⟩
  rw [← eval_restrictPolynomialToLine, hroot, Polynomial.eval_zero]

private def coordinatesInOrder {R : Type*} (i : Fin 2) (x y : R) (j : Fin 2) : R :=
  if j = i then x else y

private theorem coordinatesInOrder_apply {R : Type*} (i : Fin 2) (x : Fin 2 → R) :
    coordinatesInOrder i (x i) (x i.rev) = x := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [coordinatesInOrder, Fin.rev]

private noncomputable def specializeCoordinate (P : MvPolynomial (Fin 2) ℚ)
    (i : Fin 2) (q : ℚ) : Polynomial ℚ :=
  aeval (coordinatesInOrder i (Polynomial.C q) Polynomial.X) P

private theorem aeval_specializeCoordinate (P : MvPolynomial (Fin 2) ℚ)
    (i : Fin 2) (q : ℚ) (y : ℝ) :
    Polynomial.aeval y (specializeCoordinate P i q) = aeval (coordinatesInOrder i (q : ℝ) y) P := by
  rw [specializeCoordinate, comp_aeval_apply]
  apply congrArg (fun x : Fin 2 → ℝ ↦ aeval x P)
  funext j
  by_cases hij : j = i <;> simp [coordinatesInOrder, hij]

private theorem infinite_nonzero_specializeCoordinate {P : MvPolynomial (Fin 2) ℚ} (hP : P ≠ 0)
    (i : Fin 2) : {q : ℚ | specializeCoordinate P i q ≠ 0}.Infinite := by
  let S : Set ℚ := {q : ℚ | specializeCoordinate P i q ≠ 0}
  intro hfin
  have hbad : Sᶜ.Infinite := hfin.infinite_compl
  let T : Set ℝ := (fun q : ℚ ↦ (q : ℝ)) '' Sᶜ
  have hT : T.Infinite := hbad.image Rat.cast_injective.injOn
  let B (j : Fin 2) : Set ℝ := if j = i then T else univ
  have hB (j : Fin 2) : (B j).Infinite := by
    by_cases hji : j = i <;> simp [B, hji, hT, infinite_univ]
  apply hP
  apply (map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective)
  rw [map_zero]
  refine MvPolynomial.funext_set B hB fun x hx ↦ ?_
  have hxi : x i ∈ T := by simpa [B] using hx i (mem_univ i)
  obtain ⟨q, hq, hqx⟩ := hxi
  have hq₀ : specializeCoordinate P i q = 0 := not_ne_iff.mp hq
  rw [map_zero, ← eval₂_eq_eval_map, ← aeval_def, ← coordinatesInOrder_apply i x, ← hqx,
    ← aeval_specializeCoordinate, hq₀, map_zero]

private theorem isAlgebraic_of_planarCoordinates {z : ℂ}
    (h : ∀ j, IsAlgebraic ℚ (planarCoordinates z j)) : IsAlgebraic ℚ z := by
  have hr : IsAlgebraic ℚ (z.re : ℂ) :=
    (isAlgebraic_algebraMap_iff (R := ℚ) ofReal_injective).mpr (h 0)
  have hi : IsAlgebraic ℚ (z.im : ℂ) :=
    (isAlgebraic_algebraMap_iff (R := ℚ) ofReal_injective).mpr (h 1)
  have hI : IsAlgebraic ℚ I := IsAlgebraic.of_pow (n := 2) (by decide) (I_sq ▸ isAlgebraic_one.neg)
  rw [← re_add_im z]
  exact hr.add (hi.mul hI)

private theorem exists_algebraic_line_of_rational_polynomial {P : MvPolynomial (Fin 2) ℚ}
    (hP : P ≠ 0) {l : ℂ × ℂ} (hl : l.2 ≠ 0)
    (hzero : ∀ z ∈ realAffineLine l, aeval (planarCoordinates z) P = 0) :
    ∃ a v : ℂ, IsAlgebraic ℚ a ∧ IsAlgebraic ℚ v ∧
      realAffineLine l ⊆ realAffineLine (a, v) := by
  obtain ⟨i, hi⟩ : ∃ i, planarCoordinates l.2 i ≠ 0 := by
    by_contra! h
    exact hl (Complex.ext (h 0) (h 1))
  let s (q : ℚ) : ℝ := ((q : ℝ) - planarCoordinates l.1 i) / planarCoordinates l.2 i
  let z (q : ℚ) : ℂ := l.1 + ((s q : ℝ) : ℂ) * l.2
  have hz (q : ℚ) : planarCoordinates (z q) i = (q : ℝ) := by
    dsimp only [z, s]
    rw [planarCoordinates_add, Pi.add_apply, planarCoordinates_real_mul, div_mul_cancel₀ _ hi,
      add_sub_cancel]
  let T : Set ℚ := {q | specializeCoordinate P i q ≠ 0}
  have hT : T.Infinite := infinite_nonzero_specializeCoordinate hP i
  have halg (q : ℚ) (hq : q ∈ T) : IsAlgebraic ℚ (z q) := by
    have hz₀ := hzero (z q) (mem_range_self (s q))
    have hroot :
        Polynomial.aeval (planarCoordinates (z q) i.rev) (specializeCoordinate P i q) = 0 := by
      rw [aeval_specializeCoordinate, ← hz q, coordinatesInOrder_apply]
      exact hz₀
    have hcoord : IsAlgebraic ℚ (planarCoordinates (z q) i.rev) := ⟨_, hq, hroot⟩
    apply isAlgebraic_of_planarCoordinates
    intro j
    have hij : j = i ∨ j = i.rev := by
      fin_cases i <;> fin_cases j <;> decide
    rcases hij with rfl | rfl
    · rw [hz]
      exact isAlgebraic_ratCast ℚ q
    · exact hcoord
  obtain ⟨q, hq⟩ := hT.nonempty
  obtain ⟨u, hu, huneq⟩ := (hT.sdiff (finite_singleton q)).nonempty
  have hsu : s u - s q ≠ 0 := by
    intro h
    have hzu : z u = z q := by simp only [z, sub_eq_zero.mp h]
    have hcast := congrArg (fun x ↦ planarCoordinates x i) hzu
    rw [hz u, hz q] at hcast
    exact huneq (mem_singleton_iff.mpr (Rat.cast_injective hcast))
  refine ⟨z q, z u - z q, halg q hq, (halg u hu).sub (halg q hq), ?_⟩
  rintro x ⟨t, rfl⟩
  refine ⟨(t - s q) / (s u - s q), ?_⟩
  change z q + (((t - s q) / (s u - s q) : ℝ) : ℂ) * (z u - z q) =
    l.1 + (t : ℂ) * l.2
  have hdiff : z u - z q = ((s u - s q : ℝ) : ℂ) * l.2 := by
    dsimp only [z]
    push_cast
    ring
  rw [hdiff, ← mul_assoc, ← ofReal_mul, div_mul_cancel₀ _ hsu]
  dsimp only [z]
  push_cast
  ring

/-- A relatively open patch on a nonzero rational polynomial zero set gives a finite
algebraic line cover of the whole minimal compact restriction. -/
theorem coveredByAlgebraicLines_of_rational_polynomial_open_patch {n : ℕ} (hn : n ≠ 0)
    {r : ℝ} {K U : Set ℂ} (hK : IsCompact K)
    (hinf : ∀ p ∈ K, (restrictedOrbit n r K p).Infinite)
    (hmin : ∀ L : Set ℂ, IsCompact L → L ⊂ K → ∀ p : ℂ, (restrictedOrbit n r L p).Finite)
    (hU : IsOpen U) (hne : (K ∩ U).Nonempty) {P : MvPolynomial (Fin 2) ℚ}
    (hP : P ≠ 0) (hzero : ∀ z ∈ K ∩ U, aeval (planarCoordinates z) P = 0) :
    CoveredByAlgebraicLines K := by
  let Q := map (algebraMap ℚ ℝ) P
  have hQ : Q ≠ 0 := fun h ↦
    hP (map_injective _ (algebraMap ℚ ℝ).injective (h.trans (map_zero _).symm))
  have hQzero (z : ℂ) (hz : z ∈ K ∩ U) : eval (planarCoordinates z) Q = 0 :=
    (eval₂_eq_eval_map _ _ _).symm.trans (hzero z hz)
  obtain ⟨T, hT⟩ := coveredByLines_of_polynomial_open_patch hn hK hinf hmin hU hne hQ hQzero
  let : Nonempty (K ∩ U : Set ℂ) := hne.to_subtype
  let : BaireSpace (K ∩ U : Set ℂ) :=
    (hK.isClosed.isGδ.inter hU.isGδ).baireSpace_of_t2Space_locallyCompactSpace
  let F (l : ℂ × ℂ) : Set (K ∩ U : Set ℂ) := Subtype.val ⁻¹' realAffineLine l
  have hF (l : ℂ × ℂ) : IsClosed (F l) :=
    (isClosed_realAffineLine l).preimage continuous_subtype_val
  have hcover : (⋃ l ∈ (T : Set (ℂ × ℂ)), F l) = univ := by
    apply eq_univ_iff_forall.mpr
    intro z
    obtain ⟨l, hl, t, ht⟩ := hT z z.2.1
    exact mem_iUnion₂.mpr ⟨l, hl, t, ht.symm⟩
  obtain ⟨l, -, z, hz⟩ : ∃ l ∈ T, (interior (F l)).Nonempty := by
    by_contra! h
    have he := interior_biUnion_of_isClosed (fun l _ ↦ hF l) T.finite_toSet.countable
      (fun l hl ↦ (hF l).isNowhereDense_iff.mpr (h l hl))
    rw [hcover, interior_univ] at he
    exact univ_nonempty.ne_empty he
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := F l))
  have hzV : (z : ℂ) ∈ V := show z ∈ Subtype.val ⁻¹' V from hVeq.symm ▸ hz
  have hW : IsOpen (U ∩ V) := hU.inter hV
  have hWne : (K ∩ (U ∩ V)).Nonempty := ⟨z, z.2.1, z.2.2, hzV⟩
  have hline : K ∩ (U ∩ V) ⊆ realAffineLine l := by
    intro x hx
    let y : (K ∩ U : Set ℂ) := ⟨x, hx.1, hx.2.1⟩
    have hy : y ∈ Subtype.val ⁻¹' V := hx.2.2
    have hy' : y ∈ interior (F l) := hVeq ▸ hy
    exact (interior_subset hy' : y ∈ F l)
  have hinfinite : (K ∩ (U ∩ V)).Infinite := by
    refine (infinite_restrictedOrbit_inter_of_isOpen hK hmin (hinf z z.2.1) hW hWne).mono ?_
    intro x (hx : x ∈ restrictedOrbit n r K z ∩ (U ∩ V))
    exact ⟨RestrictedReach.mem hx.1, hx.2⟩
  have hl : l.2 ≠ 0 := by
    intro hl
    apply hinfinite
    apply (finite_singleton l.1).subset
    intro x hx
    obtain ⟨t, rfl⟩ := hline hx
    simp [hl]
  have hQline := eval_eq_zero_on_realAffineLine hinfinite hline
    (fun x hx ↦ hQzero x ⟨hx.1, hx.2.1⟩)
  obtain ⟨a, v, ha, hv, hav⟩ := exists_algebraic_line_of_rational_polynomial hP hl
    (fun x hx ↦ (eval₂_eq_eval_map _ _ _).trans (hQline x hx))
  apply coveredByAlgebraicLines_of_covered_open_patch hn hK hinf hmin hW hWne
  refine ⟨{(a, v)}, ?_, fun x hx ↦ ?_⟩
  · intro m hm
    obtain rfl := Finset.mem_singleton.mp hm
    exact ⟨ha, hv⟩
  · obtain ⟨t, ht⟩ := hav (hline hx)
    exact ⟨(a, v), Finset.mem_singleton_self _, t, ht.symm⟩

/-- In the absence of an algebraic slice walk, seeds with algebraically independent
coordinates over the real algebraic numbers are dense in any minimal compact restriction. -/
theorem dense_algebraicIndependent_of_not_hasAlgebraicSliceWalk {n : ℕ} (hn : n ≠ 0)
    {r : ℝ} (hwalk : ¬ HasAlgebraicSliceWalk n r) {K : Set ℂ} (hK : IsCompact K)
    (hinf : ∀ p ∈ K, (restrictedOrbit n r K p).Infinite)
    (hmin : ∀ L : Set ℂ, IsCompact L → L ⊂ K → ∀ p : ℂ, (restrictedOrbit n r L p).Finite) :
    Dense {z : K | AlgebraicIndependent (↥(algebraicClosure ℚ ℝ)) (planarCoordinates z)} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let T := {P : MvPolynomial (Fin 2) ℚ | P ≠ 0}
  let Z (P : MvPolynomial (Fin 2) ℚ) : Set K := {z | aeval (planarCoordinates z) P = 0}
  have hclosed (P : MvPolynomial (Fin 2) ℚ) : IsClosed (Z P) := by
    have hc : Continuous (fun z : K ↦ eval (planarCoordinates z) (map (algebraMap ℚ ℝ) P)) :=
      (continuous_eval _).comp (continuous_planarCoordinates.comp continuous_subtype_val)
    simpa only [Z, aeval_def, eval₂_eq_eval_map] using isClosed_eq hc continuous_const
  have hinter (P : MvPolynomial (Fin 2) ℚ) (hP : P ∈ T) : interior (Z P) = ∅ := by
    by_contra h
    obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr h
    obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := Z P))
    have hzU : (z : ℂ) ∈ U := show z ∈ Subtype.val ⁻¹' U from hUeq.symm ▸ hz
    refine hwalk
      (hasAlgebraicSliceWalk_of_infinite_restrictedOrbit_algebraic_lines hn ?_ (hinf z z.2))
    refine coveredByAlgebraicLines_of_rational_polynomial_open_patch hn hK hinf hmin hU
      ⟨z, z.2, hzU⟩ hP ?_
    intro x hx
    have hxU : (⟨x, hx.1⟩ : K) ∈ Subtype.val ⁻¹' U := hx.2
    exact interior_subset (hUeq ▸ hxU)
  have hd : Dense (⋂ P ∈ T, (Z P)ᶜ) := dense_biInter_of_isOpen
    (fun P _ ↦ (hclosed P).isOpen_compl) (Set.to_countable T)
    (fun P hP ↦ interior_eq_empty_iff_dense_compl.mp (hinter P hP))
  refine hd.mono fun x hx ↦ ?_
  have h : AlgebraicIndependent ℚ (planarCoordinates x) := by
    refine algebraicIndependent_iff.mpr fun P hP ↦ ?_
    by_contra hp
    exact (mem_iInter₂.mp hx P hp) hP
  exact h.algebraicClosure

/-- When no algebraic slice walk exists, rationally algebraically independent
coordinate pairs are dense in every minimal compact restriction. -/
theorem dense_rat_algebraicIndependent_of_not_hasAlgebraicSliceWalk {n : ℕ} (hn : n ≠ 0)
    {r : ℝ} (hwalk : ¬ HasAlgebraicSliceWalk n r) {K : Set ℂ} (hK : IsCompact K)
    (hinf : ∀ p ∈ K, (restrictedOrbit n r K p).Infinite)
    (hmin : ∀ L : Set ℂ, IsCompact L → L ⊂ K → ∀ p : ℂ, (restrictedOrbit n r L p).Finite) :
    Dense {z : K | AlgebraicIndependent ℚ (planarCoordinates z)} := by
  apply (dense_algebraicIndependent_of_not_hasAlgebraicSliceWalk hn hwalk hK hinf hmin).mono
  intro z hz
  change AlgebraicIndependent (↥(algebraicClosure ℚ ℝ)) (planarCoordinates z) at hz
  exact hz.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℝ)).injective

/-- A nonzero rational polynomial cannot vanish on a relatively open patch of a
minimal compact critical restriction at a transcendental radius. -/
theorem not_polynomial_open_patch_of_transcendental_criticalRadius {n : ℕ} (hn : n ≠ 0)
    (hR : ¬ IsAlgebraic ℚ (criticalRadius n)) {K U : Set ℂ} (hK : IsCompact K)
    (hinf : ∀ p ∈ K, (restrictedOrbit n (criticalRadius n) K p).Infinite)
    (hmin : ∀ L : Set ℂ, IsCompact L → L ⊂ K →
      ∀ p : ℂ, (restrictedOrbit n (criticalRadius n) L p).Finite)
    (hU : IsOpen U) (hne : (K ∩ U).Nonempty) {P : MvPolynomial (Fin 2) ℚ}
    (hP : P ≠ 0) : ¬ ∀ z ∈ K ∩ U, aeval (planarCoordinates z) P = 0 := by
  intro hzero
  exact hR (isAlgebraic_criticalRadius_of_infinite_restrictedOrbit_algebraic_lines hn
    (coveredByAlgebraicLines_of_rational_polynomial_open_patch hn hK hinf hmin hU hne hP hzero)
    (hinf _ hne.choose_spec.1))

/-- In a minimal compact critical restriction at a transcendental radius, the seeds
with algebraically independent coordinates over the real algebraic numbers are dense. -/
theorem dense_algebraicIndependent_of_transcendental_criticalRadius {n : ℕ} (hn : n ≠ 0)
    (hR : ¬ IsAlgebraic ℚ (criticalRadius n)) {K : Set ℂ} (hK : IsCompact K)
    (hinf : ∀ p ∈ K, (restrictedOrbit n (criticalRadius n) K p).Infinite)
    (hmin : ∀ L : Set ℂ, IsCompact L → L ⊂ K →
      ∀ p : ℂ, (restrictedOrbit n (criticalRadius n) L p).Finite) :
    Dense {z : K |
      AlgebraicIndependent (↥(algebraicClosure ℚ ℝ)) (planarCoordinates z)} := by
  exact dense_algebraicIndependent_of_not_hasAlgebraicSliceWalk hn
    (fun h ↦ hR h.isAlgebraic_criticalRadius) hK hinf hmin

/-- An algebraic slice walk gives an infinite restricted orbit in a compact set
covered by finitely many algebraic lines. -/
theorem HasAlgebraicSliceWalk.exists_compact_algebraic_line_restrictedOrbit {n : ℕ} {r : ℝ}
    (h : HasAlgebraicSliceWalk n r) :
    ∃ S : Set ℂ, IsCompact S ∧ CoveredByAlgebraicLines S ∧
      ∃ p, (restrictedOrbit n r S p).Infinite := by
  have hn := h.ne_zero
  obtain ⟨p, V, W, hV, hp, hVa, hreach⟩ := h.hasAlgebraicChord
  let D := diskUnion r r
  let L := realAffineLine (p, V)
  let B := rotationImages n L (n * (W.map List.length).sum)
  have hinf : (restrictedOrbit n r B p).Infinite :=
    infinite_restrictedOrbit_rotationImages_of_chordReach hn hV hreach
  have hpD : p ∈ D := by
    by_contra hpD
    apply hinf ((finite_singleton p).subset ?_)
    intro x hx
    obtain ⟨g, hg, hgx⟩ := restrictedOrbit_subset_orbit n r B p hx
    exact mem_singleton_iff.mpr (hgx ▸ apply_eq_of_notMem_diskUnion hg hpD)
  have hL : CoveredByAlgebraicLines L := by
    refine ⟨{(p, V)}, ?_, ?_⟩
    · intro l hl
      obtain rfl := Finset.mem_singleton.mp hl
      exact ⟨hp, hVa⟩
    · rintro z ⟨t, rfl⟩
      exact ⟨(p, V), Finset.mem_singleton_self _, t, rfl⟩
  obtain ⟨T, hT, hB⟩ := hL.rotationImages hn (n * (W.map List.length).sum)
  let A := ⋃ l ∈ (T : Set (ℂ × ℂ)), realAffineLine l
  let S := A ∩ D
  have hBA : B ⊆ A := by
    intro x hx
    obtain ⟨l, hl, t, ht⟩ := hB x hx
    exact mem_iUnion₂.mpr ⟨l, hl, t, ht.symm⟩
  have hA : IsClosed A :=
    T.finite_toSet.isClosed_biUnion fun l _ ↦ isClosed_realAffineLine l
  have hD : IsCompact D := (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  refine ⟨S, hD.inter_left hA, ⟨T, hT, ?_⟩, p, hinf.mono ?_⟩
  · intro x hx
    obtain ⟨l, hl, t, ht⟩ := mem_iUnion₂.mp hx.1
    exact ⟨l, hl, t, ht.symm⟩
  · intro x (hx : RestrictedReach n r B p x)
    change RestrictedReach n r S p x
    induction hx with
    | self hpB => exact .self ⟨hBA hpB, hpD⟩
    | @step y c _ hc hyc hyB ih =>
      have hyD := apply_mem_diskUnion (diskPerm_mem_GG_of_mem_centers (n := n) (r := r) hc)
        (RestrictedReach.mem ih).2
      rw [diskPerm_apply, diskRotation_of_mem hyc] at hyD
      exact .step ih hc hyc ⟨hBA hyB, hyD⟩

private theorem not_algebraicIndependent_of_mem_algebraic_line {a v z : ℂ}
    (ha : IsAlgebraic ℚ a) (hv : IsAlgebraic ℚ v) (hz : z ∈ realAffineLine (a, v)) :
    ¬ AlgebraicIndependent ℚ (planarCoordinates z) := by
  intro hai
  let F := algebraicClosure ℚ ℝ
  have hF : AlgebraicIndependent F (planarCoordinates z) := hai.algebraicClosure
  let ar : F := ⟨a.re, mem_algebraicClosure_iff.mpr (isAlgebraic_re ha)⟩
  let ai : F := ⟨a.im, mem_algebraicClosure_iff.mpr (isAlgebraic_im ha)⟩
  let vr : F := ⟨v.re, mem_algebraicClosure_iff.mpr (isAlgebraic_re hv)⟩
  let vi : F := ⟨v.im, mem_algebraicClosure_iff.mpr (isAlgebraic_im hv)⟩
  obtain ⟨t, rfl⟩ := hz
  change AlgebraicIndependent F (planarCoordinates (a + (t : ℂ) * v)) at hF
  have hre : (a + (t : ℂ) * v).re = a.re + t * v.re := by simp [add_re, mul_re]
  have him : (a + (t : ℂ) * v).im = a.im + t * v.im := by simp [add_im, mul_im]
  by_cases hvr : v.re = 0
  · let P : MvPolynomial (Fin 2) F := X 0 - C ar
    have hP : aeval (planarCoordinates (a + (t : ℂ) * v)) P = 0 := by
      simp only [P, map_sub, aeval_X, aeval_C]
      change (a + (t : ℂ) * v).re - a.re = 0
      simp [hre, hvr]
    have hz₀ := congrArg (aeval ![a.re + 1, a.im]) (hF.eq_zero_of_aeval_eq_zero P hP)
    simp only [P, map_sub, aeval_X, aeval_C, map_zero] at hz₀
    change a.re + 1 - a.re = 0 at hz₀
    linarith
  · let P : MvPolynomial (Fin 2) F := C vr * (X 1 - C ai) - C vi * (X 0 - C ar)
    have hP : aeval (planarCoordinates (a + (t : ℂ) * v)) P = 0 := by
      simp only [P, map_sub, map_mul, aeval_X, aeval_C]
      change v.re * ((a + (t : ℂ) * v).im - a.im) -
        v.im * ((a + (t : ℂ) * v).re - a.re) = 0
      rw [hre, him]
      ring
    have hz₀ := congrArg (aeval ![a.re, a.im + 1]) (hF.eq_zero_of_aeval_eq_zero P hP)
    simp only [P, map_sub, map_mul, aeval_X, aeval_C, map_zero] at hz₀
    change v.re * (a.im + 1 - a.im) - v.im * (a.re - a.re) = 0 at hz₀
    exact hvr (by linarith [show v.re * (a.im + 1 - a.im) -
      v.im * (a.re - a.re) = v.re by ring])


/-- Algebraic dependence of every point in a compact set supporting an infinite
restricted orbit forces an algebraic slice walk at the same radius. -/
theorem hasAlgebraicSliceWalk_of_compact_algebraic_dependence {n : ℕ} (hn : n ≠ 0) {r : ℝ}
    {S : Set ℂ} (hS : IsCompact S) (hinf : ∃ p, (restrictedOrbit n r S p).Infinite)
    (hdep : ∀ z ∈ S, ¬ AlgebraicIndependent ℚ (planarCoordinates z)) :
    HasAlgebraicSliceWalk n r := by
  by_contra hwalk
  obtain ⟨K, hK, hKne, hKS, hKinf, hKmin⟩ :=
    exists_minimal_compact_restrictedOrbit_subset hn hS hinf
  let : Nonempty K := hKne.to_subtype
  obtain ⟨z, hz⟩ :=
    (dense_rat_algebraicIndependent_of_not_hasAlgebraicSliceWalk hn hwalk hK hKinf hKmin).nonempty
  exact hdep z (hKS z.2) hz

/-- A compact set supporting an infinite critical restricted orbit whose points
all have algebraically dependent real and imaginary coordinates forces algebraicity
of the critical radius. -/
theorem isAlgebraic_criticalRadius_of_compact_algebraic_dependence {n : ℕ} (hn : n ≠ 0)
    {S : Set ℂ} (hS : IsCompact S) (hinf : ∃ p, (restrictedOrbit n (criticalRadius n) S p).Infinite)
    (hdep : ∀ z ∈ S, ¬ AlgebraicIndependent ℚ (planarCoordinates z)) :
    IsAlgebraic ℚ (criticalRadius n) := by
  exact HasAlgebraicSliceWalk.isAlgebraic_criticalRadius
    (hasAlgebraicSliceWalk_of_compact_algebraic_dependence hn hS hinf hdep)

/-- The existence of a compact restriction with an infinite orbit and algebraically
dependent coordinates at every point characterizes algebraic slice walks. -/
theorem exists_compact_algebraic_dependence_iff_hasAlgebraicSliceWalk {n : ℕ} {r : ℝ} :
    (∃ S : Set ℂ, IsCompact S ∧ (∃ p, (restrictedOrbit n r S p).Infinite) ∧
      ∀ z ∈ S, ¬ AlgebraicIndependent ℚ (planarCoordinates z)) ↔ HasAlgebraicSliceWalk n r := by
  constructor
  · rintro ⟨S, hS, ⟨p, hp⟩, hdep⟩
    have hn : n ≠ 0 := by
      rintro rfl
      apply hp ((finite_singleton p).subset ?_)
      intro x (hx : RestrictedReach 0 r S p x)
      induction hx with
      | self => exact mem_singleton _
      | step _ _ _ _ ih => rwa [rotation_zero]
    exact hasAlgebraicSliceWalk_of_compact_algebraic_dependence hn hS ⟨p, hp⟩ hdep
  · intro h
    obtain ⟨S, hS, ⟨T, hT, hcover⟩, hp⟩ := h.exists_compact_algebraic_line_restrictedOrbit
    refine ⟨S, hS, hp, fun z hz ↦ ?_⟩
    obtain ⟨l, hl, t, ht⟩ := hcover z hz
    exact not_algebraicIndependent_of_mem_algebraic_line (hT l hl).1 (hT l hl).2 ⟨t, ht.symm⟩

/-- At the critical radius, an algebraic slice walk exists exactly when the radius
is algebraic and some normalized infinite switch walk lies on finitely many lines. -/
theorem hasAlgebraicSliceWalk_criticalRadius_iff_finite_line_switch_walk {n : ℕ} :
    HasAlgebraicSliceWalk n (criticalRadius n) ↔ IsAlgebraic ℚ (criticalRadius n) ∧
      ∃ p, HasFiniteLineSwitchWalk n (criticalRadius n) p := by
  constructor
  · intro h
    obtain ⟨S, -, ⟨T, -, hcover⟩, p, hp⟩ := h.exists_compact_algebraic_line_restrictedOrbit
    obtain ⟨a, c, hzero, ha, hc, hactive, hstep, -, hline⟩ :=
      exists_infinite_switch_walk_of_infinite_restrictedOrbit h.ne_zero ⟨T, hcover⟩ hp
    exact ⟨h.isAlgebraic_criticalRadius, p, a, c, hzero, ha, hc, hactive, hstep, hline⟩
  · rintro ⟨hR, p, a, c, hzero, hinf, hc, hactive, hstep, hline⟩
    have hn : n ≠ 0 := by
      rintro rfl
      have hpos (i : ℕ) : a i = c i := by
        induction i with
        | zero => exact hzero
        | succ i ih =>
          obtain ⟨k, hk⟩ := hstep i
          simp only [Nat.cast_zero, div_zero, neg_zero, exp_zero, one_pow, one_mul] at hk
          linear_combination hk + ih
      refine hinf (((finite_singleton rightCenter).insert leftCenter).subset ?_)
      rintro _ ⟨i, rfl⟩
      exact hpos i ▸ hc i
    obtain ⟨V, b, d, hV, hVa, hb, hd, hactive', hstep', hf, -⟩ :=
      exists_parallel_slice_walk_of_finite_line_cover hn hinf hc hactive hstep hline
    exact ⟨p, V, b, d, hV, hVa, hb, hd, hactive', hstep', hf, fun i ↦
      (isAlgebraic_criticalRadius_iff_isAlgebraic_slice_height
        hn hV hb hd hactive' hstep' hf i).mp hR⟩

/-- At each quartic order, a compact restriction of the critical dynamics supports
an infinite orbit and has algebraically dependent coordinates at every point. -/
theorem exists_compact_algebraic_dependence_of_mem_quartic_orders {n : ℕ}
    (hn : n ∈ ({5, 8, 10, 12} : Finset ℕ)) :
    ∃ S : Set ℂ, IsCompact S ∧ (∃ p, (restrictedOrbit n (criticalRadius n) S p).Infinite) ∧
      ∀ z ∈ S, ¬ AlgebraicIndependent ℚ (planarCoordinates z) := by
  exact exists_compact_algebraic_dependence_iff_hasAlgebraicSliceWalk.mpr
    (hasAlgebraicSliceWalk_criticalRadius_of_mem_quartic_orders hn)

end TDCSG.CriticalRadius

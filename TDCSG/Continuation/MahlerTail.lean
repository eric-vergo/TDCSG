/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MahlerBasic
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.LinearCombination

/-!
# Rigidity of a polynomial relation on a tail of the power orbit
-/

@[expose] public section

noncomputable section

namespace TDCSG.Continuation.Mahler

open Filter Polynomial

variable {b : ℕ} {x y : ℝ} {r q : ℚ[X]} {P : (ℚ[X])[X]}

/-- A nonzero polynomial difference has degree a positive multiple of the base. -/
theorem natDegree_coboundary (hb : 2 ≤ b) (hr : r ≠ 0) (he : r = q - q.comp (X ^ b)) :
    r.natDegree = q.natDegree * b ∧ 0 < q.natDegree := by
  have hq : 0 < q.natDegree := by
    by_contra! h
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h), C_comp, sub_self] at he
    exact hr he
  refine ⟨?_, hq⟩
  rw [he, ← expand_eq_comp_X_pow, natDegree_sub_eq_right_of_natDegree_lt, natDegree_expand]
  rw [natDegree_expand]
  exact lt_mul_of_one_lt_right hq hb

theorem X_ne_coboundary (hb : 2 ≤ b) (q : ℚ[X]) : X ≠ q - q.comp (X ^ b) := by
  intro he
  obtain ⟨hd, hq⟩ := natDegree_coboundary hb X_ne_zero he
  rw [natDegree_X] at hd
  exact (lt_mul_of_one_lt_right hq hb).not_ge (hd ▸ hq)

/-- A rational function with polynomial difference under substitution is a polynomial. -/
theorem polynomial_of_difference (hb : 2 ≤ b) {U V : ℚ[X]} (hV : V ≠ 0)
    (h : U.comp (X ^ b) * V = V.comp (X ^ b) * (U - r * V)) :
    ∃ q : ℚ[X], U = V * q ∧ r = q - q.comp (X ^ b) := by
  obtain ⟨u, v, g, hc, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors' U V hV
  obtain ⟨hg, hv⟩ := mul_ne_zero_iff.mp hV
  let E := expand ℚ b
  have hE {p : ℚ[X]} (hp : p ≠ 0) : E p ≠ 0 := (expand_ne_zero (by omega : 0 < b)).mpr hp
  change E (g * u) * (g * v) = E (g * v) * (g * u - r * (g * v)) at h
  rw [map_mul, map_mul] at h
  have he : E u * v = E v * (u - r * v) := by
    apply mul_left_cancel₀ (mul_ne_zero (hE hg) hg)
    linear_combination h
  have hd : E v ∣ v :=
    ((isRelPrime_iff_isCoprime.mp hc).symm.map E.toRingHom).dvd_of_dvd_mul_left
      ⟨u - r * v, he⟩
  have hd' : v.natDegree * b ≤ v.natDegree := by
    rw [← natDegree_expand]
    exact natDegree_le_of_dvd hd hv
  have hdeg : v.natDegree = 0 := by
    by_contra! hpos
    exact (lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hpos) hb).not_ge hd'
  have hu : IsUnit v := isUnit_iff_degree_eq_zero.mpr (by
    rw [degree_eq_natDegree hv, hdeg, Nat.cast_zero])
  obtain ⟨q, rfl⟩ := hu.dvd (a := u)
  refine ⟨q, (mul_assoc ..).symm, ?_⟩
  rw [map_mul] at he
  apply mul_left_cancel₀ (mul_ne_zero (hE hv) hv)
  change E v * v * r = E v * v * (q - E q)
  linear_combination he

private theorem coeff_taylor_pred {R : Type*} [CommRing R] (f : R[X]) (a : R)
    (hf : 0 < f.natDegree) :
    (taylor a f).coeff (f.natDegree - 1) =
      f.coeff (f.natDegree - 1) + f.natDegree * f.leadingCoeff * a := by
  have hd := natDegree_hasseDeriv_le f (f.natDegree - 1)
  have hs : 1 + (f.natDegree - 1) = f.natDegree := by omega
  rw [taylor_coeff, eval_eq_sum_range' (n := 2) (by omega)]
  simp [Finset.sum_range_succ, hasseDeriv_coeff, hs, Nat.choose_symm hf]

private theorem eq_zero_of_orbit (hb : 2 ≤ b) (hx : x ∈ Set.Ioo (0 : ℝ) 1) {p : ℝ[X]}
    (h : ∀ᶠ j : ℕ in atTop, p.eval (x ^ b ^ j) = 0) : p = 0 := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 h
  have hi : Function.Injective (fun j : ℕ ↦ x ^ b ^ (n + j)) :=
    (pow_right_strictAnti₀ hx.1 hx.2).injective.comp
      ((pow_right_strictMono₀ (show 1 < b from hb)).injective.comp (add_right_injective n))
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨j, rfl⟩
  exact (hn _ (Nat.le_add_right n j)).trans eval_zero.symm

/-- Constant in the second variable cannot give a nonzero relation. -/
theorem zeroTail.natDegree_pos (h : zeroTail b r x y P) (hb : 2 ≤ b)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hP : P ≠ 0) : 0 < P.natDegree := by
  by_contra! hd
  obtain ⟨p, rfl⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
  have hp : p.map (algebraMap ℚ ℝ) = 0 := by
    apply eq_zero_of_orbit hb hx
    filter_upwards [h] with j hj
    rw [eval₂_C] at hj
    rw [eval_map]
    exact hj
  exact hP (by rw [(Polynomial.map_eq_zero _).mp hp, C_0])

/-- Passing one step forward on the orbit substitutes `X ^ b` and subtracts `r`. -/
theorem zeroTail.step (h : zeroTail b r x y P) :
    zeroTail b r x y (taylor (-r) (P.map (expand ℚ b).toRingHom)) := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 h
  apply eventually_atTop.2
  refine ⟨n, fun j hj ↦ ?_⟩
  have hm : (aeval (x ^ b ^ j)).toRingHom.comp (expand ℚ b).toRingHom =
      (aeval (x ^ b ^ (j + 1)) : ℚ[X] →ₐ[ℚ] ℝ).toRingHom := by
    apply RingHom.ext
    intro p
    change aeval (x ^ b ^ j) (p.comp (X ^ b)) = aeval (x ^ b ^ (j + 1)) p
    rw [aeval_comp, map_pow, aeval_X, pow_succ, pow_mul]
  have ht : trail b r x y (j + 1) = trail b r x y j - aeval (x ^ b ^ j) r := by
    simp [trail, Finset.sum_range_succ, sub_sub]
  rw [taylor_apply, eval₂_comp, eval₂_add, eval₂_X, eval₂_C, eval₂_map, hm, map_neg,
    ← sub_eq_add_neg]
  exact ht ▸ hn (j + 1) (by omega)

private theorem minimal_cross {Q : (ℚ[X])[X]}
    (h : zeroTail b r x y P) (hQ : zeroTail b r x y Q)
    (hd : Q.natDegree = P.natDegree) (hp : 0 < P.natDegree)
    (hmin : ∀ F, F ≠ 0 → zeroTail b r x y F → P.natDegree ≤ F.natDegree) :
    C P.leadingCoeff * Q = C Q.leadingCoeff * P := by
  let F := C P.leadingCoeff * Q - C Q.leadingCoeff * P
  by_contra hn
  have hF : zeroTail b r x y F := by
    filter_upwards [h, hQ] with j hj hj'
    simp only [F, eval₂_sub, eval₂_mul, hj, hj', mul_zero, sub_self]
  have hlt : F.natDegree ≤ P.natDegree - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_sub, coeff_C_mul, coeff_C_mul]
    rcases (show P.natDegree ≤ k by omega).eq_or_lt with rfl | hlt
    · rw [coeff_natDegree, ← hd, coeff_natDegree, mul_comm, sub_self]
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hlt), coeff_eq_zero_of_natDegree_lt hlt,
      mul_zero, mul_zero, sub_self]
  have := hmin F (sub_ne_zero.mpr hn) hF
  omega

private theorem minimal_coboundary
    (hb : 2 ≤ b) (h : zeroTail b r x y P) (hp : 0 < P.natDegree)
    (hmin : ∀ F, F ≠ 0 → zeroTail b r x y F → P.natDegree ≤ F.natDegree) :
    ∃ q : ℚ[X], r = q - q.comp (X ^ b) := by
  let E := (expand ℚ b).toRingHom
  have hi : Function.Injective E := expand_injective (by omega : 0 < b)
  have hd := natDegree_map_eq_of_injective hi P
  have hl := leadingCoeff_map_of_injective hi P
  have hc := minimal_cross h h.step ((natDegree_taylor ..).trans hd) hp hmin
  have hk := congrArg (fun F : (ℚ[X])[X] ↦ F.coeff ((P.map E).natDegree - 1)) hc
  let A := P.leadingCoeff
  let B := P.coeff (P.natDegree - 1)
  have he : A * (E B + P.natDegree * E A * (-r)) = E A * B := by
    rw [coeff_C_mul, coeff_C_mul, leadingCoeff_taylor, coeff_taylor_pred _ _ (hd.symm ▸ hp),
      coeff_map, hd, hl] at hk
    exact hk
  have hA : A ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp)
  have hs : (P.natDegree : ℚ[X]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hf : E (-B) * (P.natDegree * A) =
      E (P.natDegree * A) * (-B - r * (P.natDegree * A)) := by
    rw [map_neg, map_mul, map_natCast]
    linear_combination -(P.natDegree : ℚ[X]) * he
  obtain ⟨q, _, hq⟩ := polynomial_of_difference hb (mul_ne_zero hs hA) hf
  exact ⟨q, hq⟩

/-- A nonzero relation on any tail forces a polynomial difference. The starting
point need not be algebraic, and the proposed sum need not be a limit. -/
theorem zeroTail.coboundary (h : zeroTail b r x y P) (hb : 2 ≤ b)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hP : P ≠ 0) : ∃ q : ℚ[X], r = q - q.comp (X ^ b) := by
  classical
  have he : ∃ n : ℕ, ∃ F, F ≠ 0 ∧ zeroTail b r x y F ∧ F.natDegree = n :=
    ⟨P.natDegree, P, hP, h, rfl⟩
  obtain ⟨F, hF, htail, hd⟩ := Nat.find_spec he
  apply minimal_coboundary hb htail (htail.natDegree_pos hb hx hF)
  intro Q hQ hq
  rw [hd]
  exact Nat.find_min' he ⟨Q, hQ, hq, rfl⟩

/-- The single monomial case includes the dyadic series at any interior real argument. -/
theorem no_zeroTail_X (hb : 2 ≤ b) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ¬∃ P, P ≠ 0 ∧ zeroTail b X x y P := by
  rintro ⟨P, hP, h⟩
  obtain ⟨q, hq⟩ := h.coboundary hb hx hP
  exact X_ne_coboundary hb q hq

/-- For a polynomial difference the remainder lies on a vertical translate of the graph of
`q`. This uses only a finite telescoping sum. -/
theorem trail_coboundary (he : r = q - q.comp (X ^ b)) (x y : ℝ) (j : ℕ) :
    trail b r x y j = y - aeval x q + aeval (x ^ b ^ j) q := by
  have h := Finset.sum_range_sub' (fun i ↦ aeval (x ^ b ^ i) q) j
  simp only [pow_zero, pow_one, pow_succ, pow_mul] at h
  rw [trail, he]
  simp only [map_sub, aeval_comp, map_pow, aeval_X]
  rw [h, sub_sub_eq_add_sub, add_sub_right_comm]

private theorem eval₂_eq (s t : ℝ) (P : (ℚ[X])[X]) :
    P.eval₂ (aeval s).toRingHom t = aevalAeval s t P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, map_mul, map_pow,
      aevalAeval_C, aevalAeval_Y]
    rfl

private theorem eval_graph (q : ℚ[X]) (z s : ℝ) (P : (ℚ[X])[X]) :
    ((Bivariate.swap (taylor q P)).map (aeval z).toRingHom).eval s =
      P.eval₂ (aeval s).toRingHom (z + aeval s q) := by
  rw [eval_map, eval₂_eq, Bivariate.aevalAeval_swap, ← eval₂_eq, taylor_apply, eval₂_comp,
    eval₂_add, eval₂_X, eval₂_C]
  rfl

private theorem zeroTail.graph (h : zeroTail b r x y P)
    (hb : 2 ≤ b) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (he : r = q - q.comp (X ^ b)) :
    (Bivariate.swap (taylor q P)).map (aeval (y - aeval x q)).toRingHom = 0 := by
  apply eq_zero_of_orbit hb hx
  filter_upwards [h] with j hj
  rwa [eval_graph, ← trail_coboundary he]

/-- Every relation holding eventually already holds on the whole orbit. -/
theorem zeroTail.all (h : zeroTail b r x y P)
    (hb : 2 ≤ b) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (j : ℕ) :
    P.eval₂ (aeval (x ^ b ^ j)).toRingHom (trail b r x y j) = 0 := by
  by_cases hP : P = 0
  · rw [hP, eval₂_zero]
  obtain ⟨q, he⟩ := h.coboundary hb hx hP
  rw [trail_coboundary he, ← eval_graph, h.graph hb hx he, eval_zero]

/-- For any choice of `q`, the offset of its graph is algebraic. -/
theorem zeroTail.algebraic_sub (h : zeroTail b r x y P) (hb : 2 ≤ b)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hP : P ≠ 0) (he : r = q - q.comp (X ^ b)) :
    IsAlgebraic ℚ (y - aeval x q) := by
  let Q := Bivariate.swap (taylor q P)
  have hQ : Q ≠ 0 := Bivariate.swap.map_ne_zero_iff.mpr (mt (taylor_eq_zero ..).mp hP)
  refine ⟨Q.leadingCoeff, leadingCoeff_ne_zero.mpr hQ, ?_⟩
  have hh := congrArg (fun F : ℝ[X] ↦ F.coeff Q.natDegree) (h.graph hb hx he)
  rw [coeff_map, coeff_zero] at hh
  exact hh

/-- An algebraic translate of a polynomial graph gives a nonzero relation at every step.
This direction also works at the endpoints. -/
theorem exists_zeroTail_of_algebraic_sub (he : r = q - q.comp (X ^ b))
    (hz : IsAlgebraic ℚ (y - aeval x q)) :
    ∃ P, P ≠ 0 ∧ zeroTail b r x y P := by
  obtain ⟨f, hf, hz⟩ := hz
  refine ⟨taylor (-q) (f.map C), mt (taylor_eq_zero ..).mp (Polynomial.map_ne_zero hf), ?_⟩
  apply Eventually.of_forall
  intro j
  rw [trail_coboundary he, taylor_apply, eval₂_comp, eval₂_add, eval₂_X, eval₂_C,
    map_neg, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, add_neg_cancel_right, eval₂_map]
  change f.eval₂ ((aeval (x ^ b ^ j)).toRingHom.comp C) (y - aeval x q) = 0
  have hc : (aeval (x ^ b ^ j)).toRingHom.comp C = algebraMap ℚ ℝ := by
    apply RingHom.ext
    intro c
    exact aeval_C _ _
  rw [hc]
  exact hz

/-- The full test at a specified starting value. -/
theorem exists_zeroTail_iff (hb : 2 ≤ b) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ P, P ≠ 0 ∧ zeroTail b r x y P) ↔
      ∃ q : ℚ[X], r = q - q.comp (X ^ b) ∧ IsAlgebraic ℚ (y - aeval x q) := by
  constructor
  · rintro ⟨P, hP, h⟩
    obtain ⟨q, he⟩ := h.coboundary hb hx hP
    exact ⟨q, he, h.algebraic_sub hb hx hP he⟩
  rintro ⟨q, he, hz⟩
  exact exists_zeroTail_of_algebraic_sub he hz

/-- With a free starting value, polynomial differences are the exact exceptional class. -/
theorem exists_start_iff (hb : 2 ≤ b) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ y P, P ≠ 0 ∧ zeroTail b r x y P) ↔ ∃ q : ℚ[X], r = q - q.comp (X ^ b) := by
  constructor
  · rintro ⟨y, P, hP, h⟩
    exact h.coboundary hb hx hP
  rintro ⟨q, he⟩
  exact ⟨aeval x q, exists_zeroTail_of_algebraic_sub he ⟨X, X_ne_zero, by simp⟩⟩

end TDCSG.Continuation.Mahler

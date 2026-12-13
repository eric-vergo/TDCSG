/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalInwardPersistence
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Finset.DenselyOrdered
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Tactic.Linarith

/-!
# Nonnegative relations among critical half-widths

For a finite family in a rational vector space, failure of strict separation from
a subspace forces a nonnegative rational relation modulo the subspace. We eliminate
one rational coordinate at a time. Applied to the algebraic reals, this yields a
positive algebraic sum of half-widths at the threshold for interval persistence.
-/

public section

namespace TDCSG.CriticalRadius.IntervalSystem

open Set IntermediateField

variable {ι κ V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Cancel the coordinate read by `f` between elements with opposite signs. -/
private def cancelCoord (f : V →ₗ[ℚ] ℚ) (p : V × V) : V :=
  (f p.1)⁻¹ • p.1 + (-(f p.2)⁻¹) • p.2

private theorem exists_positive_adjustment (f g : V →ₗ[ℚ] ℚ) (S : Set V) (hS : S.Finite)
    (hz : ∀ x ∈ S, f x = 0 → 0 < g x)
    (hp : ∀ x ∈ S, 0 < f x → ∀ y ∈ S, f y < 0 → 0 < g (cancelCoord f (x, y))) :
    ∃ t : ℚ, ∀ x ∈ S, 0 < (g + t • f) x := by
  let bound (x : V) := -g x / f x
  have hl := (hS.sep fun x ↦ 0 < f x).image bound
  have hu := (hS.sep fun x ↦ f x < 0).image bound
  have hlt : ∀ l ∈ bound '' {x ∈ S | 0 < f x}, ∀ u ∈ bound '' {x ∈ S | f x < 0}, l < u := by
    rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩ _ ⟨y, ⟨hy, hy'⟩, rfl⟩
    have h := hp x hx hx' y hy hy'
    simp only [cancelCoord, map_add, map_smul, smul_eq_mul, neg_mul, ← sub_eq_add_neg] at h
    simp only [bound, neg_div, neg_lt_neg_iff]
    simpa only [div_eq_mul_inv, mul_comm] using sub_pos.mp h
  obtain ⟨t, ht, ht'⟩ := hl.exists_between' hu hlt
  refine ⟨t, fun x hx ↦ ?_⟩
  rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rcases lt_trichotomy 0 (f x) with h | h | h
  · have hb : -g x / f x < t := ht _ ⟨x, ⟨hx, h⟩, rfl⟩
    linarith only [(div_lt_iff₀ h).mp hb]
  · simpa only [← h, mul_zero, add_zero] using hz x hx h.symm
  · have hb : t < -g x / f x := ht' _ ⟨x, ⟨hx, h⟩, rfl⟩
    linarith only [(lt_div_iff_of_neg h).mp hb]

/-- A finite subset of a cone disjoint from `K` admits a strictly positive rational
functional vanishing on `K`. The finite set `B` spans the required directions modulo `K`. -/
private theorem finite_separation_aux (K : Submodule ℚ V) (P : V → Prop)
    (hK : ∀ x, P x → x ∉ K)
    (hP : ∀ x y, P x → P y → ∀ a b : ℚ, 0 < a → 0 < b → P (a • x + b • y))
    (B : Finset V) (S : Set V) (hS : S.Finite) (hp : ∀ x ∈ S, P x)
    (hspan : ∀ x ∈ S, x ∈ K ⊔ Submodule.span ℚ (B : Set V)) :
    ∃ g : V →ₗ[ℚ] ℚ, K ≤ LinearMap.ker g ∧ ∀ x ∈ S, 0 < g x := by
  classical
  induction B using Finset.induction_on generalizing S with
  | empty =>
    refine ⟨0, by simp, fun x hx ↦ ?_⟩
    exact (hK x (hp x hx) (by simpa using hspan x hx)).elim
  | @insert v B _ ih =>
    let W := K ⊔ Submodule.span ℚ (B : Set V)
    let U := Submodule.span ℚ ({v} : Set V) ⊔ W
    have hsub (x : V) (hx : x ∈ S) : x ∈ U := by
      simpa only [U, W, Finset.coe_insert, Submodule.span_insert,
        sup_left_comm K] using hspan x hx
    by_cases hv : v ∈ W
    · have hle : U ≤ W := sup_le ((Submodule.span_singleton_le_iff_mem ..).mpr hv) le_rfl
      exact ih S hS hp fun x hx ↦ hle (hsub x hx)
    obtain ⟨f, hfv, hf⟩ := Submodule.exists_le_ker_of_notMem hv
    have hreduce (x : V) (hx : x ∈ U) (hz : f x = 0) : x ∈ W := by
      obtain ⟨y, hy, z, hz', rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [map_add, map_smul, smul_eq_mul, show f z = 0 from hf hz', add_zero] at hz
      rw [(mul_eq_zero.mp hz).resolve_right hfv, zero_smul, zero_add]
      exact hz'
    -- Retain the zero-coordinate constraints and pair every lower bound with every upper bound.
    let T := {x ∈ S | f x = 0} ∪
      cancelCoord f '' ({x ∈ S | 0 < f x} ×ˢ {x ∈ S | f x < 0})
    have hT : T.Finite := (hS.sep _).union (((hS.sep _).prod (hS.sep _)).image _)
    have hmem (x : V) (hx : x ∈ T) : P x ∧ x ∈ W := by
      rcases hx with ⟨hx, hz⟩ | ⟨⟨a, b⟩, ⟨⟨ha, ha'⟩, hb, hb'⟩, rfl⟩
      · exact ⟨hp x hx, hreduce x (hsub x hx) hz⟩
      · refine ⟨hP a b (hp a ha) (hp b hb) _ _ (inv_pos.mpr ha')
          (neg_pos.mpr (inv_lt_zero.mpr hb')), hreduce _ ?_ ?_⟩
        · exact U.add_mem (U.smul_mem _ (hsub a ha)) (U.smul_mem _ (hsub b hb))
        · simp only [cancelCoord, map_add, map_smul, smul_eq_mul, neg_mul,
            inv_mul_cancel₀ ha'.ne', inv_mul_cancel₀ hb'.ne, add_neg_cancel]
    obtain ⟨g, hg, hpos⟩ := ih T hT (fun x hx ↦ (hmem x hx).1) (fun x hx ↦ (hmem x hx).2)
    obtain ⟨t, ht⟩ := exists_positive_adjustment f g S hS
      (fun x hx hz ↦ hpos x (Or.inl ⟨hx, hz⟩)) (fun x hx hx' y hy hy' ↦
        hpos _ (Or.inr ⟨(x, y), ⟨⟨hx, hx'⟩, hy, hy'⟩, rfl⟩))
    refine ⟨g + t • f, ?_, ht⟩
    intro x hx
    have hfx : f x = 0 := hf ((show K ≤ W from le_sup_left) hx)
    have hgx : g x = 0 := hg hx
    simp [LinearMap.mem_ker, hfx, hgx]

/-- If a rational subspace contains no positive nonnegative rational combination of a finite
family of positive reals, a linear map vanishing on that subspace is negative on the family. -/
theorem exists_negative_of_no_nonneg_combination_mem_submodule [Fintype ι]
    (K : Submodule ℚ ℝ) (b : ι → ℝ) (hb : ∀ i, 0 < b i)
    (h : ∀ q : ι → ℚ, (∀ i, 0 ≤ q i) → 0 < ∑ i, q i • b i → (∑ i, q i • b i) ∉ K) :
    ∃ D : ℝ →ₗ[ℚ] ℝ, (∀ x ∈ K, D x = 0) ∧ ∀ i, D (b i) < 0 := by
  classical
  let P (x : ℝ) := 0 < x ∧ ∃ q : ι → ℚ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i • b i) = x
  have hK (x : ℝ) (hx : P x) : x ∉ K := by
    obtain ⟨hpos, q, hq, rfl⟩ := hx
    exact h q hq hpos
  have hP (x y : ℝ) (hx : P x) (hy : P y) (a c : ℚ) (ha : 0 < a) (hc : 0 < c) :
      P (a • x + c • y) := by
    obtain ⟨hx, q, hq, rfl⟩ := hx
    obtain ⟨hy, r, hr, rfl⟩ := hy
    refine ⟨add_pos (smul_pos ha hx) (smul_pos hc hy), fun i ↦ a * q i + c * r i,
      fun i ↦ add_nonneg (mul_nonneg ha.le (hq i)) (mul_nonneg hc.le (hr i)), ?_⟩
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  have hp : ∀ x ∈ range b, P x := by
    rintro _ ⟨i, rfl⟩
    refine ⟨hb i, fun j ↦ if j = i then 1 else 0, fun j ↦ ?_, ?_⟩
    · by_cases hji : j = i <;> simp [hji]
    · simp [ite_smul]
  have hB := finite_range b
  have hspan (x : ℝ) (hx : x ∈ range b) :
      x ∈ K ⊔ Submodule.span ℚ (hB.toFinset : Set ℝ) := by
    rw [hB.coe_toFinset]
    exact (show Submodule.span ℚ (range b) ≤ K ⊔ _ from le_sup_right)
      (Submodule.subset_span hx)
  obtain ⟨g, hg, hpos⟩ := finite_separation_aux K P hK hP hB.toFinset _ hB hp hspan
  refine ⟨-((Algebra.linearMap ℚ ℝ).comp g), ?_, ?_⟩
  · intro x hx
    have hz : g x = 0 := hg hx
    simp [hz]
  · intro i
    have hgi : 0 < g (b i) := hpos _ (mem_range_self i)
    simpa using neg_neg_of_pos (show (0 : ℝ) < (g (b i) : ℝ) by exact_mod_cast hgi)

/-- If no nonnegative rational combination of half-widths has positive algebraic value,
a common velocity moves every symmetric interval inward. -/
theorem exists_negative_of_no_nonneg_combination [Fintype ι] (b : ι → ℝ)
    (hb : ∀ i, 0 < b i)
    (h : ∀ q : ι → ℚ, (∀ i, 0 ≤ q i) → 0 < ∑ i, q i • b i →
      ¬ IsAlgebraic ℚ (∑ i, q i • b i)) :
    ∃ D : ℝ →ₗ[ℚ] ℝ, (∀ x, IsAlgebraic ℚ x → D x = 0) ∧ ∀ i, D (b i) < 0 := by
  let K := (algebraicClosure ℚ ℝ).toSubalgebra.toSubmodule
  obtain ⟨D, hD, hneg⟩ := exists_negative_of_no_nonneg_combination_mem_submodule K b hb
    fun q hq hpos hmem ↦ h q hq hpos (mem_algebraicClosure_iff.mp hmem)
  exact ⟨D, fun x hx ↦ hD x (mem_algebraicClosure_iff.mpr hx), hneg⟩

/-- When no rational-linear map vanishing on algebraic numbers makes all positive
half-widths move inward, a convex combination has positive algebraic value. -/
theorem exists_pos_isAlgebraic_convex_combination_of_no_inward_velocity [Fintype ι]
    (b : ι → ℝ) (hb : ∀ i, 0 < b i)
    (h : ∀ D : ℝ →ₗ[ℚ] ℝ, (∀ x, IsAlgebraic ℚ x → D x = 0) → (∀ i, D (b i) < 0) → False) :
    ∃ q : ι → ℚ, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
      0 < ∑ i, q i • b i ∧ IsAlgebraic ℚ (∑ i, q i • b i) := by
  have hraw : ∃ q : ι → ℚ, (∀ i, 0 ≤ q i) ∧ 0 < ∑ i, q i • b i ∧
      IsAlgebraic ℚ (∑ i, q i • b i) := by
    by_contra! hno
    obtain ⟨D, hD, hhi⟩ := exists_negative_of_no_nonneg_combination b hb hno
    exact h D hD hhi
  obtain ⟨q, hq, hval, halg⟩ := hraw
  have hsum : 0 < ∑ i, q i := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < q i := by
      by_contra! h
      have hz (i : ι) : q i = 0 := le_antisymm (h i) (hq i)
      simp [hz] at hval
    exact Finset.sum_pos' (fun i _ ↦ hq i) ⟨i, Finset.mem_univ _, hi⟩
  let c := (∑ i, q i)⁻¹
  have hc : 0 < c := inv_pos.mpr hsum
  refine ⟨fun i ↦ c * q i, fun i ↦ mul_nonneg hc.le (hq i), ?_, ?_⟩
  · rw [← Finset.mul_sum, inv_mul_cancel₀ hsum.ne']
  · simp only [mul_smul, ← Finset.smul_sum]
    refine ⟨smul_pos hc hval, ?_⟩
    rw [Rat.smul_def]
    exact (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) c).mul halg

private theorem exists_common_denominator [Finite ι] (q : ι → ℚ) (hq : ∀ i, 0 ≤ q i) :
    ∃ d : ℕ, 0 < d ∧ ∃ n : ι → ℕ, ∀ i, (n i : ℚ) = d * q i := by
  let := Fintype.ofFinite ι
  let d := ∏ i, (q i).den
  have hd : 0 < d := Finset.prod_pos fun i _ ↦ (q i).den_pos
  have hn (i : ι) : ∃ m : ℕ, (m : ℚ) = d * q i := by
    obtain ⟨k, hk⟩ : (q i).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨k * (q i).num.toNat, ?_⟩
    rw [hk, Nat.cast_mul, Nat.cast_mul, mul_comm ((q i).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
    exact congrArg ((k : ℚ) * ·) (by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hq i)))
  choose n hn using hn
  exact ⟨d, hd, n, hn⟩

variable [Fintype ι] [Finite κ] (G : IntervalSystem ι κ)

/-- If any positive uniform erosion destroys all infinite components, the positive symmetric
half-widths at zero have a rational convex combination with positive algebraic value. -/
theorem exists_pos_isAlgebraic_convex_combination_halfWidths
    (hsym : ∀ i, G.lo i = -G.hi i) (hpos : ∀ i, 0 < G.hi i)
    (ha : ∀ e, IsAlgebraic ℚ (G.shift e))
    (hinf : ∃ v, (G.comp (G.edges 0) v).Infinite)
    (hfin : ∀ t > 0, ∀ v, (G.comp (G.edges t) v).Finite) :
    ∃ q : ι → ℚ, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
      0 < ∑ i, q i • G.hi i ∧ IsAlgebraic ℚ (∑ i, q i • G.hi i) := by
  refine exists_pos_isAlgebraic_convex_combination_of_no_inward_velocity G.hi hpos ?_
  intro D hD hhi
  have hin : G.Inward D := ⟨hD, fun i ↦ by rw [hsym, map_neg]; exact neg_pos.mpr (hhi i), hhi⟩
  obtain ⟨t, ht, v, hv⟩ := G.exists_pos_infinite_component_of_inward hin ha hinf
  exact hv (hfin t ht v)

/-- At a critical system of positive symmetric windows, a sum of the half-widths with
natural-number coefficients has positive algebraic value. -/
theorem exists_pos_isAlgebraic_sum_halfWidths
    (hsym : ∀ i, G.lo i = -G.hi i) (hpos : ∀ i, 0 < G.hi i)
    (ha : ∀ e, IsAlgebraic ℚ (G.shift e))
    (hinf : ∃ v, (G.comp (G.edges 0) v).Infinite)
    (hfin : ∀ t > 0, ∀ v, (G.comp (G.edges t) v).Finite) :
    ∃ n : ι → ℕ, 0 < ∑ i, n i • G.hi i ∧ IsAlgebraic ℚ (∑ i, n i • G.hi i) := by
  obtain ⟨q, hq, _, hval, halg⟩ :=
    G.exists_pos_isAlgebraic_convex_combination_halfWidths hsym hpos ha hinf hfin
  obtain ⟨d, hd, n, hn⟩ := exists_common_denominator q hq
  have heq : (∑ i, n i • G.hi i) = (d : ℚ) • ∑ i, q i • G.hi i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_smul, ← hn]
    simp [Rat.smul_def]
  refine ⟨n, ?_⟩
  rw [heq]
  refine ⟨smul_pos (by exact_mod_cast hd) hval, ?_⟩
  rw [Rat.smul_def]
  exact (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (d : ℚ)).mul halg

end TDCSG.CriticalRadius.IntervalSystem

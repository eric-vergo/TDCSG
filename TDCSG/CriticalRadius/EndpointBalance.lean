/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.AsymmetricSlices
public import TDCSG.CriticalRadius.MandatoryHeights
import TDCSG.CriticalRadius.IntervalPositiveWidths
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finset.DenselyOrdered

/-!
# Balanced rational weights on recurrent slice endpoints

A sufficiently small translation of the longitudinal origin leaves both endpoint distances
positive. Choose the translation outside the rational span of the widths and the algebraic
numbers. The inward test supplies a rational convex combination of the translated distances
with algebraic value. The translation must cancel, so each side receives half the weight.
-/

public section

namespace TDCSG.CriticalRadius

open Complex Filter Set
open scoped Real

/-- Split the prescribed weight at each height between eligible endpoints. The total on
each side is one half. The predicate takes `false` for the left and `true` for the right. -/
@[expose] def HasBalancedEndpointWeights (S : Finset ℝ) (q : ℝ → ℚ) (P : ℝ → Bool → Prop) :
    Prop :=
  ∃ l u : ℝ → ℚ, (∑ z ∈ S, l z) = 1 / 2 ∧ (∑ z ∈ S, u z) = 1 / 2 ∧
    ∀ z ∈ S, 0 ≤ l z ∧ 0 ≤ u z ∧ l z + u z = q z ∧
      (0 < l z → P z false) ∧ (0 < u z → P z true)

namespace HasBalancedEndpointWeights

variable {S : Finset ℝ} {q : ℝ → ℚ} {P Q : ℝ → Bool → Prop}

/-- Eligibility may be enlarged independently at each height in the support. -/
theorem mono (h : HasBalancedEndpointWeights S q P)
    (hp : ∀ z ∈ S, ∀ b, P z b → Q z b) : HasBalancedEndpointWeights S q Q := by
  obtain ⟨l, u, hl, hu, hw⟩ := h
  refine ⟨l, u, hl, hu, fun z hz ↦ ?_⟩
  obtain ⟨hl₀, hu₀, hsum, hl', hu'⟩ := hw z hz
  exact ⟨hl₀, hu₀, hsum, (hp z hz false).comp hl', (hp z hz true).comp hu'⟩

/-- A positive weight requires at least one eligible endpoint. -/
theorem exists_endpoint (h : HasBalancedEndpointWeights S q P)
    {z : ℝ} (hz : z ∈ S) (hp : 0 < q z) : ∃ b, P z b := by
  obtain ⟨l, u, -, -, hw⟩ := h
  obtain ⟨-, -, hsum, hl, hu⟩ := hw z hz
  rcases lt_or_ge 0 (l z) with h | h
  · exact ⟨false, hl h⟩
  · exact ⟨true, hu (by linarith only [h, hp, hsum])⟩

/-- Any subset that misses one side altogether has weight at most one half. -/
theorem sum_le_half (h : HasBalancedEndpointWeights S q P)
    {T : Finset ℝ} (ht : T ⊆ S) {b : Bool} (hb : ∀ z ∈ T, ¬ P z b) :
    ∑ z ∈ T, q z ≤ 1 / 2 := by
  obtain ⟨l, u, hl, hu, hw⟩ := h
  cases b
  · rw [← hu]
    refine (Finset.sum_le_sum (g := u) ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg ht fun z hz _ ↦ (hw z hz).2.1)
    intro z hz
    obtain ⟨-, -, hsum, he, -⟩ := hw z (ht hz)
    rw [← hsum]
    exact add_le_of_nonpos_left (le_of_not_gt fun hp ↦ hb z hz (he hp))
  · rw [← hl]
    refine (Finset.sum_le_sum (g := l) ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg ht fun z hz _ ↦ (hw z hz).1)
    intro z hz
    obtain ⟨-, -, hsum, -, he⟩ := hw z (ht hz)
    rw [← hsum]
    exact add_le_of_nonpos_right (le_of_not_gt fun hp ↦ hb z hz (he hp))

end HasBalancedEndpointWeights

-- Avoid all translations that could occur with nonzero coefficient in a relation.
private theorem exists_generic_translation {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) :
    ∃ γ > 0, (∀ i, γ < w i) ∧ ∀ (q : ι → ℚ) (d : ℚ),
      IsAlgebraic ℚ ((∑ i, (q i : ℝ) * w i) + d * γ) → d = 0 := by
  let A := {x : ℝ | IsAlgebraic ℚ x}
  let : Countable A := (Algebraic.countable ℚ ℝ).to_subtype
  let f (u : A × (ι → ℚ) × ℚ) := ((u.1 : ℝ) - ∑ i, (u.2.1 i : ℝ) * w i) / u.2.2
  have hf := countable_range f
  obtain ⟨b, hb, hbw⟩ := (finite_singleton (0 : ℝ)).exists_between' (finite_range w)
    (by rintro _ h _ ⟨i, rfl⟩; exact (mem_singleton_iff.mp h).trans_lt (hw i))
  have hsub : ¬ Ioo 0 b ⊆ range f :=
    fun h ↦ (hb 0 (mem_singleton _)).not_ge (Cardinal.Real.Ioo_countable_iff.mp (hf.mono h))
  obtain ⟨γ, hγ, hn⟩ := not_subset.mp hsub
  refine ⟨γ, hγ.1, fun i ↦ hγ.2.trans (hbw _ (mem_range_self i)), fun q d ha ↦ ?_⟩
  by_contra hd
  refine hn ⟨(⟨_, ha⟩, q, d), ?_⟩
  simp only [f, add_sub_cancel_left, mul_div_cancel_left₀ γ (Rat.cast_ne_zero.mpr hd : (d : ℝ) ≠ 0)]

-- Express a sum over eligible endpoints as two sums over heights, extending by zero.
private theorem endpoint_sum {M : Type*} [AddCommMonoid M] {S : Finset ℝ}
    {T : Finset (ℝ × Bool)} (ht : T ⊆ S ×ˢ Finset.univ) (q : T → ℚ)
    (b : ℝ × Bool → ℚ) (hb : ∀ i : T, b i = q i) (hz : ∀ i ∉ T, b i = 0)
    (f : ℝ × Bool → ℚ → M) (hf : ∀ i, f i 0 = 0) :
    (∑ i : T, f i (q i)) =
      (∑ z ∈ S, f (z, true) (b (z, true))) + ∑ z ∈ S, f (z, false) (b (z, false)) := by
  simp only [← hb]
  rw [Finset.sum_coe_sort T (fun i ↦ f i (b i)), Finset.sum_subset ht,
    Finset.sum_product]
  · simp only [Fintype.sum_bool, Finset.sum_add_distrib]
  · intro i _ hi
    rw [hz i hi, hf]

private theorem exists_balanced_relation (S : Finset ℝ) (P : ℝ → Bool → Prop) (w : ℝ → ℝ)
    (hp : ∀ z ∈ S, 0 < w z)
    (hno : ∀ (γ : ℝ) (D : ℝ →ₗ[ℚ] ℝ), (∀ t, IsAlgebraic ℚ t → D t = 0) →
      ∃ z ∈ S, ∃ b : Bool, P z b ∧ 0 ≤ D (w z + if b then γ else -γ)) :
    ∃ q : ℝ → ℚ, HasBalancedEndpointWeights S q P ∧
      IsAlgebraic ℚ (∑ z ∈ S, (q z : ℝ) * w z) := by
  classical
  obtain ⟨γ, hγ, hsmall, hfree⟩ :=
    exists_generic_translation (fun z : S ↦ w z) (fun z ↦ hp z z.property)
  let T := (S ×ˢ (Finset.univ : Finset Bool)).filter fun i ↦ P i.1 i.2
  have ht : T ⊆ S ×ˢ Finset.univ := Finset.filter_subset _ _
  let d (i : ℝ × Bool) := w i.1 + if i.2 then γ else -γ
  have hd (i : T) : 0 < d i := by
    have h := hsmall ⟨_, (Finset.mem_product.mp (ht i.property)).1⟩
    unfold d
    split
    · exact add_pos (hγ.trans h) hγ
    · exact sub_pos.mpr h
  have hno' (D : ℝ →ₗ[ℚ] ℝ) (hD : ∀ t, IsAlgebraic ℚ t → D t = 0)
      (hneg : ∀ i : T, D (d i) < 0) : False := by
    obtain ⟨z, hz, s, hs, hle⟩ := hno γ D hD
    exact hle.not_gt (hneg ⟨(z, s), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hz, Finset.mem_univ _⟩, hs⟩⟩)
  obtain ⟨a, ha, hsum, -, halg⟩ :=
    IntervalSystem.exists_pos_isAlgebraic_convex_combination_of_no_inward_velocity
      (fun i : T ↦ d i) hd hno'
  let b (i : ℝ × Bool) := if hi : i ∈ T then a ⟨i, hi⟩ else 0
  have hb (i : T) : b i = a i := dite_eq_left i.property
  have hz (i : ℝ × Bool) (hi : i ∉ T) : b i = 0 := dite_eq_right hi
  have hb₀ (i : ℝ × Bool) : 0 ≤ b i := by
    unfold b
    split
    · exact ha _
    · exact le_rfl
  have hel (z : ℝ) (s : Bool) (h : 0 < b (z, s)) : P z s := by
    have hi : (z, s) ∈ T := by_contra fun hn ↦ h.ne' (hz _ hn)
    exact (Finset.mem_filter.mp hi).2
  let l (z : ℝ) := b (z, false)
  let u (z : ℝ) := b (z, true)
  let q (z : ℝ) := l z + u z
  let δ := (∑ z ∈ S, u z) - ∑ z ∈ S, l z
  have heq : (∑ i : T, a i • d i) = (∑ z ∈ S, (q z : ℝ) * w z) + δ * γ := by
    rw [endpoint_sum ht a b hb hz (fun i c ↦ c • d i) (fun _ ↦ zero_smul ℚ _)]
    simp only [q, l, u, δ, d, Rat.smul_def, ↓reduceIte, Bool.false_eq_true,
      Rat.cast_add, Rat.cast_sub, Rat.cast_sum, add_mul, sub_mul, mul_add, mul_neg,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_mul]
    abel
  rw [heq] at halg
  have hδ : δ = 0 := hfree (fun z ↦ q z) δ (by
    rw [Finset.sum_coe_sort S (fun z ↦ (q z : ℝ) * w z)]
    exact halg)
  have htotal : (∑ z ∈ S, u z) + ∑ z ∈ S, l z = 1 :=
    (endpoint_sum ht a b hb hz (fun _ c ↦ c) (fun _ ↦ rfl)).symm.trans hsum
  rw [hδ, Rat.cast_zero, zero_mul, add_zero] at halg
  unfold δ at hδ
  exact ⟨q, ⟨l, u, by linarith only [hδ, htotal], by linarith only [hδ, htotal],
    fun z _ ↦ ⟨hb₀ _, hb₀ _, rfl, hel _ _, hel _ _⟩⟩, halg⟩

variable {n : ℕ} (hn : n ≠ 0) {p V : ℂ} (hV : ‖V‖ = 1) {a c : ℕ → ℂ}
  (hinf : (range a).Infinite) (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
  (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
  (hstep : ∀ i, ∃ k : ℕ,
    exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
  (hf : (range fun i ↦ ((a i - p) / V).im).Finite)

include hn hV hinf hcenter hactive hstep hf

/-- Every infinite critical walk on finitely many parallel slices admits a normalized
width relation supported on recurrent endpoints, with equal weight on each side. -/
theorem exists_balanced_width_support_of_parallel_slices
    {Y : ℝ} (j : ℕ) (hY : IsAlgebraic ℚ (((a j - p) / V).im - Y)) :
    ∃ (S : Finset ℝ) (q : ℝ → ℚ), IsNormalizedWidthSupport (criticalRadius n) Y S q ∧
      HasBalancedEndpointWeights S q (RecurrentSliceEndpoint (criticalRadius n) p V a) := by
  let r := criticalRadius n
  let T := (hf.sep (fun z ↦ z ^ 2 < r ^ 2)).toFinset
  let w (z : ℝ) := √(r ^ 2 - z ^ 2)
  have ht (z : ℝ) : z ∈ T ↔ z ∈ (range fun i ↦ ((a i - p) / V).im) ∧ z ^ 2 < r ^ 2 :=
    (hf.sep _).mem_toFinset
  have hp (z : ℝ) (hz : z ∈ T) : 0 < w z := Real.sqrt_pos.mpr (sub_pos.mpr ((ht z).mp hz).2)
  have hno (γ : ℝ) (D : ℝ →ₗ[ℚ] ℝ) (hD : ∀ t, IsAlgebraic ℚ t → D t = 0) :
      ∃ z ∈ T, ∃ b : Bool, RecurrentSliceEndpoint r p V a z b ∧
        0 ≤ D (w z + if b then γ else -γ) := by
    obtain ⟨z, hz, b, he, hle⟩ := exists_nonneg_velocity_recurrent_slice_endpoint
      hn hV hinf hcenter hactive hstep hf γ D hD
    obtain ⟨i, hi, -⟩ := (he 1 zero_lt_one).exists
    exact ⟨z, (ht z).mpr ⟨⟨i, hi⟩, hz⟩, b, he, hle⟩
  obtain ⟨q, ⟨l, u, hl, hu, hw⟩, halg⟩ :=
    exists_balanced_relation T (RecurrentSliceEndpoint r p V a) w hp hno
  let S := T.filter (fun z ↦ 0 < q z)
  have hs : S ⊆ T := Finset.filter_subset _ _
  have hz (z : ℝ) (h : z ∈ T) (h' : z ∉ S) : l z = 0 ∧ u z = 0 ∧ q z = 0 := by
    obtain ⟨hl₀, hu₀, hsum, -⟩ := hw z h
    have hq : q z ≤ 0 := le_of_not_gt fun he ↦ h' (Finset.mem_filter.mpr ⟨h, he⟩)
    exact ⟨by linarith only [hl₀, hu₀, hsum, hq], by linarith only [hl₀, hu₀, hsum, hq],
      by linarith only [hl₀, hu₀, hsum, hq]⟩
  have hl' := (Finset.sum_subset hs fun z h h' ↦ (hz z h h').1).trans hl
  have hu' := (Finset.sum_subset hs fun z h h' ↦ (hz z h h').2.1).trans hu
  refine ⟨S, q, ⟨?_, fun z h ↦ ((ht z).mp (hs h)).2, fun _ h ↦ (Finset.mem_filter.mp h).2,
    ?_, ?_⟩, l, u, hl', hu', fun z h ↦ hw z (hs h)⟩
  · intro z h
    obtain ⟨i, rfl⟩ := ((ht z).mp (hs h)).1
    have hVa := isAlgebraic_direction_of_parallel_slices hn hV hinf hcenter hstep hf
    simpa only [sub_add_sub_cancel] using
      (isAlgebraic_sub_slice_heights hn (p := p) hVa hcenter hstep i j).add hY
  · rw [Finset.sum_congr rfl (fun z h ↦ (hw z (hs h)).2.2.1.symm), Finset.sum_add_distrib,
      hl', hu']
    norm_num
  · rw [Finset.sum_subset hs (fun z h h' ↦ by rw [(hz z h h').2.2, Rat.cast_zero, zero_mul])]
    exact halg

/-- At transcendental radius the normalized height weights split between recurrent
endpoints, with exactly half of the weight on each side. -/
theorem IsNormalizedWidthSupport.balanced_endpoints_of_parallel_slices
    {Y : ℝ} {S : Finset ℝ} {q : ℝ → ℚ} (hs : IsNormalizedWidthSupport (criticalRadius n) Y S q)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) (j : ℕ)
    (hY : IsAlgebraic ℚ (((a j - p) / V).im - Y)) :
    HasBalancedEndpointWeights S q (RecurrentSliceEndpoint (criticalRadius n) p V a) := by
  obtain ⟨T, b, ht, hbal⟩ :=
    exists_balanced_width_support_of_parallel_slices hn hV hinf hcenter hactive hstep hf j hY
  have hR : 0 < criticalRadius n :=
    lt_of_le_of_ne (dist_nonneg.trans (hactive j)) (fun h ↦ htr (h ▸ isAlgebraic_zero))
  obtain ⟨rfl, he⟩ := hs.unique ht hR htr
  obtain ⟨l, u, hl, hu, hw⟩ := hbal
  refine ⟨l, u, hl, hu, fun z hz ↦ ?_⟩
  rw [he z hz]
  exact hw z hz

end TDCSG.CriticalRadius

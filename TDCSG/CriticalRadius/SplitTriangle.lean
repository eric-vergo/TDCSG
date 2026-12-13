/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.RaySplit
import TDCSG.CriticalRadius.HeightField
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Triangles of split contacts

Outward witnesses in every direction on a compact subset of a circle give either an
antipodal pair or a triangle containing zero with strictly positive barycentric coordinates.
A switch ray on finitely many parallel slices has finitely many split contacts. At a
transcendental critical radius these contacts cannot include an antipodal pair.
-/

@[expose] public section

open Complex Filter Metric Set
open scoped BigOperators InnerProductSpace Real Topology

namespace TDCSG.CriticalRadius

/-- Three distinct points with zero as a strictly positive barycentric combination. -/
def HasStrictContactTriangle (S : Set ℂ) : Prop :=
  ∃ z₁ ∈ S, ∃ z₂ ∈ S, ∃ z₃ ∈ S, z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ ∧
    ∃ q₁ q₂ q₃ : ℝ, 0 < q₁ ∧ 0 < q₂ ∧ 0 < q₃ ∧
      q₁ + q₂ + q₃ = 1 ∧ q₁ • z₁ + q₂ • z₂ + q₃ • z₃ = 0

private theorem card_le_three_of_affineIndependent {ι : Type*} [Fintype ι] {z : ι → ℂ}
    (hz : AffineIndependent ℝ z) : Fintype.card ι ≤ 3 := by
  have hspan := Submodule.finrank_le (vectorSpan ℝ (range z))
  rw [Complex.finrank_real_complex] at hspan
  exact hz.card_le_finrank_succ.trans (Nat.add_le_add_right hspan 1)

private theorem isCompact_complex_convexHull {S : Set ℂ} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let C (k : Fin 4) (u : Convexity.StdSimplex ℝ (Fin k.val) × (Fin k.val → S)) : ℂ :=
    ∑ i, u.1.weights i • (u.2 i : ℂ)
  have heq : convexHull ℝ S = ⋃ k : Fin 4, range (C k) := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, _, z, w, hz, hind, hw, hsum, hcomb⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hcard := card_le_three_of_affineIndependent hind
      let k : Fin 4 := ⟨Fintype.card ι, by omega⟩
      let e : Fin k.val ≃ ι := (Fintype.equivFin ι).symm
      let s : Convexity.StdSimplex ℝ (Fin k.val) := {
        weights := Finsupp.equivFunOnFinite.symm (w ∘ e)
        nonneg i := (hw (e i)).le
        total := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          exact (e.sum_comp w).trans hsum }
      exact mem_iUnion.2 ⟨k, ⟨(s, fun i ↦ ⟨z (e i), hz (mem_range_self _)⟩),
        (e.sum_comp fun i ↦ w i • z i).trans hcomb⟩⟩
    · intro hx
      obtain ⟨k, u, rfl⟩ := mem_iUnion.1 hx
      exact mem_convexHull_of_exists_fintype u.1.weights (fun i ↦ (u.2 i : ℂ))
        u.1.weights_nonneg u.1.total_of_fintype (fun i ↦ (u.2 i).property) rfl
  rw [heq]
  exact isCompact_iUnion fun k ↦ isCompact_range (by dsimp [C]; fun_prop)

private theorem inner_nonneg_of_outward {z v : ℂ}
    (h : ∀ t : ℝ, 0 ≤ t → ‖z‖ ≤ ‖z + t • v‖) : 0 ≤ ⟪v, z⟫_ℝ := by
  by_contra! hneg
  let t : ℝ := -⟪v, z⟫_ℝ / (‖v‖ ^ 2 + 1)
  have ht : 0 < t := div_pos (neg_pos.mpr hneg) (by positivity)
  have hmul : t * (‖v‖ ^ 2 + 1) = -⟪v, z⟫_ℝ := by
    exact div_mul_cancel₀ _ (by positivity)
  have hs := pow_le_pow_left₀ (norm_nonneg z) (h t ht.le) 2
  rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm v z, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht, mul_pow] at hs
  have hlt : 2 * ⟪v, z⟫_ℝ + t * ‖v‖ ^ 2 < 0 := by linarith
  nlinarith only [hs, mul_neg_of_pos_of_neg ht hlt]

private theorem strictContactTriangle_of_zero_mem_convexHull {r : ℝ} {S : Set ℂ}
    (hr : 0 < r) (hS : S ⊆ sphere 0 r) (hanti : ∀ z ∈ S, -z ∉ S)
    (hzero : (0 : ℂ) ∈ convexHull ℝ S) : HasStrictContactTriangle S := by
  obtain ⟨ι, _, z, q, hz, hind, hq, hsum, hcomb⟩ := eq_pos_convex_span_of_mem_convexHull hzero
  have hzmem (i : ι) : z i ∈ S := hz (mem_range_self i)
  have hnorm (i : ι) : ‖z i‖ = r := by simpa using hS (hzmem i)
  have hcard := card_le_three_of_affineIndependent hind
  have hk : Fintype.card ι = 0 ∨ Fintype.card ι = 1 ∨ Fintype.card ι = 2 ∨ Fintype.card ι = 3 :=
    by omega
  rcases hk with hk | hk | hk | hk
  · let : IsEmpty ι := Fintype.card_eq_zero_iff.mp hk
    simp at hsum
  · let e : Fin 1 ≃ ι := (Fintype.equivFinOfCardEq hk).symm
    have he : q (e 0) • z (e 0) = 0 := by
      simpa [Fin.sum_univ_one] using (e.sum_comp fun i ↦ q i • z i).trans hcomb
    have hne : z (e 0) ≠ 0 := norm_ne_zero_iff.mp ((hnorm _).trans_ne hr.ne')
    exact False.elim (smul_ne_zero (hq _).ne' hne he)
  · let e : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq hk).symm
    have he : q (e 0) • z (e 0) = -(q (e 1) • z (e 1)) := by
      apply eq_neg_of_add_eq_zero_left
      simpa [Fin.sum_univ_two] using (e.sum_comp fun i ↦ q i • z i).trans hcomb
    have hqn := congrArg norm he
    simp only [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (hq _), hnorm] at hqn
    have hqeq := mul_right_cancel₀ hr.ne' hqn
    rw [← smul_neg, ← hqeq] at he
    have hzneg : z (e 0) = -z (e 1) := (smul_right_injective ℂ (hq _).ne') he
    exact False.elim (hanti _ (hzmem (e 1)) (hzneg ▸ hzmem (e 0)))
  · let e : Fin 3 ≃ ι := (Fintype.equivFinOfCardEq hk).symm
    have hinj := hind.injective.comp e.injective
    refine ⟨_, hzmem (e 0), _, hzmem (e 1), _, hzmem (e 2), hinj.ne (by decide),
      hinj.ne (by decide), hinj.ne (by decide), q (e 0), q (e 1), q (e 2), hq _, hq _,
      hq _, ?_, ?_⟩
    · simpa [Fin.sum_univ_three, add_assoc] using (e.sum_comp q).trans hsum
    · simpa [Fin.sum_univ_three, add_assoc] using
        (e.sum_comp fun i ↦ q i • z i).trans hcomb

/-- Outward witnesses in every direction on a compact subset of a circle without an
antipodal pair give three points enclosing zero. -/
theorem exists_strictContactTriangle_of_outward_of_isCompact {r : ℝ} {S : Set ℂ}
    (hr : 0 < r) (hS : S ⊆ sphere 0 r) (hcompact : IsCompact S)
    (hout : ∀ v : ℂ, ∃ z ∈ S, ∀ l : ℝ, 0 ≤ l → r ≤ ‖z + l • v‖)
    (hanti : ∀ z ∈ S, -z ∉ S) : HasStrictContactTriangle S := by
  apply strictContactTriangle_of_zero_mem_convexHull hr hS hanti
  by_contra hzero
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ S) (isCompact_complex_convexHull hcompact).isClosed hzero
  obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ ℂ).surjective f
  obtain ⟨z, hz, hzout⟩ := hout v
  have hznorm : ‖z‖ = r := by simpa using hS hz
  have hnonneg : 0 ≤ ⟪v, z⟫_ℝ := inner_nonneg_of_outward (hznorm.symm ▸ hzout)
  exact ((hf z (subset_convexHull ℝ S hz)).trans (hu.trans_eq (map_zero _))).not_ge hnonneg

/-- Outside the isolation radii, a critical switch ray gives an antipodal pair or a strict
triangle of actual split-contact offsets. -/
theorem IsSwitchRay.exists_antipodal_raySplitContacts_or_strictContactTriangle
    {n : ℕ} {p : ℂ} {a c : ℕ → ℂ} (h : IsSwitchRay n (criticalRadius n) p a c)
    (hr : criticalRadius n ∉ TDCSG.Family.infiniteIsolationRadii n) :
    let S := raySplitContacts n (criticalRadius n) p a c
    (∃ z ∈ S, -z ∈ S) ∨ HasStrictContactTriangle S := by
  let S := raySplitContacts n (criticalRadius n) p a c
  by_cases hanti : ∃ z ∈ S, -z ∈ S
  · exact Or.inl hanti
  obtain ⟨E, hE, hsub, hout⟩ := h.exists_isCompact_subset_raySplitContacts hr
  obtain ⟨j, hj⟩ := h.exists_strict_tail
  have hrpos := dist_nonneg.trans_lt (hj j le_rfl)
  obtain ⟨z₁, h₁, z₂, h₂, z₃, h₃, htriangle⟩ :=
    exists_strictContactTriangle_of_outward_of_isCompact hrpos
      (fun z hz ↦ by simpa using (hsub hz).1) hE hout
      (fun z hz hneg ↦ hanti ⟨z, hsub hz, hsub hneg⟩)
  exact Or.inr ⟨z₁, hsub h₁, z₂, hsub h₂, z₃, hsub h₃, htriangle⟩

/-- The physical label of any limit of a switch ray lies in the set of disk centres. -/
theorem IsSwitchRay.center_mem_of_mem_closure_tail {n : ℕ} {r : ℝ}
    {p z d : ℂ} {a c : ℕ → ℂ} (h : IsSwitchRay n r p a c) {j : ℕ}
    (htail : (z, d) ∈ closure ((fun i ↦ (p - a i, c i)) '' Ici j)) :
    d ∈ ({leftCenter, rightCenter} : Set ℂ) := by
  have hclosed := ((finite_singleton rightCenter).insert leftCenter).isClosed.preimage
    (continuous_snd (X := ℂ))
  exact closure_minimal (by rintro _ ⟨i, _, rfl⟩; exact h.center i) hclosed htail

/-- On finitely many parallel slices, the limit of a ray tail is approached by points
of the tail at precisely the limiting height. -/
theorem tail_mem_closure_slice_of_finite_range {p V z d : ℂ} {a c : ℕ → ℂ} {j : ℕ}
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
    (htail : (z, d) ∈ closure ((fun i ↦ (p - a i, c i)) '' Ici j)) :
    (z, d) ∈ closure ((fun i ↦ (p - a i, c i)) ''
      {i | j ≤ i ∧ ((a i - p) / V).im = (-z / V).im}) := by
  let height (w : ℂ × ℂ) := (-w.1 / V).im
  let T := (range fun i ↦ ((a i - p) / V).im) \ {height (z, d)}
  have hheight : Continuous height := by fun_prop
  have hopen : IsOpen (height ⁻¹' Tᶜ) := hf.sdiff.isClosed.isOpen_compl.preimage hheight
  apply closure_mono ?_ (hopen.closure_inter ⟨htail, by simp [T]⟩)
  rintro _ ⟨⟨i, hi, rfl⟩, hi'⟩
  have heq : ((a i - p) / V).im = (-z / V).im := by
    change height (p - a i, c i) ∉ T at hi'
    simpa [T, height, neg_sub, mem_range_self] using hi'
  exact ⟨i, ⟨hi, heq⟩, rfl⟩

/-- On finitely many parallel slices, the signed height of a split contact is a visited
height of the ray. -/
theorem sliceHeight_mem_range_of_mem_raySplitContacts {n : ℕ} {r : ℝ}
    {p V z : ℂ} {a c : ℕ → ℂ} (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
    (hz : z ∈ raySplitContacts n r p a c) :
    (-z / V).im ∈ range (fun i ↦ ((a i - p) / V).im) := by
  obtain ⟨-, d, htail, -⟩ := hz
  obtain ⟨_, i, hi, -⟩ := closure_nonempty_iff.mp
    ⟨_, tail_mem_closure_slice_of_finite_range hf (htail 0)⟩
  exact ⟨i, hi.2⟩

/-- A ray on finitely many parallel slices has finitely many split-contact offsets. -/
theorem finite_raySplitContacts_of_parallel_slices {n : ℕ} {r : ℝ}
    {p V : ℂ} {a c : ℕ → ℂ} (hV : ‖V‖ = 1)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite) :
    (raySplitContacts n r p a c).Finite := by
  classical
  let S := raySplitContacts n r p a c
  let f (z : ℂ) := ((-z / V).im, decide (0 ≤ (-z / V).re))
  have hV₀ : V ≠ 0 := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
  have hs (z : ℂ) (hz : z ∈ S) : (-z / V).re ^ 2 + (-z / V).im ^ 2 = r ^ 2 := by
    have he : ‖-z / V‖ ^ 2 = r ^ 2 := by rw [norm_div, norm_neg, hV, div_one, hz.1]
    rw [Complex.sq_norm, normSq_apply] at he
    simpa only [pow_two] using he
  refine ((hf.prod (finite_univ (α := Bool))).subset (t := f '' S) ?_).of_finite_image ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨sliceHeight_mem_range_of_mem_raySplitContacts hf hz, mem_univ _⟩
  · intro z hz w hw he
    have him : (-z / V).im = (-w / V).im := congrArg Prod.fst he
    have hsign : (0 ≤ (-z / V).re) ↔ (0 ≤ (-w / V).re) :=
      decide_eq_decide.mp (congrArg Prod.snd he)
    have habs : |(-z / V).re| = |(-w / V).re| := by
      apply (sq_eq_sq_iff_abs_eq_abs _ _).mp
      linarith only [hs z hz, hs w hw, congrArg (· ^ 2) him]
    have hre : (-z / V).re = (-w / V).re := by
      by_cases hz' : 0 ≤ (-z / V).re
      · rwa [abs_of_nonneg hz', abs_of_nonneg (hsign.mp hz')] at habs
      · rw [abs_of_neg (lt_of_not_ge hz'), abs_of_neg (lt_of_not_ge (hsign.not.mp hz'))] at habs
        exact neg_injective habs
    exact neg_injective ((div_left_inj₀ hV₀).mp (Complex.ext hre him))

/-- An injective switch ray visits infinitely many pulled-back centres. -/
theorem IsSwitchRay.infinite_range_pulledBack {n : ℕ} {r : ℝ} {p : ℂ}
    {a c : ℕ → ℂ} (h : IsSwitchRay n r p a c) : (range a).Infinite := by
  intro hfin
  refine infinite_range_of_injective h.injective
    ((hfin.prod ((finite_singleton rightCenter).insert leftCenter)).subset ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨mem_range_self i, h.center i⟩

/-- Two antipodal split contacts on finitely many parallel slices force algebraicity of
the critical radius. -/
theorem IsSwitchRay.isAlgebraic_criticalRadius_of_antipodal_raySplitContacts
    {n : ℕ} (hn : n ≠ 0) {p V z : ℂ} {a c : ℕ → ℂ}
    (h : IsSwitchRay n (criticalRadius n) p a c) (hV : ‖V‖ = 1)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
    (hz : z ∈ raySplitContacts n (criticalRadius n) p a c)
    (hneg : -z ∈ raySplitContacts n (criticalRadius n) p a c) :
    IsAlgebraic ℚ (criticalRadius n) := by
  obtain ⟨i, hi⟩ := sliceHeight_mem_range_of_mem_raySplitContacts hf hz
  obtain ⟨j, hj⟩ := sliceHeight_mem_range_of_mem_raySplitContacts hf hneg
  have hVa := isAlgebraic_direction_of_parallel_slices hn hV h.infinite_range_pulledBack
    h.center h.step hf
  have hd := isAlgebraic_sub_slice_heights (p := p) hn hVa h.center h.step i j
  have heq : ((a j - p) / V).im = -((a i - p) / V).im := by
    change ((a i - p) / V).im = (-z / V).im at hi
    change ((a j - p) / V).im = (-(-z) / V).im at hj
    rw [hi, hj, neg_neg, neg_div, neg_im, neg_neg]
  rw [heq, sub_neg_eq_add, ← two_mul] at hd
  have hi' := (isAlgebraic_ratCast ℚ (1 / 2 : ℚ) (A := ℝ)).mul hd
  have hiAlg : IsAlgebraic ℚ (((a i - p) / V).im) := by
    convert hi' using 1
    push_cast
    ring
  exact (isAlgebraic_criticalRadius_iff_isAlgebraic_slice_height hn hV h.infinite_range_pulledBack
    h.center h.active h.step hf i).2 hiAlg

/-- A critical switch ray on finitely many parallel slices has a strict triangle of
split-contact offsets if the radius is transcendental. -/
theorem IsSwitchRay.exists_strictContactTriangle_of_parallel_slices
    {n : ℕ} (hn : n ≠ 0) {p V : ℂ} {a c : ℕ → ℂ}
    (h : IsSwitchRay n (criticalRadius n) p a c) (hV : ‖V‖ = 1)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
    (hr : ¬ IsAlgebraic ℚ (criticalRadius n)) :
    HasStrictContactTriangle (raySplitContacts n (criticalRadius n) p a c) := by
  rcases h.exists_antipodal_raySplitContacts_or_strictContactTriangle
      (fun hmem ↦ hr (TDCSG.Family.isAlgebraic_of_mem_infiniteIsolationRadii hmem)) with
    ⟨z, hz, hneg⟩ | htriangle
  · exact (hr (h.isAlgebraic_criticalRadius_of_antipodal_raySplitContacts hn hV hf hz hneg)).elim
  · exact htriangle

/-- At most two split-contact offsets on a parallel-slice ray imply algebraicity of the
critical radius. -/
theorem IsSwitchRay.isAlgebraic_criticalRadius_of_raySplitContacts_ncard_le_two
    {n : ℕ} (hn : n ≠ 0) {p V : ℂ} {a c : ℕ → ℂ}
    (h : IsSwitchRay n (criticalRadius n) p a c) (hV : ‖V‖ = 1)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
    (hcard : (raySplitContacts n (criticalRadius n) p a c).ncard ≤ 2) :
    IsAlgebraic ℚ (criticalRadius n) := by
  by_contra hr
  obtain ⟨z₁, h₁, z₂, h₂, z₃, h₃, h₁₂, h₁₃, h₂₃, -⟩ :=
    h.exists_strictContactTriangle_of_parallel_slices hn hV hf hr
  have hfin : (raySplitContacts n (criticalRadius n) p a c).Finite :=
    finite_raySplitContacts_of_parallel_slices hV hf
  rw [Set.ncard_eq_toFinset_card _ hfin] at hcard
  exact hcard.not_gt (Finset.two_lt_card_iff.mpr ⟨z₁, z₂, z₃,
    hfin.mem_toFinset.mpr h₁, hfin.mem_toFinset.mpr h₂, hfin.mem_toFinset.mpr h₃, h₁₂, h₁₃, h₂₃⟩)

end TDCSG.CriticalRadius

end

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.InfiniteErasureBasic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# The fidelity limit for a known erasure in infinite logical dimension

Project zero onto the closed convex hull of the environment vectors stacked over
all possible erased positions. A finite set of erased labels can contain all
registers of a tuple only inside a finite box. Bessel's inequality forces the
encoded mass on that box to vanish along the logical basis. Truncating the
projection to those labels therefore bounds the sum of the worst fidelities
by the number of surviving registers.
-/

public section

open Filter Set
open scoped lp RealInnerProductSpace Topology

namespace TDCSG.InfiniteErasure

variable {N : ℕ} {Label H : Type*} [NormedAddCommGroup H]
  {e : ℕ → ℓ²(Fin N → Label, ℂ)} {v : Fin N → ℕ → ℓ²(Label, H)}

private theorem hasSum_sq {ι E : Type*} [NormedAddCommGroup E] (w : ℓ²(ι, E)) :
    HasSum (fun a ↦ ‖w a‖ ^ 2) (‖w‖ ^ 2) := by
  simpa using lp.hasSum_norm (by simp) w

private theorem sum_sq_le {ι E : Type*} [NormedAddCommGroup E]
    (w : ℓ²(ι, E)) (F : Finset ι) : ∑ a ∈ F, ‖w a‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  rw [← (hasSum_sq w).tsum_eq]
  exact (hasSum_sq w).summable.sum_le_tsum F fun _ _ ↦ sq_nonneg _

/-- Bessel's inequality makes the mass on every fixed finite set tend to zero
along the sequence of logical basis states. -/
private theorem tendsto_mass (he : Orthonormal ℂ e) (B : Finset (Fin N → Label)) :
    Tendsto (fun j ↦ ∑ x ∈ B, ‖e j x‖ ^ 2) atTop (𝓝 0) := by
  classical
  apply Summable.tendsto_atTop_zero
  apply summable_sum
  intro x _
  have h := he.inner_products_summable (lp.single 2 x (1 : ℂ))
  simpa only [lp.inner_single_right, RCLike.inner_apply, one_mul, RCLike.norm_conj] using h

private def box (N : ℕ) (F : Finset Label) : Finset (Fin N → Label) :=
  Fintype.piFinset fun _ ↦ F

/-- Outside the finite box at most `N - 1` positions contribute. -/
private theorem count_labels (F : Finset Label) (x : Fin N → Label)
    (f : (Fin N → Label) → ℝ) (hf : 0 ≤ f x) :
    (∑ i, {y : Fin N → Label | y i ∈ F}.indicator f x) ≤
      ((N : ℝ) - 1) * f x + (box N F : Set (Fin N → Label)).indicator f x := by
  classical
  by_cases hx : x ∈ box N F
  · have hx' : ∀ i, x i ∈ F := Fintype.mem_piFinset.mp hx
    simp [indicator, hx, hx']
    ring_nf
    exact le_rfl
  · have hlt : (Finset.univ.filter fun i ↦ x i ∈ F).card < N := by
      conv_rhs => rw [← Fintype.card_fin N, ← Finset.card_univ]
      apply Finset.card_lt_card
      rw [Finset.filter_ssubset]
      simpa [box, Fintype.mem_piFinset] using hx
    have hc : ((Finset.univ.filter fun i ↦ x i ∈ F).card : ℝ) ≤ (N : ℝ) - 1 := by
      rw [le_sub_iff_add_le]
      exact_mod_cast hlt
    have he : (∑ i, {y : Fin N → Label | y i ∈ F}.indicator f x) =
        ∑ _i ∈ Finset.univ.filter (fun i ↦ x i ∈ F), f x := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : x i ∈ F <;> simp [indicator, h]
    rw [he, Finset.sum_const, nsmul_eq_mul, indicator_of_notMem hx, add_zero]
    exact mul_le_mul_of_nonneg_right hc hf

private theorem sum_fibers (F : Finset Label) (i : Fin N) {f : (Fin N → Label) → ℝ}
    (hf : Summable f) :
    ∑ a ∈ F, ∑' x : {x : Fin N → Label // x i = a}, f x.val =
      ∑' x, {y : Fin N → Label | y i ∈ F}.indicator f x := by
  classical
  let g (a : Label) := {x : Fin N → Label | x i = a}.indicator f
  have hg : ∀ a ∈ F, Summable (g a) := fun _ _ ↦ hf.indicator _
  calc
    _ = ∑ a ∈ F, ∑' x, g a x := by
      exact Finset.sum_congr rfl fun a _ ↦ tsum_subtype {x | x i = a} f
    _ = _ := by
      rw [← Summable.tsum_finsetSum hg]
      apply tsum_congr
      intro x
      simp [g, indicator]

private theorem finite_mass_le (he : Orthonormal ℂ e) (hv : FiberBound e v)
    (F : Finset Label) (j : ℕ) :
    ∑ i, ∑ a ∈ F, ‖v i j a‖ ^ 2 ≤ (N : ℝ) - 1 + ∑ x ∈ box N F, ‖e j x‖ ^ 2 := by
  let f (x : Fin N → Label) := ‖e j x‖ ^ 2
  have hf : HasSum f 1 := by simpa [he.1 j] using hasSum_sq (e j)
  let g (i : Fin N) := {y : Fin N → Label | y i ∈ F}.indicator f
  have hg : ∀ i ∈ Finset.univ, Summable (g i) := fun _ _ ↦ hf.summable.indicator _
  let b := (box N F : Set (Fin N → Label)).indicator f
  have hb : Summable b := hf.summable.indicator _
  calc
    _ ≤ ∑ i, ∑' x, g i x := by
      apply Finset.sum_le_sum
      intro i _
      rw [show ∑' x, g i x = _ from (sum_fibers F i hf.summable).symm]
      exact Finset.sum_le_sum fun a _ ↦ hv i j a
    _ = ∑' x, ∑ i, g i x := (Summable.tsum_finsetSum hg).symm
    _ ≤ ∑' x, (((N : ℝ) - 1) * f x + b x) :=
      (summable_sum hg).tsum_le_tsum (fun x ↦ count_labels F x f (sq_nonneg _))
        ((hf.summable.mul_left _).add hb)
    _ = _ := by
      rw [(hf.summable.mul_left _).tsum_add hb, tsum_mul_left, hf.tsum_eq, mul_one]
      unfold b
      rw [← tsum_subtype]
      exact congrArg ((N : ℝ) - 1 + ·) ((box N F).tsum_subtype f)

private noncomputable abbrev Stack (N : ℕ) (Label H : Type*) [NormedAddCommGroup H] :=
  ℓ²(Fin N, ℓ²(Label, H))

private noncomputable def stack (v : Fin N → ℕ → ℓ²(Label, H)) (j : ℕ) : Stack N Label H :=
  ⟨fun i ↦ v i j, (memℓp_gen_iff (by simp)).mpr (hasSum_fintype _).summable⟩

private theorem stack_sq (w : Stack N Label H) :
    ‖w‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 := by
  rw [← (hasSum_sq w).tsum_eq, tsum_fintype]

private theorem stack_le (he : Orthonormal ℂ e) (hv : FiberBound e v) (j : ℕ) :
    ‖stack v j‖ ^ 2 ≤ N := by
  rw [stack_sq]
  change ∑ i, ‖v i j‖ ^ 2 ≤ (N : ℝ)
  have h : Tendsto (fun F : Finset Label ↦ ∑ i, ∑ a ∈ F, ‖v i j a‖ ^ 2)
      atTop (𝓝 (∑ i, ‖v i j‖ ^ 2)) :=
    tendsto_finsetSum _ fun i _ ↦ hasSum_sq (v i j)
  apply le_of_tendsto h
  filter_upwards with F
  have h' := sum_sq_le (e j) (box N F)
  rw [he.1 j] at h'
  linarith only [h', finite_mass_le he hv F j]

variable [InnerProductSpace ℂ H]

private theorem mix_sq (v : Fin N → ℕ → ℓ²(Label, H)) (p : Reference) :
    ‖∑ j ∈ p.support, p.weight j • stack v j‖ ^ 2 = ∑ i, fidelity (v i) p := by
  rw [stack_sq]
  apply Finset.sum_congr rfl
  intro i _
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply]
  rfl

variable [CompleteSpace H]

/-- The pointwise bound `2 ⟪u,v⟫ ≤ ‖u‖² + ‖v‖²` avoids taking square roots.
First let the logical index escape a fixed finite box, then remove the truncation. -/
private theorem small_point (he : Orthonormal ℂ e) (hv : FiberBound e v) :
    ∃ w ∈ closure (convexHull ℝ (range (stack v))), ‖w‖ ^ 2 ≤ (N : ℝ) - 1 := by
  classical
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let K := closure (convexHull ℝ (range (stack v)))
  have hmem (j : ℕ) : stack v j ∈ K :=
    subset_closure (subset_convexHull ℝ _ (mem_range_self j))
  have hconv : Convex ℝ K := (convex_convexHull _ _).closure
  obtain ⟨w, hw, hproj⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨_, hmem 0⟩ isClosed_closure.isComplete hconv 0
  have hmin (j : ℕ) : ‖w‖ ^ 2 ≤ ⟪w, stack v j⟫ := by
    have h := (norm_eq_iInf_iff_real_inner_le_zero hconv hw).mp hproj _ (hmem j)
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
    linarith
  let u (F : Finset Label) : Stack N Label H :=
    ⟨fun i ↦ ∑ a ∈ F, lp.single 2 a (w i a),
      (memℓp_gen_iff (by simp)).mpr (hasSum_fintype _).summable⟩
  have htrunc (F : Finset Label) (j : ℕ) :
      2 * ⟪u F, stack v j⟫ ≤ ‖w‖ ^ 2 + ((N : ℝ) - 1 + ∑ x ∈ box N F, ‖e j x‖ ^ 2) := by
    rw [lp.inner_eq_tsum, tsum_fintype, Finset.mul_sum, stack_sq w]
    refine le_trans ?_ (add_le_add (le_refl _) (finite_mass_le he hv F j))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    change 2 * ⟪∑ a ∈ F, lp.single 2 a (w i a), v i j⟫ ≤ _
    rw [sum_inner, Finset.mul_sum]
    refine le_trans ?_ (add_le_add (sum_sq_le (w i) F) (le_refl _))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [lp.inner_single_left]
    linarith only [norm_sub_sq_real (w i a) (v i j a), sq_nonneg ‖w i a - v i j a‖]
  have hbox (F : Finset Label) :
      2 * ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 + ((N : ℝ) - 1) + 2 * (‖w - u F‖ * Real.sqrt N) := by
    have hlim := (tendsto_mass he (box N F)).const_add
      (‖w‖ ^ 2 + ((N : ℝ) - 1) + 2 * (‖w - u F‖ * Real.sqrt N))
    rw [add_zero] at hlim
    apply ge_of_tendsto hlim
    filter_upwards with j
    have hnorm : ‖stack v j‖ ≤ Real.sqrt N :=
      Real.le_sqrt_of_sq_le (stack_le he hv j)
    have hcs := (le_abs_self ⟪w - u F, stack v j⟫).trans
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)))
    rw [inner_sub_left] at hcs
    linarith only [hmin j, htrunc F j, hcs]
  have hu : Tendsto (fun F ↦ ‖w - u F‖ ^ 2) atTop (𝓝 0) := by
    have hi (i : Fin N) : Tendsto (fun F ↦ ‖(w - u F) i‖ ^ 2) atTop (𝓝 0) := by
      have ht := (tendsto_const_nhds (x := w i)).sub
        (show Tendsto (fun F ↦ u F i) atTop (𝓝 (w i)) from lp.hasSum_single (by simp) (w i))
      simpa using ht.norm.pow 2
    simp_rw [stack_sq]
    simpa using tendsto_finsetSum Finset.univ (fun i _ ↦ hi i)
  have hu' := hu.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hu'
  have hlim := ((hu'.mul_const (Real.sqrt N)).const_mul 2).const_add
    (‖w‖ ^ 2 + ((N : ℝ) - 1))
  have h := ge_of_tendsto hlim (Eventually.of_forall hbox)
  exact ⟨w, hw, by linarith⟩

/-- One finite reference makes the total fidelity over the possible erasures
arbitrarily close to or below `N - 1`. -/
theorem total_fidelity_lt (hN : 0 < N) (he : Orthonormal ℂ e) (hv : FiberBound e v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Reference, ∑ i, fidelity (v i) p < (N : ℝ) - 1 + ε := by
  obtain ⟨w, hw, hw'⟩ := small_point he hv
  have hpos : 0 < (N : ℝ) - 1 + ε := by
    have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hlt : ‖w‖ < Real.sqrt ((N : ℝ) - 1 + ε) := Real.lt_sqrt_of_sq_lt (by linarith)
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp hw _ (isOpen_lt continuous_norm continuous_const) hlt
  rw [convexHull_range_eq_exists_affineCombination] at hy'
  obtain ⟨s, f, hf, hs, rfl⟩ := hy'
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at hy
  refine ⟨⟨s, f, hf, hs⟩, ?_⟩
  rw [← mix_sq]
  exact (pow_lt_pow_left₀ hy (norm_nonneg _) (by decide : 2 ≠ 0)).trans_eq
    (Real.sq_sqrt hpos.le)

/-- The sum of the individual worst fidelities also satisfies the upper bound. -/
theorem sum_worst_fidelity_le (hN : 0 < N) (he : Orthonormal ℂ e) (hv : FiberBound e v) :
    ∑ i, (⨅ p : Reference, fidelity (v i) p) ≤ (N : ℝ) - 1 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨p, hp⟩ := total_fidelity_lt hN he hv hε
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hp.le
  exact ciInf_le ⟨0, forall_mem_range.mpr fun _ ↦ sq_nonneg _⟩ p

/-- Some fixed erased register has worst entanglement fidelity at most `1 - 1/N`
even when restricting the reference to finite Schmidt support. -/
theorem worst_fidelity_le (hN : 0 < N) (he : Orthonormal ℂ e) (hv : FiberBound e v) :
    ∃ i, (⨅ p : Reference, fidelity (v i) p) ≤ 1 - 1 / (N : ℝ) := by
  by_contra! h
  have hs := Finset.sum_lt_sum_of_nonempty
    (show (Finset.univ : Finset (Fin N)).Nonempty from ⟨⟨0, hN⟩, Finset.mem_univ _⟩)
    (fun i _ ↦ h i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_sub, mul_one, mul_one_div_cancel (by positivity)] at hs
  exact (sum_worst_fidelity_le hN he hv).not_gt hs

/-- A countably infinite orthonormal encoding with the fiber bound cannot
have perfect fidelity for all known single erasures. -/
theorem not_perfect (hN : 0 < N) (he : Orthonormal ℂ e) (hv : FiberBound e v) :
    ¬ ∀ i p, fidelity (v i) p = 1 := by
  intro h
  obtain ⟨p, hp⟩ := total_fidelity_lt hN he hv (by norm_num : (0 : ℝ) < 1)
  simp [h] at hp

end TDCSG.InfiniteErasure

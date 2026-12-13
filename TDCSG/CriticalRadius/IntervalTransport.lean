/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalWeights
import TDCSG.CriticalRadius.IntervalAnchors
import Mathlib.MeasureTheory.Group.Integral

/-!
# Mass transport on interval components

At fixed windows with finite components, each vertex distributes its tally evenly among the
vertices of its component. The amount received at an active vertex is the reciprocal of its
component size. Translation invariance equates the two integrals.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalSystem

open MeasureTheory Set
open scoped BigOperators

variable {ι κ : Type*} (G : IntervalSystem ι κ)

private theorem exists_finite_shape_tests [Finite ι] [Finite κ]
    (ha : ∀ e, IsAlgebraic ℚ (G.shift e)) {t : ℝ}
    (hfin : ∀ v, (G.comp (G.edges t) v).Finite) :
    ∃ B : Finset ℝ, (∀ d ∈ B, -d ∈ B) ∧
      (∀ i x j d, (j, d) ∈ G.shape t (i, x) → d ∈ B) ∧
      ∀ i, ∃ S : Set (ℝ × ℝ), S.Finite ∧
        ∀ x y, (∀ p ∈ S, x ∈ Icc p.1 p.2 ↔ y ∈ Icc p.1 p.2) →
          G.shape t (i, x) = G.shape t (i, y) := by
  classical
  obtain ⟨M, hM⟩ := G.exists_uniform_bound_finite_components t
  have hsmall (v : ι × ℝ) : G.Small t v M := ⟨hfin v, hM v (hfin v)⟩
  choose F hF hroot halg hcover hagree using fun i ↦ G.exists_finite_shape_test ha i M
  have hoffsets : (⋃ i, Prod.snd '' F i).Finite := finite_iUnion fun i ↦ (hF i).image _
  let B := hoffsets.toFinset
  refine ⟨B ∪ B.image Neg.neg, ?_, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Neg.neg hd)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_union_left _ (by simpa only [neg_neg] using hb)
  · intro i x j d h
    refine Finset.mem_union_left _ (hoffsets.mem_toFinset.mpr ?_)
    exact mem_iUnion.mpr ⟨i, mem_image_of_mem Prod.snd (hcover i t x (hsmall _) h)⟩
  · intro i
    let endpoints (p : ι × ℝ) := (G.lo p.1 + t - p.2, G.hi p.1 - t - p.2)
    refine ⟨endpoints '' F i, (hF i).image _, fun x y htest ↦ ?_⟩
    have hactive (p : ι × ℝ) (z : ℝ) :
        G.Active t (move z p) ↔ z ∈ Icc (endpoints p).1 (endpoints p).2 := by
      simp [Active, move, endpoints, mem_Icc, le_sub_iff_add_le, add_comm p.2 z]
    refine hagree i t x t y (fun p hp ↦ ?_) (hsmall _)
    rw [hactive, hactive]
    exact htest (endpoints p) (mem_image_of_mem endpoints hp)

open scoped Classical in
private theorem sum_on_shape [Fintype ι] {t : ℝ} (i : ι) (x : ℝ) {B : Finset ℝ}
    (hB : ∀ j d, (j, d) ∈ G.shape t (i, x) → d ∈ B)
    (hfin : (G.comp (G.edges t) (i, x)).Finite) (f : ι × ℝ → ℝ) :
    (∑ j, ∑ d ∈ B, if (j, d) ∈ G.shape t (i, x) then f (move x (j, d)) else 0) =
      ∑ v ∈ hfin.toFinset, f v := by
  classical
  rw [← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_nbij' (move x) (move (-x)) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    exact hfin.mem_toFinset.mpr (G.mem_shape_iff.mp (Finset.mem_filter.mp hp).2)
  · intro v hv
    have hm : move (-x) v ∈ G.shape t (i, x) := ⟨v, hfin.mem_toFinset.mp hv, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hB _ _ hm⟩, hm⟩
  · intro p _
    exact move_neg_move x p
  · intro v _
    simpa only [neg_neg] using move_neg_move (-x) v

variable (r : κ × ℝ → κ × ℝ → Prop)

open scoped Classical in
/-- The amount sent by `(i, x)` to `(j, x + d)`. -/
private noncomputable def send (t : ℝ) (i j : ι) (d x : ℝ) : ℝ :=
  if (j, d) ∈ G.shape t (i, x) then
    G.tallyWith r t (i, x) / ((G.comp (G.edges t) (i, x)).ncard : ℝ)
  else 0

variable [Fintype ι] [Finite κ] [IsStrictTotalOrder (κ × ℝ) r]

/-- For any strict total order of the occurrences, if the tally is determined by finite
interval tests and all components are finite, its integral equals the integral of the weight. -/
theorem integral_tallyWith_eq_integral_weight (ha : ∀ e, IsAlgebraic ℚ (G.shift e)) {t : ℝ}
    (hfin : ∀ v, (G.comp (G.edges t) v).Finite)
    (htest : ∀ i, ∃ S : Set (ℝ × ℝ), S.Finite ∧
      ∀ x y, (∀ p ∈ S, x ∈ Icc p.1 p.2 ↔ y ∈ Icc p.1 p.2) →
        G.tallyWith r t (i, x) = G.tallyWith r t (i, y)) :
    (∑ i, ∫ x : ℝ, G.tallyWith r t (i, x)) = ∑ i, ∫ x : ℝ, G.weight t (i, x) := by
  classical
  obtain ⟨B, hneg, hB, hshape⟩ := G.exists_finite_shape_tests ha hfin
  have hsend (i j : ι) (d : ℝ) : Integrable (G.send r t i j d) := by
    obtain ⟨S, hS, hSread⟩ := htest i
    obtain ⟨T, hT, hTread⟩ := hshape i
    refine integrable_of_interval_tests (l := G.lo i + t) (u := G.hi i - t)
      (hS.union hT) (fun x hx ↦ ?_) (fun x y htests ↦ ?_)
    · have h : ¬ G.Active t (i, x) := hx
      simp [send, tallyWith, h]
    · have htally := hSread x y fun p hp ↦ htests p (Or.inl hp)
      have hshape' := hTread x y fun p hp ↦ htests p (Or.inr hp)
      simp only [send, htally, hshape', G.ncard_comp_eq_of_shape_eq hshape']
  have hout (i : ι) (x : ℝ) : (∑ j, ∑ d ∈ B, G.send r t i j d x) = G.tallyWith r t (i, x) := by
    simp only [send]
    rw [G.sum_on_shape i x (hB i x) (hfin _) (fun _ ↦
      G.tallyWith r t (i, x) / ((G.comp (G.edges t) (i, x)).ncard : ℝ))]
    have hcard : ((G.comp (G.edges t) (i, x)).ncard : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ncard_ne_zero_of_mem mem_comp_self (hfin _))
    rw [Finset.sum_const, nsmul_eq_mul, ← ncard_eq_toFinset_card _ (hfin _),
      mul_div_cancel₀ _ hcard]
  have hin (i : ι) (x : ℝ) : (∑ j, ∑ d ∈ B, G.send r t j i (-d) (x + d)) = G.weight t (i, x) := by
    let c : ℝ := (G.comp (G.edges t) (i, x)).ncard
    calc
      _ = ∑ j, ∑ d ∈ B, if (j, d) ∈ G.shape t (i, x) then G.tallyWith r t (move x (j, d)) / c
          else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
        have hmove : move x (j, d) = (j, x + d) := Prod.ext rfl (add_comm d x)
        have hreturn : move (x + d) (i, -d) = (i, x) := by simp [move, add_comm x d]
        have hback : (i, -d) ∈ G.shape t (j, x + d) ↔ (j, d) ∈ G.shape t (i, x) := by
          rw [G.mem_shape_iff, G.mem_shape_iff, hreturn, hmove]
          exact ⟨fun h ↦ Reach.symm h, fun h ↦ Reach.symm h⟩
        rw [send, hback]
        split_ifs with hp
        · rw [hmove, comp_eq_of_mem (hmove ▸ (G.mem_shape_iff.mp hp))]
        · rfl
      _ = ∑ v ∈ (hfin (i, x)).toFinset, G.tallyWith r t v / c :=
        G.sum_on_shape i x (hB i x) (hfin (i, x)) (fun v ↦ G.tallyWith r t v / c)
      _ = _ := by
        rw [← Finset.sum_div, G.sum_tallyWith r (hfin (i, x))]
        by_cases h : G.Active t (i, x) <;> simp [weight, h, c]
  have integrate_sum (f : ι → ℝ → ℝ → ℝ) (hf : ∀ j d, Integrable (f j d)) :
      (∫ x : ℝ, ∑ j, ∑ d ∈ B, f j d x) = ∑ j, ∑ d ∈ B, ∫ x : ℝ, f j d x := by
    rw [integral_finsetSum _ (fun j _ ↦ integrable_finsetSum B fun d _ ↦ hf j d)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_finsetSum B fun d _ ↦ hf j d
  calc
    _ = ∑ i, ∑ j, ∑ d ∈ B, ∫ x : ℝ, G.send r t i j d x := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [← hout i]
      exact integrate_sum (G.send r t i) (hsend i)
    _ = ∑ i, ∑ j, ∑ d ∈ B, ∫ x : ℝ, G.send r t j i (-d) (x + d) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [integral_add_right_eq_self]
      exact Finset.sum_nbij' Neg.neg Neg.neg hneg hneg
        (fun d _ ↦ neg_neg d) (fun d _ ↦ neg_neg d) (fun d _ ↦ by simp)
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [← hin i]
      symm
      refine integrate_sum (fun j d x ↦ G.send r t j i (-d) (x + d)) (fun j d ↦ ?_)
      exact (measurePreserving_add_right volume d).integrable_comp_of_integrable (hsend j i (-d))

/-- If all components are finite and the tally is determined by finite interval tests, its
integral equals that of the reciprocal component weight. -/
theorem integral_tally_eq_integral_weight [LinearOrder κ]
    (ha : ∀ e, IsAlgebraic ℚ (G.shift e)) {t : ℝ}
    (hfin : ∀ v, (G.comp (G.edges t) v).Finite)
    (htest : ∀ i, ∃ S : Set (ℝ × ℝ), S.Finite ∧
      ∀ x y, (∀ p ∈ S, x ∈ Icc p.1 p.2 ↔ y ∈ Icc p.1 p.2) →
        G.tally t (i, x) = G.tally t (i, y)) :
    (∑ i, ∫ x : ℝ, G.tally t (i, x)) = ∑ i, ∫ x : ℝ, G.weight t (i, x) := by
  exact G.integral_tallyWith_eq_integral_weight G.prior ha hfin htest

end TDCSG.CriticalRadius.IntervalSystem

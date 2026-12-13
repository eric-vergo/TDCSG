/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.PositiveReturns
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Germs of positive returns

A locally finite cover by positive returns to an interior interval only needs to be given on a
dense set. In particular a different return may be given on each side of a point. Compactness
reduces these covers to the finite families used in `PositiveReturns`.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalWalk

open Filter Set
open scoped Topology

/-- A family of positive returns on a dense set forces critical-radius algebraicity when each
punctured neighborhood needs only finitely many choices of return to a fixed interior interval. -/
theorem isAlgebraic_criticalRadius_of_locally_finite_positive_returns_on_dense {ι : Type*}
    {n : ℕ} {V : ℂ} (hV : V ≠ 0) (hValg : IsAlgebraic ℚ V)
    {F : ι → Finset ℂ} {d : ι → ℝ} (h : ℝ →+ ℝ) (hpos : ∀ i, 0 < h (d i))
    (hF : ∀ i z, z ∈ F i → IsAlgebraic ℚ z) (hreal : ∀ i, Realizes n V (d i) (F i))
    {A a b B y : ℝ} (hAa : A < a) (hab : a ≤ b) (hbB : b < B) {S : Set ℝ}
    (hdense : Ioo A B ⊆ closure S)
    (hcover : ∀ x ∈ Ioo A B, ∃ l < x, ∃ u > x, ∃ J : Finset ι,
      ∀ z ∈ S, z ∈ Ioo l u → z ≠ x → ∃ i ∈ J,
        Valid (F i) (criticalRadius n / ‖V‖) y z ∧ z + d i ∈ Icc a b) :
    IsAlgebraic ℚ (criticalRadius n) := by
  classical
  let T (i : ι) := {z | Valid (F i) (criticalRadius n / ‖V‖) y z ∧ z + d i ∈ Icc a b}
  have hclosed (i : ι) : IsClosed (T i) := by
    have hT : T i = (⋂ c ∈ F i, {z | dist (linePoint z y) c ≤ criticalRadius n / ‖V‖}) ∩
        (fun z : ℝ ↦ z + d i) ⁻¹' Icc a b := by
      ext z
      simp only [T, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, Valid]
    have hcont : Continuous (fun z ↦ linePoint z y) :=
      continuous_linePoint.comp (continuous_id.prodMk continuous_const)
    rw [hT]
    exact (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_le (hcont.dist continuous_const) continuous_const).inter
      (isClosed_Icc.preimage (continuous_id.add continuous_const))
  let C (J : Finset ι) := ⋃ i ∈ J, T i
  have hC (J : Finset ι) : IsClosed (C J) := isClosed_biUnion_finset fun i _ ↦ hclosed i
  have hlocal (x : ℝ) (hx : x ∈ Ioo A B) : ∃ J, x ∈ interior (C J) := by
    obtain ⟨l, hl, u, hu, J, hJ⟩ := hcover x hx
    let U := Ioo (max l A) (min u B)
    have hxU : x ∈ U := ⟨max_lt hl hx.1, lt_min hu hx.2⟩
    have hUl : U ⊆ Ioo l u := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
    have hUA : U ⊆ Ioo A B := Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
    have hpunct : U \ {x} ⊆ C J := by
      have hopen : IsOpen (U \ {x}) := isOpen_Ioo.sdiff isClosed_singleton
      intro z hz
      refine closure_minimal ?_ (hC J) (hopen.closure_inter ⟨hdense (hUA hz.1), hz⟩)
      intro w hw
      obtain ⟨i, hi, hwi⟩ := hJ w hw.1 (hUl hw.2.1) (by simpa using hw.2.2)
      exact mem_iUnion₂.mpr ⟨i, hi, hwi⟩
    refine ⟨J, (interior_maximal ?_ isOpen_Ioo) hxU⟩
    intro z hz
    by_cases heq : z = x
    · subst z
      have hmem : x ∈ closure (Ioo (max l A) x) := by
        rw [closure_Ioo hxU.1.ne]
        exact ⟨hxU.1.le, le_rfl⟩
      refine closure_minimal ?_ (hC J) hmem
      intro z hz
      exact hpunct ⟨⟨hz.1, hz.2.trans hxU.2⟩, by simpa using hz.2.ne⟩
    · exact hpunct ⟨hz, by simpa using heq⟩
  let l := (A + a) / 2
  let u := (b + B) / 2
  let K := Icc l u
  have hAl : A < l := by dsimp [l]; linarith only [hAa]
  have hla : l < a := by dsimp [l]; linarith only [hAa]
  have hbu : b < u := by dsimp [u]; linarith only [hbB]
  have huB : u < B := by dsimp [u]; linarith only [hbB]
  have hKsub : K ⊆ Ioo A B := fun _ hz ↦ ⟨hAl.trans_le hz.1, hz.2.trans_lt huB⟩
  obtain ⟨E, hE⟩ := (isCompact_Icc : IsCompact K).elim_finite_subcover
    (fun J ↦ interior (C J)) (fun _ ↦ isOpen_interior) fun x hx ↦
      mem_iUnion.mpr (hlocal x (hKsub hx))
  let D := E.biUnion id
  refine isAlgebraic_criticalRadius_of_positive_returns (ι := D) hV hValg h
    (fun i ↦ hpos i) (fun i ↦ hF i) (fun i ↦ hreal i) (y := y) hla hab hbu fun x hx ↦ ?_
  obtain ⟨J, hJ, hxJ⟩ := mem_iUnion₂.mp (hE (Ioo_subset_Icc_self hx))
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (interior_subset hxJ : x ∈ C J)
  exact ⟨⟨i, Finset.mem_biUnion.mpr ⟨J, hJ, hi⟩⟩, hxi⟩

/-- A fixed positive return on each side of each point of a dense set of visits suffices for
algebraicity. The two returns can differ, and the center point can be omitted from both tests. -/
theorem isAlgebraic_criticalRadius_of_two_sided_positive_return_germs {ι : Type*} {n : ℕ} {V : ℂ}
    (hV : V ≠ 0) (hValg : IsAlgebraic ℚ V)
    {F : ι → Finset ℂ} {d : ι → ℝ} (h : ℝ →+ ℝ) (hpos : ∀ i, 0 < h (d i))
    (hF : ∀ i z, z ∈ F i → IsAlgebraic ℚ z) (hreal : ∀ i, Realizes n V (d i) (F i))
    {A a b B y : ℝ} (hAa : A < a) (hab : a ≤ b) (hbB : b < B) {S : Set ℝ}
    (hdense : Ioo A B ⊆ closure S)
    (hleft : ∀ x ∈ Ioo A B, ∃ l < x, ∃ i, ∀ z ∈ S, z ∈ Ioo l x →
      Valid (F i) (criticalRadius n / ‖V‖) y z ∧ z + d i ∈ Icc a b)
    (hright : ∀ x ∈ Ioo A B, ∃ u > x, ∃ i, ∀ z ∈ S, z ∈ Ioo x u →
      Valid (F i) (criticalRadius n / ‖V‖) y z ∧ z + d i ∈ Icc a b) :
    IsAlgebraic ℚ (criticalRadius n) := by
  classical
  refine isAlgebraic_criticalRadius_of_locally_finite_positive_returns_on_dense
    hV hValg h hpos hF hreal (y := y) hAa hab hbB hdense fun x hx ↦ ?_
  obtain ⟨l, hl, i, hi⟩ := hleft x hx
  obtain ⟨u, hu, j, hj⟩ := hright x hx
  refine ⟨l, hl, u, hu, {i, j}, fun z hzS hz hzx ↦ ?_⟩
  obtain hzx | hzx := hzx.lt_or_gt
  · exact ⟨i, by simp, hi z hzS ⟨hz.1, hzx⟩⟩
  · exact ⟨j, by simp, hj z hzS ⟨hzx, hz.2⟩⟩

/-- Translating words valid on each one-sided germ, with positive shifts into a common interior
interval, force critical-radius algebraicity. A true direction means approaching from above. -/
theorem isAlgebraic_criticalRadius_of_positive_word_return_germs {n : ℕ} (hn : n ≠ 0)
    {V : ℂ} (hV : V ≠ 0) (hValg : IsAlgebraic ℚ V) (h : ℝ →+ ℝ)
    {A a b B y : ℝ} (hAa : A < a) (hab : a ≤ b) (hbB : b < B)
    (hcover : ∀ x ∈ Ioo A B, ∀ positive : Bool, ∃ w : List Letter, ∃ d : ℝ,
      0 < h d ∧ (∀ z, globalWord n w z = z + V * (d : ℂ)) ∧
      ∀ᶠ s in (if positive then 𝓝[>] (0 : ℝ) else 𝓝[<] 0),
        WordValid n (criticalRadius n) w (V * linePoint (x + s) y) (V * linePoint (x + s) y) ∧
        (x + s) + d ∈ Icc a b) : IsAlgebraic ℚ (criticalRadius n) := by
  classical
  let I := Ioo A B × Bool
  choose word d hpos hglob htest using fun i : I ↦ hcover i.1 i.1.property i.2
  choose F hF hreal hvalid using fun i ↦ exists_realizes_word_support hn hV hValg (hglob i)
  have hmove (i : I) (z : ℝ) (hz : WordValid n (criticalRadius n) (word i)
      (V * linePoint z y) (V * linePoint z y)) : Valid (F i) (criticalRadius n / ‖V‖) y z := by
    refine (hvalid i (criticalRadius n / ‖V‖) y z).mpr ?_
    simpa only [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hV)] using hz
  refine isAlgebraic_criticalRadius_of_two_sided_positive_return_germs hV hValg h hpos hF hreal
    (y := y) hAa hab hbB (S := univ) (by simp) ?_ ?_
  · intro x hx
    let i : I := (⟨x, hx⟩, false)
    obtain ⟨s, hs, hsi⟩ := (nhdsLT_basis (0 : ℝ)).eventually_iff.mp (htest i)
    refine ⟨x + s, by linarith only [hs], i, fun z _ hz ↦ ?_⟩
    obtain ⟨ht, hd⟩ := hsi (x := z - x) ⟨by linarith only [hz.1], sub_neg.mpr hz.2⟩
    rw [show x + (z - x) = z by ring] at ht hd
    exact ⟨hmove i z ht, hd⟩
  · intro x hx
    let i : I := (⟨x, hx⟩, true)
    obtain ⟨s, hs, hsi⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp (htest i)
    refine ⟨x + s, by linarith only [hs], i, fun z _ hz ↦ ?_⟩
    obtain ⟨ht, hd⟩ := hsi (x := z - x) ⟨sub_pos.mpr hz.1, by linarith only [hz.2]⟩
    rw [show x + (z - x) = z by ring] at ht hd
    exact ⟨hmove i z ht, hd⟩

end TDCSG.CriticalRadius.IntervalWalk

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalOrbit
public import TDCSG.Family.WordCover
import TDCSG.CriticalRadius.IntervalExamples

/-!
# Interval walks from split chords

A finite translation word cover of a segment gives a chain in line coordinates.
Two covers on a split chord yield an infinite interval walk. At the critical radius,
the existence of a split chord forces the radius to be algebraic.
-/

@[expose] public section

namespace TDCSG.Family

open Complex Metric Set
open TDCSG.CriticalRadius TDCSG.CriticalRadius.IntervalWalk

private theorem globalWord_order_zero (w : List Letter) (z : ℂ) : globalWord 0 w z = z := by
  induction w generalizing z with
  | nil => rfl
  | cons l w ih =>
    rw [globalWord, ih]
    cases l <;> simp [Letter.glob, Letter.factor]

private theorem HasWordCover.order_ne_zero {n M : ℕ} {r : ℝ} {S : Set ℂ} {d : ℂ}
    (h : HasWordCover n r M S d) (hS : S.Nonempty) (hd : d ≠ 0) : n ≠ 0 := by
  rintro rfl
  obtain ⟨p, hp⟩ := hS
  obtain ⟨W, _, hW⟩ := h
  obtain ⟨w, _, hglob, _⟩ := hW p hp
  exact hd (by simpa only [globalWord_order_zero, zero_add] using (hglob 0).symm)

/-- The displacement of a word cover of a nonempty set is algebraic. -/
theorem HasWordCover.isAlgebraic {n M : ℕ} {r : ℝ} {S : Set ℂ} {d : ℂ}
    (h : HasWordCover n r M S d) (hS : S.Nonempty) : IsAlgebraic ℚ d := by
  by_cases hd : d = 0
  · exact hd ▸ isAlgebraic_zero
  have hn := h.order_ne_zero hS hd
  obtain ⟨p, hp⟩ := hS
  obtain ⟨W, _, hW⟩ := h
  obtain ⟨w, _, hglob, _⟩ := hW p hp
  have htrans (t : ℝ) : globalWord n w (d * linePoint (t + 0) 0) =
      d * linePoint (t + 1) 0 := by
    rw [hglob]
    simp only [linePoint, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_zero,
      zero_mul, add_zero]
    ring
  simpa only [sub_zero, Complex.ofReal_one, mul_one] using
    (globalWord_translation_of_endpoints hn hd zero_ne_one (htrans 0) (htrans 1)).1

private theorem related_of_finite_closed_cover {α ι : Type*} [TopologicalSpace α] [Finite ι]
    {S : Set α} (hS : IsPreconnected S) {R : α → α → Prop} (hR : Equivalence R)
    (A : ι → Set α) (hclosed : ∀ i, IsClosed (A i))
    (hcover : ∀ x ∈ S, ∃ i, x ∈ A i)
    (hrel : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, R x y) {x y : α} (hx : x ∈ S) (hy : y ∈ S) : R x y := by
  classical
  let U := ⋃ i : {i // ∃ t ∈ A i, R x t}, A i.1
  let V := ⋃ i : {i // ¬ ∃ t ∈ A i, R x t}, A i.1
  have hU : IsClosed U := isClosed_iUnion_of_finite fun i ↦ hclosed i.1
  have hV : IsClosed V := isClosed_iUnion_of_finite fun i ↦ hclosed i.1
  have hmemU {t : α} (ht : t ∈ U) : R x t := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    obtain ⟨z, hz, hxz⟩ := i.2
    exact hR.trans hxz (hrel i.1 z hz t hi)
  have hmemV {t : α} (ht : t ∈ V) : ¬ R x t := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    exact fun hxt ↦ i.2 ⟨t, hi, hxt⟩
  have hUV : S ⊆ U ∪ V := by
    intro t ht
    obtain ⟨i, hi⟩ := hcover t ht
    by_cases h : ∃ z ∈ A i, R x z
    · exact Or.inl (mem_iUnion_of_mem ⟨i, h⟩ hi)
    · exact Or.inr (mem_iUnion_of_mem ⟨i, h⟩ hi)
  obtain ⟨i, hi⟩ := hcover x hx
  have hxU : x ∈ U := mem_iUnion_of_mem ⟨i, x, hi, hR.refl x⟩ hi
  rcases hUV hy with hyU | hyV
  · exact hmemU hyU
  · obtain ⟨t, _, htU, htV⟩ :=
      isPreconnected_closed_iff.mp hS U V hU hV hUV ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
    exact (hmemV htV (hmemU htU)).elim

private theorem chart_mem_segment {V : ℂ} {x y z t : ℝ} (ht : t ∈ uIcc x z) :
    V * linePoint t y ∈ segment ℝ (V * linePoint x y) (V * linePoint z y) := by
  rw [← segment_eq_uIcc (𝕜 := ℝ)] at ht
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := ht
  have hline : linePoint (a • x + b • z) y = a • linePoint x y + b • linePoint z y := by
    apply Complex.ext
    · simp only [linePoint_re, Complex.add_re, Complex.smul_re]
    · simp only [linePoint_im, Complex.add_im, Complex.smul_im, ← add_smul, hab, one_smul]
  exact ⟨a, b, ha, hb, hab, by rw [hline, mul_add, mul_smul_comm, mul_smul_comm]⟩

private theorem isClosed_valid_phases (F : Finset ℂ) (s y : ℝ) :
    IsClosed {t | Valid F s y t} := by
  have hcont : Continuous (fun t : ℝ ↦ linePoint t y) :=
    continuous_linePoint.comp (continuous_id.prodMk continuous_const)
  have he : {t | Valid F s y t} = ⋂ a ∈ (F : Set ℂ), {t | dist (linePoint t y) a ≤ s} := by
    ext t
    simp [Valid]
  rw [he]
  exact isClosed_biInter fun a _ ↦ isClosed_le (hcont.dist continuous_const) continuous_const

/-- A finite word cover of a segment gives a chain between its endpoints in line coordinates. -/
theorem HasWordCover.chain {n M : ℕ} {r x z y d : ℝ} {V : ℂ}
    (h : HasWordCover n r M (segment ℝ (V * linePoint x y) (V * linePoint z y))
      (V * (d : ℂ)))
    (hn : n ≠ 0) (hV : V ≠ 0) (hValg : IsAlgebraic ℚ V) :
    Chain (Realizes n V d) (r / ‖V‖) y x z := by
  classical
  obtain ⟨W, _, hW⟩ := h
  let T := {w : W // ∀ p, globalWord n w.1 p = p + V * (d : ℂ)}
  choose F hFalg hreal hvalid using
    fun w : T ↦ exists_realizes_word_support hn hV hValg w.2
  refine related_of_finite_closed_cover (R := Chain (Realizes n V d) (r / ‖V‖) y)
    isPreconnected_uIcc
    ⟨fun _ ↦ .refl, Chain.symm, Chain.trans⟩
    (fun w : T ↦ {t | Valid (F w) (r / ‖V‖) y t})
    (fun w ↦ isClosed_valid_phases (F w) _ _) ?_ ?_ left_mem_uIcc right_mem_uIcc
  · intro t ht
    obtain ⟨w, hw, hglob, hwvalid⟩ := hW _ (chart_mem_segment ht)
    let i : T := ⟨⟨w, hw⟩, hglob⟩
    refine ⟨i, (hvalid i _ _ _).mpr ?_⟩
    rwa [div_mul_cancel₀ r (norm_ne_zero_iff.mpr hV)]
  · intro i a ha b hb
    by_cases hab : a = b
    · exact hab ▸ Relation.ReflTransGen.refl
    · exact Chain.single ⟨hab, F i, hreal i, hFalg i, ha, hb⟩

private theorem HasSplitChord.exists_covered {n M : ℕ} {r ε : ℝ} (h : HasSplitChord n r M ε) :
    ∃ (V : ℂ) (S : Finset ℝ) (w x y : ℝ), V ≠ 0 ∧ IsAlgebraic ℚ V ∧
      (∀ d ∈ S, 0 < d) ∧ (∀ d ∈ S, IsAlgebraic ℚ d) ∧
      HasInfiniteComponent S w ∧ Covered n V S r y x w := by
  classical
  obtain ⟨p, u, v, hu, ⟨a, ha, hai, hv⟩, _, hU, hV⟩ := h
  have hU₀ : (segment ℝ p (p + v)).Nonempty := ⟨p, left_mem_segment ℝ _ _⟩
  have hV₀ : (segment ℝ p (p + u)).Nonempty := ⟨p, left_mem_segment ℝ _ _⟩
  have hn := hU.order_ne_zero hU₀ hu
  have hua := hU.isAlgebraic hU₀
  have hva := hV.isAlgebraic hV₀
  have hveq : v = (a : ℂ) * u := hv
  have haa : IsAlgebraic ℚ a := by
    apply (isAlgebraic_algebraMap_iff (R := ℚ) Complex.ofReal_injective).mp
    change IsAlgebraic ℚ (a : ℂ)
    have he : v * u⁻¹ = (a : ℂ) := by rw [hveq, mul_assoc, mul_inv_cancel₀ hu, mul_one]
    exact he ▸ hva.mul hua.inv
  let x := (p / u).re
  let y := (p / u).im
  have hp : u * linePoint x y = p := by
    rw [show linePoint x y = p / u from Complex.re_add_im _, mul_comm, div_mul_cancel₀ _ hu]
  have hshift (t : ℝ) : u * linePoint (x + t) y = p + (t : ℂ) * u := by
    rw [← hp]
    simp only [linePoint, Complex.ofReal_add]
    ring
  have hU' : Chain (Realizes n u 1) (r / ‖u‖) y x (x + a) := by
    refine HasWordCover.chain (M := M) ?_ hn hu hua
    simpa only [hp, hshift, hveq, Complex.ofReal_one, mul_one] using hU
  have hV' : Chain (Realizes n u a) (r / ‖u‖) y x (x + 1) := by
    refine HasWordCover.chain (M := M) ?_ hn hu hua
    simpa only [hp, hshift, hveq, Complex.ofReal_one, one_mul, mul_comm u (a : ℂ)] using hV
  have hi : Irrational (1 / (1 + a)) := by
    simpa only [Rat.cast_one, one_div] using (hai.ratCast_add 1).inv
  refine ⟨u, {1, a}, 1 + a, x, y, hu, hua, ?_, ?_,
    hasInfiniteComponent_pair_of_irrational zero_lt_one ha hi, ?_⟩
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact zero_lt_one
    · exact ha
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact isAlgebraic_one
    · exact haa
  · intro d hd _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with hd | hd <;> subst d
    · rwa [show x + (1 + a) - 1 = x + a by ring]
    · rwa [show x + (1 + a) - a = x + 1 by ring]

/-- The disk group at a radius admitting a split chord is infinite. -/
theorem HasSplitChord.infinite_GG {n M : ℕ} {r ε : ℝ} (h : HasSplitChord n r M ε) :
    Infinite (GG n n r r) := by
  obtain ⟨V, S, w, x, y, hV, _, _, _, hinf, hcover⟩ := h.exists_covered
  exact infinite_GG_of_covered hV hinf hcover

/-- A split chord at the critical radius forces that radius to be algebraic. -/
theorem HasSplitChord.isAlgebraic_criticalRadius {n M : ℕ} {ε : ℝ}
    (h : HasSplitChord n (criticalRadius n) M ε) : IsAlgebraic ℚ (criticalRadius n) := by
  obtain ⟨V, S, w, x, y, hV, hValg, hpos, halg, hinf, hcover⟩ := h.exists_covered
  exact isAlgebraic_criticalRadius_of_covered hV hValg hpos halg hinf hcover

end TDCSG.Family

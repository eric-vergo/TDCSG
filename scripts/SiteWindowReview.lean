/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Independent controls for diffuse occupation and site erasure -/

set_option autoImplicit false

open MeasureTheory Set TDCSG.CriticalRadius TDCSG.Five TDCSG.Walls.OrbitRow
open TDCSG.Physics.DiffuseWindow TDCSG.Physics.SiteDecoder
open scoped InnerProductSpace lp

namespace TDCSG.Physics.SiteWindowReview

local notation "R" => criticalRadius 5

/-- The full surviving aligned row admits a Borel test that reads a chosen
logical basis letter with certainty, for any of the separated diffuse codes. -/
theorem logical_flag {ι : Type} [Fintype ι] [DecidableEq ι] {r : ι → ℝ} (C : Code r) (k : ι)
    {E : Set ℂ} (hE : ¬ RelativelyDense E) :
    ∃ m : (Label → ℝ) → ℝ, Measurable m ∧
      (∀ f, m f = 0 ∨ m f = 1) ∧
      ∀ l i, ∀ᵐ x ∂volume,
        (m (observed E (r i, x)) : ℂ) * C.state l i x =
          if l = k then C.state l i x else 0 := by
  classical
  obtain ⟨read, hread, hr⟩ := exists_read hE
  let A (i : ι) : Set (ℝ × ℂ) := {r i} ×ˢ tsupport (C.amp k i)
  let B := ⋃ i, A i
  have hB : MeasurableSet B := MeasurableSet.iUnion fun i ↦
    (measurableSet_singleton (r i)).prod (isClosed_tsupport _).measurableSet
  let m := B.indicator (fun _ ↦ (1 : ℝ)) ∘ read
  refine ⟨m, (measurable_const.indicator hB).comp hread, ?_, ?_⟩
  · intro f
    by_cases hf : read f ∈ B <;> simp [m, hf]
  · intro l i
    filter_upwards [C.state_ae l i] with x hx
    have hm : m (observed E (r i, x)) =
        (tsupport (C.amp k i)).indicator (fun _ ↦ 1) x := by
      have he : (r i, x) ∈ B ↔ x ∈ tsupport (C.amp k i) := by
        constructor
        · rintro hb
          obtain ⟨j, hj⟩ := mem_iUnion.mp hb
          have hij : i = j := C.distinct (mem_singleton_iff.mp hj.1)
          subst j
          exact hj.2
        · exact fun hx' ↦ mem_iUnion.mpr ⟨i, by exact ⟨mem_singleton _, hx'⟩⟩
      simp only [m, Function.comp_apply, hr _ (C.above i)]
      by_cases h : x ∈ tsupport (C.amp k i) <;> simp [h, he]
    rw [hm, hx]
    by_cases hk : l = k
    · subst l
      by_cases hxk : x ∈ tsupport (C.amp k i)
      · simp [hxk]
      · have hz : C.amp k i x = 0 := by
          by_contra h
          exact hxk (subset_tsupport _ h)
        simp [hz]
    · by_cases hxk : x ∈ tsupport (C.amp k i)
      · have hz : C.amp l i x = 0 := by
          by_contra h
          exact (Set.disjoint_left.mp (C.separated l k hk i)) (subset_tsupport _ h) hxk
        simp [hk, hz]
      · simp [hk, hxk]

/-- Indexing by the actual surviving observations still cannot turn an area
amplitude into a counting-space coefficient vector. -/
theorem surviving_observation_not_counting {ι : Type} [Fintype ι] {r : ι → ℝ}
    (C : Code r) (k i : ι) {E : Set ℂ} (hE : ¬ RelativelyDense E)
    (w : ℓ²(↥(range (fun x ↦ observed E (r i, x))), ℂ)) :
    ¬(∀ᵐ x ∂volume, C.state k i x = w ⟨observed E (r i, x), x, rfl⟩) := by
  obtain ⟨read, _, hr⟩ := exists_read hE
  let obs (x : ℂ) : ↥(range (fun y ↦ observed E (r i, y))) := ⟨observed E (r i, x), x, rfl⟩
  have hinj : Function.Injective obs := by
    intro x y h
    have he : observed E (r i, x) = observed E (r i, y) := congrArg Subtype.val h
    exact Prod.mk.inj ((hr _ (C.above i) x).symm.trans ((congrArg read he).trans
      (hr _ (C.above i) y))) |>.2
  exact C.not_counting k i obs hinj w

/-- Coherent relabeling by the surviving row is unitary when the receiver
uses the pushforward of area, with pullback given by composition. -/
theorem surviving_area {r : ℝ} (hr : R < r) {E : Set ℂ} (hE : ¬ RelativelyDense E) :
    let obs := fun x : ℂ ↦ observed E (r, x)
    let μ := Measure.map obs volume
    ∃ U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℂ),
      ∀ f : Lp ℂ 2 μ, ⇑(U f) =ᵐ[volume] ⇑f ∘ obs := by
  dsimp only
  let obs := fun x : ℂ ↦ observed E (r, x)
  let μ := Measure.map obs volume
  obtain ⟨read, hread, hrecover⟩ := exists_read hE
  let offset := fun a ↦ (read a).2
  have hleft : Function.LeftInverse offset obs := fun x ↦ by
    simp [offset, obs, hrecover r hr]
  have hmeas : Measurable (observed E) := by
    refine Measurable.of_eval fun a ↦ measurable_const.indicator ?_
    exact (isClosed_mem_row (Label.internal a)).measurableSet.inter
      (MeasurableSet.const (Label.internal a ∉ E))
  have hobs : Measurable obs := hmeas.comp (measurable_const.prodMk measurable_id)
  have hoffset : Measurable offset := measurable_snd.comp hread
  have hf : MeasurePreserving obs volume μ := ⟨hobs, rfl⟩
  have hg : MeasurePreserving offset μ volume := by
    refine ⟨hoffset, ?_⟩
    change Measure.map offset (Measure.map obs volume) = volume
    rw [Measure.map_map hoffset hobs, hleft.comp_eq_id, Measure.map_id]
  let U := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ obs hf
  have hsurj : Function.Surjective U := by
    intro f
    refine ⟨Lp.compMeasurePreserving offset hg f, Lp.ext ?_⟩
    change ⇑(Lp.compMeasurePreserving obs hf (Lp.compMeasurePreserving offset hg f)) =ᵐ[volume] ⇑f
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving offset hg f) hf,
      hf.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hg)] with x hx hy
    exact hx.trans (hy.trans (congrArg f (hleft x)))
  exact ⟨LinearIsometryEquiv.ofSurjective U hsurj, fun f ↦ Lp.coeFn_compMeasurePreserving f hf⟩

/-- Every prescribed finite set of aligned coordinate tests has an
exact offset collision, even with the radius known. -/
theorem finite_sample_collision (r : ℝ) (E : Set ℂ) {n : ℕ} (a : Fin n → Label) :
    ∃ x y : ℂ, x ≠ y ∧ ∀ j, observed E (r, x) (a j) = observed E (r, y) (a j) := by
  classical
  let f (x : ℂ) (j : Fin n) := decide (Label.internal (a j) ∈ row r x \ E)
  have hf : ¬ Function.Injective f :=
    fun h ↦ not_finite_iff_infinite.mpr (inferInstance : Infinite ℂ) (Finite.of_injective f h)
  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hf
  refine ⟨x, y, hne, fun j ↦ ?_⟩
  have h := congrFun hxy j
  by_cases hx : Label.internal (a j) ∈ row r x \ E <;>
    by_cases hy : Label.internal (a j) ∈ row r y \ E <;> simp_all [f, observed]

/-- A bad erasure on aligned rows can be selected among the occupied-module
sites, rather than among the continuum of always empty coordinates. -/
theorem aligned_bad_erasure {r : ℝ} (hr : R < r)
    (V : EuclideanSpace ℂ Bool →ₗᵢ[ℂ] ℓ²(ℂ, ℂ)) :
    ∃ (hs : Charts (row r)) (hi : Function.Injective (row r)) (a : Label),
      Label.weight a = 0 ∧
      ∀ {L η : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
        (D : ℓ²(↥(range (fun x ↦ row r x \ {Label.internal a})), ℂ) →ₗᵢ[ℂ]
          WithLp 2 (L × ℓ²(η, EuclideanSpace ℂ Bool))),
        ¬ Restores (erase hs hi V (Label.internal a)) D := by
  let hs : Charts (row r) := fun x ↦ by
    obtain ⟨a, _, ht, h⟩ := exists_sample hr x
    exact ⟨r, _, 0, Label.internal a, hr, ht.le, h⟩
  let hi : Function.Injective (row r) := fun _ _ h ↦ (eq_of_row_eq hr hr h).2
  obtain ⟨z, hz⟩ := exists_bad_site hs hi V
  have hw : ∃ a : Label, Label.weight a = 0 ∧ z = Label.internal a := by
    by_contra h
    have hp : occupation (row r) z = 0 := by
      refine ContinuousLinearMap.ext fun f ↦ lp.ext (funext fun i ↦ ?_)
      have hn : z ∉ row r i := fun ⟨a, ha, he, _⟩ ↦ h ⟨a, ha, he⟩
      simp [occupation_apply, hn]
    have hc : Corrects (bit V (occupation (row r) z)) (law 0) := by
      rw [hp]
      exact (corrects_bit_iff V (by simp) (by simp) (by simp)).mpr (by simp)
    obtain ⟨D, hd⟩ := (hc.family (law_nonneg (by simp))).restores
    exact hz D hd
  obtain ⟨a, ha, rfl⟩ := hw
  refine ⟨hs, hi, a, ha, fun D h ↦ ?_⟩
  let U := survivors hs hi
    (not_relativelyDense_of_bounded (Bornology.isBounded_singleton (x := Label.internal a)))
  exact hz (D.comp U.toLinearIsometry) h

#print axioms logical_flag
#print axioms surviving_observation_not_counting
#print axioms surviving_area
#print axioms finite_sample_collision
#print axioms aligned_bad_erasure

end TDCSG.Physics.SiteWindowReview
